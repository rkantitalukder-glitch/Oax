package com.example

import android.util.Base64
import java.io.ByteArrayOutputStream
import java.io.EOFException
import java.io.IOException
import java.io.InputStream
import java.io.OutputStream
import java.net.InetAddress
import java.net.InetSocketAddress
import java.net.ServerSocket
import java.net.Socket
import java.nio.charset.StandardCharsets
import java.util.Locale
import java.util.concurrent.CountDownLatch
import java.util.concurrent.Executors
import java.util.concurrent.TimeUnit
import java.util.concurrent.atomic.AtomicBoolean

/**
 * Local loopback HTTP/HTTPS CONNECT proxy relay (127.0.0.1:<ephemeral>) that bridges
 * Android WebView ProxyController (which has no SOCKS5 auth support and flaky HTTP 407 auth)
 * to upstream SOCKS5 (with RFC 1929 username/password auth + remote DNS) or HTTP/HTTPS proxies.
 */
object LocalProxyRelay {

    private val lock = Any()
    private val workers = Executors.newCachedThreadPool()

    @Volatile
    private var serverSocket: ServerSocket? = null

    @Volatile
    private var upstream: ProxySettings = ProxySettings()

    @Volatile
    private var running = AtomicBoolean(false)

    @Volatile
    var lastError: String = ""
        private set

    fun ensureRunning(settings: ProxySettings): Int {
        upstream = settings
        val existing = serverSocket
        if (existing != null && !existing.isClosed && running.get()) {
            return existing.localPort
        }
        synchronized(lock) {
            val cur = serverSocket
            if (cur != null && !cur.isClosed && running.get()) {
                return cur.localPort
            }
            var boundPort = 0
            var bindErr: Throwable? = null
            val latch = CountDownLatch(1)
            Thread({
                try {
                    val loopback = InetAddress.getByAddress(byteArrayOf(127, 0, 0, 1))
                    val ss = ServerSocket(0, 64, loopback).apply {
                        reuseAddress = true
                    }
                    serverSocket = ss
                    running.set(true)
                    boundPort = ss.localPort
                    latch.countDown()
                    acceptLoop(ss)
                } catch (t: Throwable) {
                    bindErr = t
                    lastError = t.message ?: "Relay bind failed"
                    latch.countDown()
                }
            }, "igpro-proxy-relay").apply {
                isDaemon = true
                start()
            }
            latch.await(2, TimeUnit.SECONDS)
            if (boundPort <= 0) {
                throw IOException("Failed to start local proxy relay", bindErr)
            }
            return boundPort
        }
    }

    fun currentPort(): Int {
        val ss = serverSocket
        return if (ss != null && !ss.isClosed && running.get()) ss.localPort else 0
    }

    fun updateUpstream(settings: ProxySettings) {
        upstream = settings
    }

    fun stop() {
        synchronized(lock) {
            running.set(false)
            try {
                serverSocket?.close()
            } catch (_: Exception) {
            }
            serverSocket = null
        }
    }

    private fun acceptLoop(ss: ServerSocket) {
        while (running.get() && !ss.isClosed) {
            try {
                val client = ss.accept()
                workers.execute { handleClient(client) }
            } catch (_: Exception) {
                if (!running.get() || ss.isClosed) break
            }
        }
    }

    private class UpstreamIsHttpException : IOException("Upstream proxy speaks HTTP")

    private fun handleClient(client: Socket) {
        var remote: Socket? = null
        try {
            client.tcpNoDelay = true
            client.soTimeout = 25_000

            val clientIn = client.getInputStream()
            val clientOut = client.getOutputStream()

            val headerBytes = readHttpHeaderBlock(clientIn) ?: return
            val headerStr = String(headerBytes, StandardCharsets.ISO_8859_1)
            val lines = headerStr.split("\r\n").filter { it.isNotEmpty() }
            if (lines.isEmpty()) return

            val reqParts = lines[0].split(" ", limit = 3)
            if (reqParts.size < 2) {
                writeSimpleError(clientOut, 400, "Bad Request")
                return
            }
            val method = reqParts[0].trim()
            val target = reqParts[1].trim()
            val httpVer = if (reqParts.size >= 3) reqParts[2].trim() else "HTTP/1.1"

            val settings = upstream
            if (!settings.enabled || !settings.isConfigured()) {
                writeSimpleError(clientOut, 502, "Proxy Disabled")
                return
            }

            if (method.equals("CONNECT", ignoreCase = true)) {
                val (targetHost, targetPort) = parseHostPort(target, 443)
                if (targetHost.isBlank() || targetPort !in 1..65535) {
                    writeSimpleError(clientOut, 400, "Invalid CONNECT Target")
                    return
                }
                remote = openUpstreamTunnel(settings, targetHost, targetPort)
                lastError = ""
                clientOut.write("HTTP/1.1 200 Connection Established\r\nProxy-Agent: InstagramPro/1.0\r\n\r\n".toByteArray(StandardCharsets.ISO_8859_1))
                clientOut.flush()
                client.soTimeout = 120_000
                remote.soTimeout = 120_000
                pumpBidirectional(client, remote)
            } else {
                val parsed = parseHttpRequestTarget(target, lines)
                if (parsed == null) {
                    writeSimpleError(clientOut, 400, "Invalid HTTP Target")
                    return
                }
                val (targetHost, targetPort, relPath) = parsed

                if (settings.normalizedType() == "SOCKS5") {
                    try {
                        remote = openSocks5Socket(settings, targetHost, targetPort)
                        lastError = ""
                        val rewritten = buildDirectHttpHeaders(method, relPath, httpVer, lines.drop(1), targetHost, targetPort)
                        val rOut = remote.getOutputStream()
                        rOut.write(rewritten)
                        rOut.flush()
                        client.soTimeout = 120_000
                        remote.soTimeout = 120_000
                        pumpBidirectional(client, remote)
                        return
                    } catch (_: UpstreamIsHttpException) {
                        // Upstream port speaks HTTP even though SOCKS5 was selected; fall through to HTTP proxy path.
                    }
                }

                remote = Socket().apply {
                    tcpNoDelay = true
                    connect(InetSocketAddress(settings.host.trim(), settings.port), 12_000)
                    soTimeout = 120_000
                }
                lastError = ""
                val forwarded = buildHttpProxyHeaders(method, target, httpVer, lines.drop(1), settings)
                val rOut = remote.getOutputStream()
                rOut.write(forwarded)
                rOut.flush()
                client.soTimeout = 120_000
                pumpBidirectional(client, remote)
            }
        } catch (e: Exception) {
            lastError = e.message ?: "Proxy tunnel error"
            try {
                writeSimpleError(client.getOutputStream(), 502, "Bad Gateway")
            } catch (_: Exception) {
            }
        } finally {
            try {
                client.close()
            } catch (_: Exception) {
            }
            try {
                remote?.close()
            } catch (_: Exception) {
            }
        }
    }

    private fun openUpstreamTunnel(settings: ProxySettings, targetHost: String, targetPort: Int): Socket {
        return if (settings.normalizedType() == "SOCKS5") {
            try {
                openSocks5Socket(settings, targetHost, targetPort)
            } catch (_: UpstreamIsHttpException) {
                openHttpConnectSocket(settings, targetHost, targetPort)
            }
        } else {
            openHttpConnectSocket(settings, targetHost, targetPort)
        }
    }

    private fun openSocks5Socket(settings: ProxySettings, targetHost: String, targetPort: Int): Socket {
        val sock = Socket()
        try {
            sock.tcpNoDelay = true
            sock.connect(InetSocketAddress(settings.host.trim(), settings.port), 12_000)
            sock.soTimeout = 15_000

            val inS = sock.getInputStream()
            val outS = sock.getOutputStream()

            val hasCreds = settings.username.isNotEmpty() || settings.password.isNotEmpty()
            if (hasCreds) {
                outS.write(byteArrayOf(0x05, 0x02, 0x00, 0x02))
            } else {
                outS.write(byteArrayOf(0x05, 0x01, 0x00))
            }
            outS.flush()

            val greetingReply = readExact(inS, 2)
            val ver = greetingReply[0].toInt() and 0xFF
            val method = greetingReply[1].toInt() and 0xFF
            if (ver == 0x48) { // 'H' from "HTTP/..."
                throw UpstreamIsHttpException()
            }
            if (ver != 0x05) {
                throw IOException("Invalid SOCKS5 version: $ver")
            }
            when (method) {
                0x00 -> Unit
                0x02 -> {
                    val userBytes = settings.username.toByteArray(StandardCharsets.UTF_8).let {
                        if (it.size > 255) it.copyOf(255) else it
                    }
                    val passBytes = settings.password.toByteArray(StandardCharsets.UTF_8).let {
                        if (it.size > 255) it.copyOf(255) else it
                    }
                    val authPacket = ByteArray(3 + userBytes.size + passBytes.size)
                    authPacket[0] = 0x01
                    authPacket[1] = userBytes.size.toByte()
                    System.arraycopy(userBytes, 0, authPacket, 2, userBytes.size)
                    authPacket[2 + userBytes.size] = passBytes.size.toByte()
                    System.arraycopy(passBytes, 0, authPacket, 3 + userBytes.size, passBytes.size)
                    outS.write(authPacket)
                    outS.flush()

                    val authReply = readExact(inS, 2)
                    val authStatus = authReply[1].toInt() and 0xFF
                    if (authStatus != 0x00) {
                        throw IOException("SOCKS5 auth failed (status=$authStatus)")
                    }
                }
                0xFF -> throw IOException("SOCKS5 server rejected auth methods")
                else -> throw IOException("Unsupported SOCKS5 auth method: $method")
            }

            // Remote DNS resolution via domain ATYP (0x03), or IPv4 ATYP (0x01) if literal IPv4
            val ipv4 = parseIpv4Literal(targetHost)
            val req = ByteArrayOutputStream(32)
            req.write(0x05) // VER
            req.write(0x01) // CMD: CONNECT
            req.write(0x00) // RSV
            if (ipv4 != null) {
                req.write(0x01)
                req.write(ipv4)
            } else {
                val hostBytes = targetHost.toByteArray(StandardCharsets.UTF_8)
                if (hostBytes.size > 255) throw IOException("Target hostname too long")
                req.write(0x03)
                req.write(hostBytes.size)
                req.write(hostBytes)
            }
            req.write((targetPort ushr 8) and 0xFF)
            req.write(targetPort and 0xFF)
            outS.write(req.toByteArray())
            outS.flush()

            val repHead = readExact(inS, 4)
            val rVer = repHead[0].toInt() and 0xFF
            val repCode = repHead[1].toInt() and 0xFF
            val rAtyp = repHead[3].toInt() and 0xFF
            if (rVer != 0x05) {
                throw IOException("Invalid SOCKS5 connect reply version: $rVer")
            }
            when (rAtyp) {
                0x01 -> readExact(inS, 4 + 2)
                0x03 -> {
                    val len = readExact(inS, 1)[0].toInt() and 0xFF
                    readExact(inS, len + 2)
                }
                0x04 -> readExact(inS, 16 + 2)
                else -> throw IOException("Unsupported SOCKS5 atyp: $rAtyp")
            }
            if (repCode != 0x00) {
                throw IOException("SOCKS5 connect rejected (rep=$repCode)")
            }
            return sock
        } catch (t: Throwable) {
            try {
                sock.close()
            } catch (_: Exception) {
            }
            throw t
        }
    }

    private fun openHttpConnectSocket(settings: ProxySettings, targetHost: String, targetPort: Int): Socket {
        val sock = Socket()
        try {
            sock.tcpNoDelay = true
            sock.connect(InetSocketAddress(settings.host.trim(), settings.port), 12_000)
            sock.soTimeout = 15_000

            val hostHeader = if (targetHost.contains(':')) "[$targetHost]:$targetPort" else "$targetHost:$targetPort"
            val sb = StringBuilder()
            sb.append("CONNECT ").append(hostHeader).append(" HTTP/1.1\r\n")
            sb.append("Host: ").append(hostHeader).append("\r\n")
            if (settings.username.isNotEmpty() || settings.password.isNotEmpty()) {
                val creds = "${settings.username}:${settings.password}".toByteArray(StandardCharsets.UTF_8)
                val b64 = Base64.encodeToString(creds, Base64.NO_WRAP)
                sb.append("Proxy-Authorization: Basic ").append(b64).append("\r\n")
            }
            sb.append("Proxy-Connection: keep-alive\r\n\r\n")

            val outS = sock.getOutputStream()
            outS.write(sb.toString().toByteArray(StandardCharsets.ISO_8859_1))
            outS.flush()

            val replyBytes = readHttpHeaderBlock(sock.getInputStream())
                ?: throw IOException("Empty upstream HTTP CONNECT reply")
            val statusLine = String(replyBytes, StandardCharsets.ISO_8859_1).substringBefore("\r\n")
            val code = statusLine.split(" ").getOrNull(1)?.toIntOrNull() ?: 0
            if (code !in 200..299) {
                throw IOException("Upstream HTTP proxy rejected CONNECT: $statusLine")
            }
            return sock
        } catch (t: Throwable) {
            try {
                sock.close()
            } catch (_: Exception) {
            }
            throw t
        }
    }

    private fun buildDirectHttpHeaders(
        method: String,
        relPath: String,
        httpVer: String,
        headerLines: List<String>,
        host: String,
        port: Int
    ): ByteArray {
        val sb = StringBuilder()
        sb.append(method).append(' ').append(relPath).append(' ').append(httpVer).append("\r\n")
        var hasHost = false
        for (line in headerLines) {
            val lower = line.lowercase(Locale.ROOT)
            if (lower.startsWith("proxy-connection:") ||
                lower.startsWith("proxy-authorization:") ||
                lower.startsWith("connection:")
            ) {
                continue
            }
            if (lower.startsWith("host:")) hasHost = true
            sb.append(line).append("\r\n")
        }
        if (!hasHost) {
            sb.append("Host: ").append(if (port == 80) host else "$host:$port").append("\r\n")
        }
        sb.append("Connection: close\r\n\r\n")
        return sb.toString().toByteArray(StandardCharsets.ISO_8859_1)
    }

    private fun buildHttpProxyHeaders(
        method: String,
        target: String,
        httpVer: String,
        headerLines: List<String>,
        settings: ProxySettings
    ): ByteArray {
        val sb = StringBuilder()
        sb.append(method).append(' ').append(target).append(' ').append(httpVer).append("\r\n")
        for (line in headerLines) {
            val lower = line.lowercase(Locale.ROOT)
            if (lower.startsWith("proxy-connection:") ||
                lower.startsWith("proxy-authorization:") ||
                lower.startsWith("connection:")
            ) {
                continue
            }
            sb.append(line).append("\r\n")
        }
        if (settings.username.isNotEmpty() || settings.password.isNotEmpty()) {
            val creds = "${settings.username}:${settings.password}".toByteArray(StandardCharsets.UTF_8)
            val b64 = Base64.encodeToString(creds, Base64.NO_WRAP)
            sb.append("Proxy-Authorization: Basic ").append(b64).append("\r\n")
        }
        sb.append("Connection: close\r\n")
        sb.append("Proxy-Connection: close\r\n\r\n")
        return sb.toString().toByteArray(StandardCharsets.ISO_8859_1)
    }

    private fun readHttpHeaderBlock(inS: InputStream): ByteArray? {
        val buf = ByteArrayOutputStream(512)
        var state = 0
        while (buf.size() < 65536) {
            val b = inS.read()
            if (b < 0) {
                return if (buf.size() == 0) null else buf.toByteArray()
            }
            buf.write(b)
            state = when {
                state == 0 && b == '\r'.code -> 1
                state == 1 && b == '\n'.code -> 2
                state == 2 && b == '\r'.code -> 3
                state == 3 && b == '\n'.code -> 4
                b == '\r'.code -> 1
                else -> 0
            }
            if (state == 4) {
                return buf.toByteArray()
            }
        }
        throw IOException("HTTP header too large")
    }

    private fun readExact(inS: InputStream, count: Int): ByteArray {
        val out = ByteArray(count)
        var off = 0
        while (off < count) {
            val n = inS.read(out, off, count - off)
            if (n < 0) throw EOFException("Unexpected EOF while reading $count bytes")
            off += n
        }
        return out
    }

    private fun parseIpv4Literal(host: String): ByteArray? {
        val parts = host.split('.')
        if (parts.size != 4) return null
        val out = ByteArray(4)
        for (i in 0..3) {
            val v = parts[i].toIntOrNull() ?: return null
            if (v !in 0..255) return null
            out[i] = v.toByte()
        }
        return out
    }

    private fun parseHostPort(raw: String, defaultPort: Int): Pair<String, Int> {
        val s = raw.trim()
        if (s.startsWith("[")) {
            val endBracket = s.indexOf(']')
            if (endBracket > 1) {
                val host = s.substring(1, endBracket)
                val rest = s.substring(endBracket + 1)
                val port = if (rest.startsWith(":")) rest.substring(1).toIntOrNull() ?: defaultPort else defaultPort
                return host to port
            }
        }
        val colon = s.lastIndexOf(':')
        return if (colon > 0) {
            val host = s.substring(0, colon).trim()
            val port = s.substring(colon + 1).trim().toIntOrNull() ?: defaultPort
            host to port
        } else {
            s to defaultPort
        }
    }

    private fun parseHttpRequestTarget(target: String, headerLines: List<String>): Triple<String, Int, String>? {
        return try {
            if (target.startsWith("http://", ignoreCase = true)) {
                val noScheme = target.substring(7)
                val slashIdx = noScheme.indexOf('/')
                val authority = if (slashIdx >= 0) noScheme.substring(0, slashIdx) else noScheme
                val path = if (slashIdx >= 0) noScheme.substring(slashIdx) else "/"
                val (host, port) = parseHostPort(authority, 80)
                if (host.isBlank()) null else Triple(host, port, path.ifEmpty { "/" })
            } else {
                val hostLine = headerLines.firstOrNull { it.startsWith("Host:", ignoreCase = true) }
                    ?.substringAfter(":")?.trim().orEmpty()
                val (host, port) = parseHostPort(hostLine, 80)
                if (host.isBlank()) null else Triple(host, port, target.ifEmpty { "/" })
            }
        } catch (_: Exception) {
            null
        }
    }

    private fun pumpBidirectional(client: Socket, remote: Socket) {
        val done = CountDownLatch(1)
        workers.execute {
            try {
                copyStream(client.getInputStream(), remote.getOutputStream())
                try {
                    remote.shutdownOutput()
                } catch (_: Exception) {
                }
            } catch (_: Exception) {
                try {
                    remote.close()
                } catch (_: Exception) {
                }
            } finally {
                done.countDown()
            }
        }
        try {
            copyStream(remote.getInputStream(), client.getOutputStream())
            try {
                client.shutdownOutput()
            } catch (_: Exception) {
            }
        } catch (_: Exception) {
            try {
                client.close()
            } catch (_: Exception) {
            }
        }
        try {
            done.await(5, TimeUnit.SECONDS)
        } catch (_: InterruptedException) {
        }
    }

    private fun copyStream(inS: InputStream, outS: OutputStream) {
        val buf = ByteArray(16384)
        while (true) {
            val n = inS.read(buf)
            if (n < 0) break
            if (n > 0) {
                outS.write(buf, 0, n)
                outS.flush()
            }
        }
    }

    private fun writeSimpleError(outS: OutputStream, code: Int, reason: String) {
        val msg = "HTTP/1.1 $code $reason\r\nConnection: close\r\nContent-Length: 0\r\n\r\n"
        outS.write(msg.toByteArray(StandardCharsets.ISO_8859_1))
        outS.flush()
    }
}
