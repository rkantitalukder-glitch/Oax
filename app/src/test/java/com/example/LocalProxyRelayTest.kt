package com.example

import org.junit.After
import org.junit.Assert.assertEquals
import org.junit.Assert.assertTrue
import org.junit.Test
import java.io.ByteArrayOutputStream
import java.net.InetAddress
import java.net.ServerSocket
import java.net.Socket
import java.nio.charset.StandardCharsets
import java.util.concurrent.CountDownLatch
import java.util.concurrent.TimeUnit
import java.util.concurrent.atomic.AtomicReference

class LocalProxyRelayTest {

    @After
    fun tearDown() {
        LocalProxyRelay.stop()
    }

    @Test
    fun socks5WithUsernamePasswordAuthAndRemoteDnsTunnelsConnectAndHttp() {
        val observedUser = AtomicReference("")
        val observedPass = AtomicReference("")
        val observedTargetHost = AtomicReference("")
        val observedAtyp = AtomicReference(-1)
        val serverReady = CountDownLatch(1)

        val mockSocks = ServerSocket(0, 8, InetAddress.getByAddress(byteArrayOf(127, 0, 0, 1)))
        val socksThread = Thread {
            serverReady.countDown()
            val s = mockSocks.accept()
            s.use { sock ->
                val inS = sock.getInputStream()
                val outS = sock.getOutputStream()

                // 1. Greeting: expect VER=5, NMETHODS=2, [0x00, 0x02]
                val ver = inS.read()
                val nMethods = inS.read()
                val methods = ByteArray(nMethods)
                inS.read(methods)
                assertEquals(5, ver)
                assertTrue(methods.contains(0x02.toByte()))
                // Server selects USERNAME/PASSWORD auth (0x02)
                outS.write(byteArrayOf(0x05, 0x02))
                outS.flush()

                // 2. RFC 1929 Username/Password subnegotiation
                val aVer = inS.read()
                val uLen = inS.read()
                val uBytes = ByteArray(uLen)
                inS.read(uBytes)
                val pLen = inS.read()
                val pBytes = ByteArray(pLen)
                inS.read(pBytes)
                assertEquals(1, aVer)
                observedUser.set(String(uBytes, StandardCharsets.UTF_8))
                observedPass.set(String(pBytes, StandardCharsets.UTF_8))
                outS.write(byteArrayOf(0x01, 0x00))
                outS.flush()

                // 3. CONNECT request with domain ATYP=0x03
                val cVer = inS.read()
                val cmd = inS.read()
                inS.read() // rsv
                val atyp = inS.read()
                observedAtyp.set(atyp)
                assertEquals(5, cVer)
                assertEquals(1, cmd)
                assertEquals(3, atyp)
                val hLen = inS.read()
                val hBytes = ByteArray(hLen)
                inS.read(hBytes)
                val portHi = inS.read()
                val portLo = inS.read()
                val port = (portHi shl 8) or portLo
                observedTargetHost.set("${String(hBytes, StandardCharsets.UTF_8)}:$port")

                outS.write(byteArrayOf(0x05, 0x00, 0x00, 0x01, 127, 0, 0, 1, 0, 0))
                outS.flush()

                // 4. Echo back tunneled HTTP request over the SOCKS5 tunnel
                val buf = ByteArray(4096)
                val n = inS.read(buf)
                val req = String(buf, 0, n, StandardCharsets.ISO_8859_1)
                assertTrue(req.startsWith("GET /ip HTTP/1.1"))
                assertTrue(!req.contains("Proxy-Authorization"))
                outS.write("HTTP/1.1 200 OK\r\nContent-Length: 2\r\nConnection: close\r\n\r\nOK".toByteArray(StandardCharsets.ISO_8859_1))
                outS.flush()
            }
        }.apply {
            isDaemon = true
            start()
        }

        assertTrue(serverReady.await(2, TimeUnit.SECONDS))

        val cfg = ProxySettings(
            enabled = true,
            type = "SOCKS5",
            host = "127.0.0.1",
            port = mockSocks.localPort,
            username = "8717b45a92b363cd582c_cr.us",
            password = "99ac71886c8c2ab9"
        )
        val localPort = LocalProxyRelay.ensureRunning(cfg)
        assertTrue(localPort > 0)

        Socket("127.0.0.1", localPort).use { client ->
            val out = client.getOutputStream()
            val inS = client.getInputStream()
            out.write("CONNECT example.com:443 HTTP/1.1\r\nHost: example.com:443\r\n\r\n".toByteArray(StandardCharsets.ISO_8859_1))
            out.flush()

            val respHeader = ByteArrayOutputStream()
            var prev = 0
            while (true) {
                val b = inS.read()
                if (b < 0) break
                respHeader.write(b)
                val cur = ((prev shl 8) or b)
                prev = cur
                if (cur == 0x0D0A0D0A) break
            }
            val connectReply = String(respHeader.toByteArray(), StandardCharsets.ISO_8859_1)
            assertTrue(connectReply.startsWith("HTTP/1.1 200"))

            out.write("GET /ip HTTP/1.1\r\nHost: example.com\r\n\r\n".toByteArray(StandardCharsets.ISO_8859_1))
            out.flush()

            val body = String(inS.readBytes(), StandardCharsets.ISO_8859_1)
            assertTrue(body.endsWith("OK"))
        }

        socksThread.join(2000)
        mockSocks.close()

        assertEquals("8717b45a92b363cd582c_cr.us", observedUser.get())
        assertEquals("99ac71886c8c2ab9", observedPass.get())
        assertEquals(3, observedAtyp.get())
        assertEquals("example.com:443", observedTargetHost.get())
    }
}
