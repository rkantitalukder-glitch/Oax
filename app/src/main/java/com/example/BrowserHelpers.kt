package com.example

import android.app.AlertDialog
import android.content.Context
import android.graphics.Color
import android.graphics.Typeface
import android.graphics.drawable.GradientDrawable
import android.text.InputType
import android.text.TextUtils
import android.view.Gravity
import android.view.View
import android.view.ViewGroup
import android.widget.Button
import android.widget.EditText
import android.widget.LinearLayout
import android.widget.ScrollView
import android.widget.TextView
import org.json.JSONArray
import org.json.JSONObject
import java.io.ByteArrayOutputStream
import java.net.URLEncoder
import java.nio.charset.StandardCharsets
import java.util.Locale
import java.util.zip.ZipEntry
import java.util.zip.ZipOutputStream

data class ProxySettings(
    val enabled: Boolean = false,
    val type: String = "HTTP",
    val host: String = "",
    val port: Int = 0,
    val username: String = "",
    val password: String = ""
) {
    fun isConfigured(): Boolean = host.isNotBlank() && port in 1..65535

    fun shortLabel(): String = if (isConfigured()) "$host:$port" else "No proxy set"

    fun normalizedType(): String = if (type.equals("SOCKS5", ignoreCase = true)) "SOCKS5" else "HTTP"

    fun toJson(): JSONObject = JSONObject().apply {
        put("enabled", enabled)
        put("type", normalizedType())
        put("host", host.trim())
        put("port", port)
        put("username", username.trim())
        put("password", password)
    }

    companion object {
        fun fromJson(obj: JSONObject?): ProxySettings {
            if (obj == null) return ProxySettings()
            return ProxySettings(
                enabled = obj.optBoolean("enabled", false),
                type = if (obj.optString("type", "HTTP").equals("SOCKS5", true)) "SOCKS5" else "HTTP",
                host = obj.optString("host", "").trim(),
                port = obj.optInt("port", 0),
                username = obj.optString("username", "").trim(),
                password = obj.optString("password", "")
            )
        }

        fun parseQuickString(raw: String, fallbackType: String = "HTTP"): ProxySettings? {
            var s = raw.trim()
            if (s.isEmpty()) return null
            var detectedType = if (fallbackType.equals("SOCKS5", true)) "SOCKS5" else "HTTP"
            when {
                s.startsWith("socks5://", true) || s.startsWith("socks://", true) -> {
                    detectedType = "SOCKS5"
                    s = s.substringAfter("://")
                }
                s.startsWith("https://", true) -> {
                    detectedType = "HTTP"
                    s = s.substringAfter("://")
                }
                s.startsWith("http://", true) -> {
                    detectedType = "HTTP"
                    s = s.substringAfter("://")
                }
            }
            s = s.substringBefore("/")

            if (s.contains("@")) {
                val creds = s.substringBefore("@")
                val hp = s.substringAfter("@")
                val colonCred = creds.indexOf(':')
                val user = if (colonCred >= 0) creds.substring(0, colonCred).trim() else creds.trim()
                val pass = if (colonCred >= 0) creds.substring(colonCred + 1) else ""
                val colonHp = hp.lastIndexOf(':')
                if (colonHp > 0) {
                    val host = hp.substring(0, colonHp).trim()
                    val port = hp.substring(colonHp + 1).trim().toIntOrNull() ?: 0
                    if (host.isNotBlank() && port in 1..65535) {
                        return ProxySettings(true, detectedType, host, port, user, pass)
                    }
                }
            }

            val parts = s.split(":")
            if (parts.size == 2) {
                val host = parts[0].trim()
                val port = parts[1].trim().toIntOrNull() ?: 0
                if (host.isNotBlank() && port in 1..65535) {
                    return ProxySettings(true, detectedType, host, port, "", "")
                }
            } else if (parts.size >= 4) {
                val host = parts[0].trim()
                val port = parts[1].trim().toIntOrNull() ?: 0
                val user = parts[2].trim()
                val pass = parts.subList(3, parts.size).joinToString(":")
                if (host.isNotBlank() && port in 1..65535) {
                    return ProxySettings(true, detectedType, host, port, user, pass)
                }
            }
            return null
        }
    }
}

data class LangOption(
    val code: String,
    val igLang: String,
    val locale: String,
    val shortTag: String,
    val label: String,
    val acceptHeader: String
)

object BrowserHelpers {

    const val START_PAGE_BASE_URL = "https://newtab.local/"

    val LANG_OPTIONS: List<LangOption> = listOf(
        LangOption("en", "en", "en-US", "EN", "English (EN)", "en-US,en;q=0.9"),
        LangOption("auto", "en", "en-US", "AUTO", "Auto (Match IP Country)", "en-US,en;q=0.9"),
        LangOption("bn", "bn", "bn-BD", "BN", "বাংলা / Bengali (BN)", "bn-BD,bn;q=0.9,en-US;q=0.8,en;q=0.7"),
        LangOption("hi", "hi", "hi-IN", "HI", "हिन्दी / Hindi (HI)", "hi-IN,hi;q=0.9,en-US;q=0.8,en;q=0.7"),
        LangOption("id", "id", "id-ID", "ID", "Bahasa Indonesia (ID)", "id-ID,id;q=0.9,en-US;q=0.8,en;q=0.7"),
        LangOption("es", "es", "es-ES", "ES", "Español / Spanish (ES)", "es-ES,es;q=0.9,en-US;q=0.8,en;q=0.7"),
        LangOption("pt", "pt-br", "pt-BR", "PT", "Português (PT-BR)", "pt-BR,pt;q=0.9,en-US;q=0.8,en;q=0.7"),
        LangOption("fr", "fr", "fr-FR", "FR", "Français / French (FR)", "fr-FR,fr;q=0.9,en-US;q=0.8,en;q=0.7"),
        LangOption("de", "de", "de-DE", "DE", "Deutsch / German (DE)", "de-DE,de;q=0.9,en-US;q=0.8,en;q=0.7"),
        LangOption("ar", "ar", "ar-SA", "AR", "العربية / Arabic (AR)", "ar-SA,ar;q=0.9,en-US;q=0.8,en;q=0.7"),
        LangOption("tr", "tr", "tr-TR", "TR", "Türkçe / Turkish (TR)", "tr-TR,tr;q=0.9,en-US;q=0.8,en;q=0.7"),
        LangOption("ru", "ru", "ru-RU", "RU", "Русский / Russian (RU)", "ru-RU,ru;q=0.9,en-US;q=0.8,en;q=0.7"),
        LangOption("it", "it", "it-IT", "IT", "Italiano / Italian (IT)", "it-IT,it;q=0.9,en-US;q=0.8,en;q=0.7"),
        LangOption("vi", "vi", "vi-VN", "VI", "Tiếng Việt (VI)", "vi-VN,vi;q=0.9,en-US;q=0.8,en;q=0.7"),
        LangOption("ja", "ja", "ja-JP", "JA", "日本語 / Japanese (JA)", "ja-JP,ja;q=0.9,en-US;q=0.8,en;q=0.7"),
        LangOption("ko", "ko", "ko-KR", "KO", "한국어 / Korean (KO)", "ko-KR,ko;q=0.9,en-US;q=0.8,en;q=0.7"),
        LangOption("th", "th", "th-TH", "TH", "ไทย / Thai (TH)", "th-TH,th;q=0.9,en-US;q=0.8,en;q=0.7"),
        LangOption("zh", "zh-cn", "zh-CN", "ZH", "中文(简体) / Chinese Simplified (ZH)", "zh-CN,zh;q=0.9,en-US;q=0.8,en;q=0.7"),
        LangOption("zh-tw", "zh-tw", "zh-TW", "ZH-TW", "中文(繁體) / Chinese Traditional (ZH-TW)", "zh-TW,zh;q=0.9,en-US;q=0.8,en;q=0.7"),
        LangOption("pl", "pl", "pl-PL", "PL", "Polski / Polish (PL)", "pl-PL,pl;q=0.9,en-US;q=0.8,en;q=0.7"),
        LangOption("nl", "nl", "nl-NL", "NL", "Nederlands / Dutch (NL)", "nl-NL,nl;q=0.9,en-US;q=0.8,en;q=0.7"),
        LangOption("uk", "uk", "uk-UA", "UK", "Українська / Ukrainian (UK)", "uk-UA,uk;q=0.9,en-US;q=0.8,en;q=0.7"),
        LangOption("ur", "ur", "ur-PK", "UR", "اردو / Urdu (UR)", "ur-PK,ur;q=0.9,en-US;q=0.8,en;q=0.7"),
        LangOption("fa", "fa", "fa-IR", "FA", "فارسی / Persian (FA)", "fa-IR,fa;q=0.9,en-US;q=0.8,en;q=0.7"),
        LangOption("ms", "ms", "ms-MY", "MS", "Bahasa Melayu / Malay (MS)", "ms-MY,ms;q=0.9,en-US;q=0.8,en;q=0.7"),
        LangOption("tl", "tl", "tl-PH", "TL", "Filipino / Tagalog (TL)", "tl-PH,tl;q=0.9,en-US;q=0.8,en;q=0.7"),
        LangOption("ro", "ro", "ro-RO", "RO", "Română / Romanian (RO)", "ro-RO,ro;q=0.9,en-US;q=0.8,en;q=0.7"),
        LangOption("cs", "cs", "cs-CZ", "CS", "Čeština / Czech (CS)", "cs-CZ,cs;q=0.9,en-US;q=0.8,en;q=0.7"),
        LangOption("hu", "hu", "hu-HU", "HU", "Magyar / Hungarian (HU)", "hu-HU,hu;q=0.9,en-US;q=0.8,en;q=0.7"),
        LangOption("sv", "sv", "sv-SE", "SV", "Svenska / Swedish (SV)", "sv-SE,sv;q=0.9,en-US;q=0.8,en;q=0.7"),
        LangOption("da", "da", "da-DK", "DA", "Dansk / Danish (DA)", "da-DK,da;q=0.9,en-US;q=0.8,en;q=0.7"),
        LangOption("no", "nb", "nb-NO", "NO", "Norsk / Norwegian (NO)", "nb-NO,nb;q=0.9,no;q=0.8,en-US;q=0.7"),
        LangOption("fi", "fi", "fi-FI", "FI", "Suomi / Finnish (FI)", "fi-FI,fi;q=0.9,en-US;q=0.8,en;q=0.7"),
        LangOption("el", "el", "el-GR", "EL", "Ελληνικά / Greek (EL)", "el-GR,el;q=0.9,en-US;q=0.8,en;q=0.7"),
        LangOption("he", "he", "he-IL", "HE", "עברית / Hebrew (HE)", "he-IL,he;q=0.9,en-US;q=0.8,en;q=0.7")
    )

    private val COUNTRY_AUTO_LANG = mapOf(
        "BD" to "bn",
        "IN" to "hi",
        "ID" to "id",
        "ES" to "es", "MX" to "es", "AR" to "es", "CO" to "es", "CL" to "es", "PE" to "es", "VE" to "es", "EC" to "es",
        "BR" to "pt", "PT" to "pt",
        "FR" to "fr", "BE" to "fr",
        "DE" to "de", "AT" to "de", "CH" to "de",
        "SA" to "ar", "AE" to "ar", "EG" to "ar", "MA" to "ar", "DZ" to "ar", "IQ" to "ar", "KW" to "ar", "QA" to "ar", "JO" to "ar",
        "TR" to "tr",
        "RU" to "ru", "KZ" to "ru", "BY" to "ru",
        "IT" to "it",
        "VN" to "vi",
        "JP" to "ja",
        "KR" to "ko",
        "TH" to "th",
        "CN" to "zh",
        "TW" to "zh-tw", "HK" to "zh-tw", "MO" to "zh-tw",
        "PL" to "pl",
        "NL" to "nl",
        "UA" to "uk",
        "PK" to "ur",
        "IR" to "fa",
        "MY" to "ms",
        "PH" to "tl",
        "RO" to "ro",
        "CZ" to "cs",
        "HU" to "hu",
        "SE" to "sv",
        "DK" to "da",
        "NO" to "no",
        "FI" to "fi",
        "GR" to "el",
        "IL" to "he"
    )

    fun normalizeLangCode(raw: String?): String {
        val c = raw?.trim()?.lowercase(Locale.ROOT).orEmpty()
        return when (c) {
            "pt-br", "pt_br" -> "pt"
            "zh-cn", "zh_cn" -> "zh"
            "zh_tw" -> "zh-tw"
            "nb", "nb-no", "nb_no" -> "no"
            else -> if (LANG_OPTIONS.any { it.code == c }) c else "en"
        }
    }

    fun resolveLanguageSpec(selectedLang: String?, countryCode: String?): LangOption {
        val sel = normalizeLangCode(selectedLang)
        val cc = countryCode?.trim()?.uppercase(Locale.ROOT).orEmpty()
        val effectiveCode = if (sel == "auto") COUNTRY_AUTO_LANG[cc] ?: "en" else sel
        val base = LANG_OPTIONS.firstOrNull { it.code == effectiveCode } ?: LANG_OPTIONS.first()
        if (base.code == "en" && (cc == "GB" || cc == "AU" || cc == "CA")) {
            val loc = "en-$cc"
            return base.copy(locale = loc, acceptHeader = "$loc,en;q=0.9")
        }
        return base
    }

    fun parseInstagramCookies(rawInput: String): List<Pair<String, String>> {
        var text = rawInput.trim()
        if (text.isEmpty()) return emptyList()

        // Strip common header prefix if pasted directly
        if (text.startsWith("cookie:", ignoreCase = true)) {
            text = text.substringAfter(":").trim()
        }

        val map = LinkedHashMap<String, String>()

        // 1. JSON array of cookie objects [{"name":"...", "value":"..."}]
        if (text.startsWith("[")) {
            try {
                val arr = JSONArray(text)
                for (i in 0 until arr.length()) {
                    val obj = arr.optJSONObject(i) ?: continue
                    val k = obj.optString("name", "").trim()
                    val v = obj.optString("value", "").trim()
                    if (k.isNotEmpty() && v.isNotEmpty()) {
                        map[k] = v
                    }
                }
            } catch (_: Exception) {
            }
        }

        // 2. TSV line exported from Sheet (pick the column containing cookies)
        if (map.isEmpty() && text.contains('\t')) {
            val cols = text.split('\t')
            val ckCol = cols.firstOrNull { col ->
                val low = col.lowercase(Locale.ROOT)
                low.contains("sessionid=") || low.contains("ds_user_id=") || low.contains("datr=")
            } ?: cols.lastOrNull { it.contains('=') }
            if (!ckCol.isNullOrBlank()) {
                text = ckCol.trim()
            }
        }

        // 3. Semicolon / newline separated key=value pairs
        if (map.isEmpty() && text.contains('=')) {
            val normalized = text.replace('\r', '\n').replace("\n", ";")
            for (part in normalized.split(';')) {
                val p = part.trim()
                if (p.isEmpty()) continue
                val eq = p.indexOf('=')
                if (eq <= 0) continue
                val k = p.substring(0, eq).trim()
                val v = p.substring(eq + 1).trim()
                val lowK = k.lowercase(Locale.ROOT)
                if (lowK in setOf("domain", "path", "expires", "max-age", "samesite", "priority")) continue
                if (k.isNotEmpty() && v.isNotEmpty() && v != "\"\"") {
                    map[k] = v
                }
            }
        }

        // 4. Raw sessionid token (e.g. "123456789%3Aabc..." or "123456789:abc...")
        if (map.isEmpty() && !text.contains(' ') && (text.contains("%3A", ignoreCase = true) || text.contains(':'))) {
            map["sessionid"] = text
        }

        // Auto-derive ds_user_id from sessionid prefix if omitted
        val sid = map["sessionid"]
        if (!sid.isNullOrBlank() && !map.containsKey("ds_user_id")) {
            val decodedSid = try {
                java.net.URLDecoder.decode(sid, "UTF-8")
            } catch (_: Exception) {
                sid
            }
            val prefix = decodedSid.substringBefore(':').trim()
            if (prefix.isNotEmpty() && prefix.all { it.isDigit() }) {
                map["ds_user_id"] = prefix
            }
        }

        return map.entries.map { it.key to it.value }
    }

    fun normalizeUserUrl(rawInput: String): String? {
        val raw = rawInput.trim()
        if (raw.isEmpty()) return null
        val lower = raw.lowercase(Locale.ROOT)
        if (lower.startsWith("http://") || lower.startsWith("https://")) {
            return raw
        }
        if (lower.startsWith("about:") || lower.startsWith("javascript:")) {
            return raw
        }
        if (!raw.contains(' ') && (raw.contains('.') || lower.startsWith("localhost"))) {
            return "https://$raw"
        }
        return "https://duckduckgo.com/?q=" + URLEncoder.encode(raw, "UTF-8")
    }

    fun shortDomain(url: String?): String {
        if (url.isNullOrBlank() || url == "about:blank" || url.startsWith(START_PAGE_BASE_URL)) {
            return "New Tab"
        }
        return try {
            val host = android.net.Uri.parse(url).host?.trim().orEmpty()
            if (host.isNotEmpty()) host else "New Tab"
        } catch (_: Exception) {
            "New Tab"
        }
    }

    const val ACCOUNTS_CENTER_APP_URL = "https://accountscenter.instagram.com/?theme=dark&entry_point=app_settings"
    const val ACCOUNTS_CENTER_CONTACT_URL = "https://accountscenter.instagram.com/youraccount/contact_points/?theme=dark&entry_point=app_settings"

    fun extractHostLower(url: String?): String {
        if (url.isNullOrBlank()) return ""
        return try {
            val uri = java.net.URI(url.trim())
            uri.host?.lowercase(Locale.ROOT).orEmpty()
        } catch (_: Exception) {
            try {
                android.net.Uri.parse(url).host?.lowercase(Locale.ROOT).orEmpty()
            } catch (_: Exception) {
                ""
            }
        }
    }

    fun isIgHostUrl(url: String?): Boolean {
        val host = extractHostLower(url)
        return host == "instagram.com" || host.endsWith(".instagram.com")
    }

    fun isFbHostUrl(url: String?): Boolean {
        val host = extractHostLower(url)
        return host == "facebook.com" || host.endsWith(".facebook.com") ||
            host == "fb.com" || host.endsWith(".fb.com")
    }

    fun shouldBlockAutoFacebookRedirect(
        targetUrl: String?,
        lastNonFbUrl: String?,
        currentUrl: String?,
        allowManualFacebookUntilMs: Long,
        nowMs: Long,
        autoMailOnRegistered: Boolean,
        contactStageTask: String?,
        postMailActionStage: String?
    ): Boolean {
        if (!isFbHostUrl(targetUrl)) return false
        if (nowMs < allowManualFacebookUntilMs) return false
        val hasContact = !contactStageTask.isNullOrBlank()
        val hasPostMail = !postMailActionStage.isNullOrBlank()
        if (!autoMailOnRegistered && !hasContact && !hasPostMail) return false
        val cameFromIg = isIgHostUrl(lastNonFbUrl) || isIgHostUrl(currentUrl)
        return cameFromIg || hasContact || hasPostMail
    }

    fun redirectTargetAfterBlockedFacebook(contactStageTask: String?): String {
        return if (!contactStageTask.isNullOrBlank()) {
            ACCOUNTS_CENTER_CONTACT_URL
        } else {
            ACCOUNTS_CENTER_APP_URL
        }
    }

    fun startPageHtml(proxy: ProxySettings, tabNum: Int, fpBadge: String): String {
        val proxyBadge = if (proxy.enabled && proxy.isConfigured()) {
            "<span style=\"color:#4ADE80;\">Proxy ON · ${htmlEscape(proxy.shortLabel())}</span>"
        } else if (proxy.isConfigured()) {
            "<span style=\"color:#94A3B8;\">Proxy OFF · ${htmlEscape(proxy.shortLabel())}</span>"
        } else {
            "<span style=\"color:#64748B;\">No Proxy · Direct Connection</span>"
        }
        return """
            <!DOCTYPE html>
            <html>
            <head>
              <meta charset="utf-8"/>
              <meta name="viewport" content="width=device-width,initial-scale=1,maximum-scale=1"/>
              <title>New Tab</title>
              <style>
                * { box-sizing: border-box; margin: 0; padding: 0; }
                body {
                  background: #0B0F15;
                  color: #E2E8F0;
                  font-family: -apple-system, BlinkMacSystemFont, "Segoe UI", Roboto, sans-serif;
                  min-height: 100vh;
                  display: flex;
                  align-items: center;
                  justify-content: center;
                  padding: 20px;
                }
                .card {
                  width: 100%;
                  max-width: 400px;
                  background: #111824;
                  border: 1px solid #1F2A3A;
                  border-radius: 18px;
                  padding: 24px 18px;
                  text-align: center;
                  box-shadow: 0 18px 42px rgba(0,0,0,0.45);
                }
                .badge {
                  display: inline-block;
                  font-size: 11px;
                  font-weight: 700;
                  letter-spacing: 0.4px;
                  padding: 4px 10px;
                  border-radius: 999px;
                  background: #0D1E17;
                  border: 1px solid #1E3A2A;
                  color: #4ADE80;
                  margin-bottom: 12px;
                }
                h1 {
                  font-size: 20px;
                  font-weight: 700;
                  color: #F8FAFC;
                  margin-bottom: 8px;
                }
                p {
                  font-size: 13px;
                  line-height: 1.5;
                  color: #94A3B8;
                  margin-bottom: 16px;
                }
                .meta {
                  font-size: 11.5px;
                  background: #0B1018;
                  border: 1px solid #1E293B;
                  border-radius: 10px;
                  padding: 8px 10px;
                  margin-bottom: 16px;
                  line-height: 1.45;
                  color: #CBD5E1;
                }
                .grid {
                  display: grid;
                  grid-template-columns: 1fr 1fr;
                  gap: 8px;
                  margin-top: 8px;
                }
                .chip {
                  display: block;
                  text-decoration: none;
                  background: #162030;
                  border: 1px solid #26354B;
                  color: #E2E8F0;
                  padding: 11px 10px;
                  border-radius: 10px;
                  font-size: 12.5px;
                  font-weight: 600;
                }
                .chip.primary {
                  grid-column: span 2;
                  background: #102A1D;
                  border-color: #22C55E;
                  color: #4ADE80;
                }
                .chip.ig {
                  grid-column: span 2;
                  background: #231325;
                  border-color: #E1306C;
                  color: #F472B6;
                }
              </style>
            </head>
            <body>
              <div class="card">
                <div class="badge">TAB $tabNum · ISOLATED SESSION</div>
                <h1>Ready to Browse</h1>
                <p>Type any URL in the address bar above and tap <b>Go</b>, or tap a quick link below. Manual signup + automatic Mail &amp; Cookie after <b>I agree</b>.</p>
                <div class="meta">
                  $proxyBadge<br/>
                  <span style="color:#64748B;font-size:10.5px;">${htmlEscape(fpBadge)}</span>
                </div>
                <div class="grid">
                  <a class="chip primary" href="https://www.instagram.com/accounts/emailsignup/">Instagram Sign Up</a>
                  <a class="chip ig" href="https://www.instagram.com/accounts/login/">Instagram Login</a>
                  <a class="chip" href="https://whoer.net/">Whoer.net</a>
                  <a class="chip" href="https://ipleak.net/">IPLeak.net</a>
                  <a class="chip" href="https://api.ipify.org/">Check IP</a>
                  <a class="chip" href="https://duckduckgo.com/">DuckDuckGo</a>
                </div>
              </div>
            </body>
            </html>
        """.trimIndent()
    }

    private fun htmlEscape(s: String): String = s
        .replace("&", "&amp;")
        .replace("<", "&lt;")
        .replace(">", "&gt;")
        .replace("\"", "&quot;")

    fun dp(ctx: Context, v: Int): Int = (v * ctx.resources.displayMetrics.density + 0.5f).toInt()

    private fun boxBg(fillHex: String, strokeHex: String, radiusDp: Float, ctx: Context): GradientDrawable {
        return GradientDrawable().apply {
            setColor(Color.parseColor(fillHex))
            setStroke(dp(ctx, 1), Color.parseColor(strokeHex))
            cornerRadius = dp(ctx, radiusDp.toInt()).toFloat()
        }
    }

    fun showProxySetDialog(
        ctx: Context,
        current: ProxySettings,
        onSave: (ProxySettings) -> Unit,
        onClear: () -> Unit
    ) {
        val wrap = LinearLayout(ctx).apply {
            orientation = LinearLayout.VERTICAL
            setBackgroundColor(Color.parseColor("#0F1520"))
            setPadding(dp(ctx, 18), dp(ctx, 16), dp(ctx, 18), dp(ctx, 14))
        }

        val title = TextView(ctx).apply {
            text = "Proxy Setup"
            textSize = 17f
            setTypeface(Typeface.DEFAULT_BOLD)
            setTextColor(Color.parseColor("#F8FAFC"))
        }
        wrap.addView(title)

        val subtitle = TextView(ctx).apply {
            text = "Paste host:port or host:port:user:pass, or fill fields below."
            textSize = 12f
            setTextColor(Color.parseColor("#94A3B8"))
            setPadding(0, dp(ctx, 4), 0, dp(ctx, 12))
        }
        wrap.addView(subtitle)

        fun darkField(hintStr: String, initVal: String, isPass: Boolean = false, num: Boolean = false): EditText {
            return EditText(ctx).apply {
                hint = hintStr
                setText(initVal)
                textSize = 13.5f
                setTextColor(Color.parseColor("#F8FAFC"))
                setHintTextColor(Color.parseColor("#64748B"))
                background = boxBg("#151D2B", "#2A374C", 8f, ctx)
                setPadding(dp(ctx, 12), dp(ctx, 10), dp(ctx, 12), dp(ctx, 10))
                setSingleLine(true)
                inputType = when {
                    isPass -> InputType.TYPE_CLASS_TEXT or InputType.TYPE_TEXT_VARIATION_VISIBLE_PASSWORD
                    num -> InputType.TYPE_CLASS_NUMBER
                    else -> InputType.TYPE_CLASS_TEXT or InputType.TYPE_TEXT_VARIATION_URI
                }
                layoutParams = LinearLayout.LayoutParams(
                    LinearLayout.LayoutParams.MATCH_PARENT,
                    LinearLayout.LayoutParams.WRAP_CONTENT
                ).apply {
                    bottomMargin = dp(ctx, 8)
                }
            }
        }

        var selectedType = current.normalizedType()
        val typeRow = LinearLayout(ctx).apply {
            orientation = LinearLayout.HORIZONTAL
            layoutParams = LinearLayout.LayoutParams(
                LinearLayout.LayoutParams.MATCH_PARENT,
                LinearLayout.LayoutParams.WRAP_CONTENT
            ).apply {
                bottomMargin = dp(ctx, 10)
            }
        }

        val httpBtn = Button(ctx).apply {
            text = "HTTP / HTTPS"
            textSize = 12f
            isAllCaps = false
            minimumHeight = dp(ctx, 40)
            layoutParams = LinearLayout.LayoutParams(0, dp(ctx, 40), 1f).apply { marginEnd = dp(ctx, 6) }
        }
        val socksBtn = Button(ctx).apply {
            text = "SOCKS5"
            textSize = 12f
            isAllCaps = false
            minimumHeight = dp(ctx, 40)
            layoutParams = LinearLayout.LayoutParams(0, dp(ctx, 40), 1f)
        }
        fun refreshTypeButtons() {
            val isHttp = selectedType == "HTTP"
            httpBtn.background = boxBg(if (isHttp) "#14532D" else "#161F2D", if (isHttp) "#22C55E" else "#2B384D", 8f, ctx)
            httpBtn.setTextColor(Color.parseColor(if (isHttp) "#86EFAC" else "#CBD5E1"))
            socksBtn.background = boxBg(if (!isHttp) "#14532D" else "#161F2D", if (!isHttp) "#22C55E" else "#2B384D", 8f, ctx)
            socksBtn.setTextColor(Color.parseColor(if (!isHttp) "#86EFAC" else "#CBD5E1"))
        }
        refreshTypeButtons()
        httpBtn.setOnClickListener { selectedType = "HTTP"; refreshTypeButtons() }
        socksBtn.setOnClickListener { selectedType = "SOCKS5"; refreshTypeButtons() }
        typeRow.addView(httpBtn)
        typeRow.addView(socksBtn)
        wrap.addView(typeRow)

        val quickPasteInput = darkField("Quick paste: host:port:user:pass (optional)", "")
        val hostInput = darkField("Proxy Host (e.g. us.cliproxy.io)", current.host)
        val portInput = darkField("Port (e.g. 3010)", if (current.port > 0) current.port.toString() else "", num = true)
        val userInput = darkField("Username (optional)", current.username)
        val passInput = darkField("Password (optional)", current.password, isPass = true)

        val applyQuickBtn = Button(ctx).apply {
            text = "Parse Quick Paste"
            textSize = 11.5f
            isAllCaps = false
            setTextColor(Color.parseColor("#93C5FD"))
            background = boxBg("#172554", "#2563EB", 7f, ctx)
            minimumHeight = dp(ctx, 36)
            layoutParams = LinearLayout.LayoutParams(
                LinearLayout.LayoutParams.MATCH_PARENT,
                dp(ctx, 36)
            ).apply { bottomMargin = dp(ctx, 10) }
            setOnClickListener {
                val parsed = ProxySettings.parseQuickString(quickPasteInput.text.toString(), selectedType)
                if (parsed != null) {
                    selectedType = parsed.type
                    refreshTypeButtons()
                    hostInput.setText(parsed.host)
                    portInput.setText(parsed.port.toString())
                    userInput.setText(parsed.username)
                    passInput.setText(parsed.password)
                }
            }
        }

        wrap.addView(quickPasteInput)
        wrap.addView(applyQuickBtn)
        wrap.addView(hostInput)
        wrap.addView(portInput)
        wrap.addView(userInput)
        wrap.addView(passInput)

        val btnRow = LinearLayout(ctx).apply {
            orientation = LinearLayout.HORIZONTAL
            layoutParams = LinearLayout.LayoutParams(
                LinearLayout.LayoutParams.MATCH_PARENT,
                LinearLayout.LayoutParams.WRAP_CONTENT
            ).apply { topMargin = dp(ctx, 6) }
        }

        val dlg = AlertDialog.Builder(ctx)
            .setView(ScrollView(ctx).apply { addView(wrap) })
            .create()

        val clearBtn = Button(ctx).apply {
            text = "Clear"
            textSize = 12.5f
            isAllCaps = false
            setTextColor(Color.parseColor("#FCA5A5"))
            background = boxBg("#2B1218", "#7F1D1D", 8f, ctx)
            minimumHeight = dp(ctx, 42)
            layoutParams = LinearLayout.LayoutParams(0, dp(ctx, 42), 0.9f).apply { marginEnd = dp(ctx, 6) }
            setOnClickListener {
                dlg.dismiss()
                onClear()
            }
        }
        val cancelBtn = Button(ctx).apply {
            text = "Cancel"
            textSize = 12.5f
            isAllCaps = false
            setTextColor(Color.parseColor("#CBD5E1"))
            background = boxBg("#1E293B", "#334155", 8f, ctx)
            minimumHeight = dp(ctx, 42)
            layoutParams = LinearLayout.LayoutParams(0, dp(ctx, 42), 0.9f).apply { marginEnd = dp(ctx, 6) }
            setOnClickListener { dlg.dismiss() }
        }
        val saveBtn = Button(ctx).apply {
            text = "Save & ON"
            textSize = 12.5f
            isAllCaps = false
            setTypeface(Typeface.DEFAULT_BOLD)
            setTextColor(Color.parseColor("#052E16"))
            background = boxBg("#22C55E", "#4ADE80", 8f, ctx)
            minimumHeight = dp(ctx, 42)
            layoutParams = LinearLayout.LayoutParams(0, dp(ctx, 42), 1.3f)
            setOnClickListener {
                val quickRaw = quickPasteInput.text.toString().trim()
                val rawHost = hostInput.text.toString().trim()
                val parsed = if (quickRaw.isNotEmpty()) {
                    ProxySettings.parseQuickString(quickRaw, selectedType)
                } else if (rawHost.contains(":")) {
                    ProxySettings.parseQuickString(rawHost, selectedType)
                } else {
                    null
                }
                val finalSettings = parsed ?: ProxySettings(
                    enabled = true,
                    type = selectedType,
                    host = rawHost,
                    port = portInput.text.toString().trim().toIntOrNull() ?: 0,
                    username = userInput.text.toString().trim(),
                    password = passInput.text.toString()
                )
                if (!finalSettings.isConfigured()) {
                    hostInput.error = "Valid host & port required"
                    return@setOnClickListener
                }
                dlg.dismiss()
                onSave(finalSettings.copy(enabled = true))
            }
        }

        btnRow.addView(clearBtn)
        btnRow.addView(cancelBtn)
        btnRow.addView(saveBtn)
        wrap.addView(btnRow)

        dlg.window?.setBackgroundDrawableResource(android.R.color.transparent)
        dlg.show()
    }

    fun showDataModal(
        ctx: Context,
        onClearTab1: () -> Unit,
        onClearTab2: () -> Unit,
        onClearAllAndRotate: () -> Unit
    ) {
        val wrap = LinearLayout(ctx).apply {
            orientation = LinearLayout.VERTICAL
            background = boxBg("#0F1520", "#243044", 14f, ctx)
            setPadding(dp(ctx, 18), dp(ctx, 16), dp(ctx, 18), dp(ctx, 14))
        }
        val title = TextView(ctx).apply {
            text = "Tab Data & Session Control"
            textSize = 16.5f
            setTypeface(Typeface.DEFAULT_BOLD)
            setTextColor(Color.parseColor("#F8FAFC"))
        }
        val desc = TextView(ctx).apply {
            text = "Wipe cookies, storage, cache and rotate browser fingerprint for a clean new registration."
            textSize = 12f
            setTextColor(Color.parseColor("#94A3B8"))
            setPadding(0, dp(ctx, 4), 0, dp(ctx, 14))
        }
        wrap.addView(title)
        wrap.addView(desc)

        val dlg = AlertDialog.Builder(ctx).setView(wrap).create()

        fun actionBtn(label: String, fill: String, stroke: String, txt: String, onTap: () -> Unit): Button {
            return Button(ctx).apply {
                text = label
                textSize = 13f
                isAllCaps = false
                setTypeface(Typeface.DEFAULT_BOLD)
                setTextColor(Color.parseColor(txt))
                background = boxBg(fill, stroke, 9f, ctx)
                minimumHeight = dp(ctx, 46)
                layoutParams = LinearLayout.LayoutParams(
                    LinearLayout.LayoutParams.MATCH_PARENT,
                    dp(ctx, 46)
                ).apply { bottomMargin = dp(ctx, 8) }
                setOnClickListener {
                    dlg.dismiss()
                    onTap()
                }
            }
        }

        wrap.addView(actionBtn("Clear Tab 1 Data & Rotate FP", "#172554", "#3B82F6", "#DBEAFE", onClearTab1))
        wrap.addView(actionBtn("Clear Tab 2 Data & Rotate FP", "#172554", "#3B82F6", "#DBEAFE", onClearTab2))
        wrap.addView(actionBtn("Clear ALL Tabs & Rotate FP", "#3B1219", "#EF4444", "#FECACA", onClearAllAndRotate))
        wrap.addView(actionBtn("Close", "#1E293B", "#334155", "#CBD5E1") {})

        dlg.window?.setBackgroundDrawableResource(android.R.color.transparent)
        dlg.show()
    }

    fun showLanguagePickerDialog(
        ctx: Context,
        currentCode: String,
        onSelect: (LangOption) -> Unit
    ) {
        val normCurrent = normalizeLangCode(currentCode)
        val wrap = LinearLayout(ctx).apply {
            orientation = LinearLayout.VERTICAL
            background = boxBg("#0F1520", "#243044", 14f, ctx)
            setPadding(dp(ctx, 16), dp(ctx, 16), dp(ctx, 16), dp(ctx, 12))
        }
        wrap.addView(TextView(ctx).apply {
            text = "Browser & Instagram Language"
            textSize = 16.5f
            setTypeface(Typeface.DEFAULT_BOLD)
            setTextColor(Color.parseColor("#F8FAFC"))
        })
        wrap.addView(TextView(ctx).apply {
            text = "Updates navigator language, Accept-Language headers, and Instagram display language."
            textSize = 12f
            setTextColor(Color.parseColor("#94A3B8"))
            setPadding(0, dp(ctx, 4), 0, dp(ctx, 12))
        })

        val dlg = AlertDialog.Builder(ctx).setView(ScrollView(ctx).apply { addView(wrap) }).create()

        for (opt in LANG_OPTIONS) {
            val active = opt.code == normCurrent
            val btn = Button(ctx).apply {
                text = if (active) "✓  ${opt.label}" else opt.label
                textSize = 12.5f
                isAllCaps = false
                gravity = Gravity.CENTER_VERTICAL or Gravity.START
                setPadding(dp(ctx, 14), 0, dp(ctx, 14), 0)
                setTypeface(if (active) Typeface.DEFAULT_BOLD else Typeface.DEFAULT)
                setTextColor(Color.parseColor(if (active) "#86EFAC" else "#E2E8F0"))
                background = boxBg(
                    if (active) "#0D2818" else "#151D2B",
                    if (active) "#22C55E" else "#263448",
                    8f,
                    ctx
                )
                minimumHeight = dp(ctx, 42)
                layoutParams = LinearLayout.LayoutParams(
                    LinearLayout.LayoutParams.MATCH_PARENT,
                    dp(ctx, 42)
                ).apply { bottomMargin = dp(ctx, 6) }
                setOnClickListener {
                    dlg.dismiss()
                    onSelect(opt)
                }
            }
            wrap.addView(btn)
        }

        wrap.addView(Button(ctx).apply {
            text = "Close"
            textSize = 12.5f
            isAllCaps = false
            setTextColor(Color.parseColor("#CBD5E1"))
            background = boxBg("#1E293B", "#334155", 8f, ctx)
            minimumHeight = dp(ctx, 42)
            layoutParams = LinearLayout.LayoutParams(
                LinearLayout.LayoutParams.MATCH_PARENT,
                dp(ctx, 42)
            ).apply { topMargin = dp(ctx, 4) }
            setOnClickListener { dlg.dismiss() }
        })

        dlg.window?.setBackgroundDrawableResource(android.R.color.transparent)
        dlg.show()
    }

    fun showCookieLoginDialog(
        ctx: Context,
        activeTabNum: Int,
        onLogin: (String) -> Unit
    ) {
        val wrap = LinearLayout(ctx).apply {
            orientation = LinearLayout.VERTICAL
            background = boxBg("#0F1520", "#243044", 14f, ctx)
            setPadding(dp(ctx, 18), dp(ctx, 16), dp(ctx, 18), dp(ctx, 14))
        }

        wrap.addView(TextView(ctx).apply {
            text = "Login with Cookie (Tab $activeTabNum)"
            textSize = 16.5f
            setTypeface(Typeface.DEFAULT_BOLD)
            setTextColor(Color.parseColor("#F8FAFC"))
        })

        wrap.addView(TextView(ctx).apply {
            text = "Paste Instagram cookie string, JSON export, Sheet TSV row, or sessionid. Tab $activeTabNum will reset with a clean session and log straight in."
            textSize = 12f
            setTextColor(Color.parseColor("#94A3B8"))
            setPadding(0, dp(ctx, 4), 0, dp(ctx, 12))
        })

        val cookieInput = EditText(ctx).apply {
            hint = "datr=...; mid=...; ds_user_id=...; sessionid=...; csrftoken=..."
            textSize = 12.5f
            setTextColor(Color.parseColor("#F8FAFC"))
            setHintTextColor(Color.parseColor("#64748B"))
            background = boxBg("#151D2B", "#2A374C", 8f, ctx)
            setPadding(dp(ctx, 12), dp(ctx, 10), dp(ctx, 12), dp(ctx, 10))
            minLines = 4
            maxLines = 8
            gravity = Gravity.TOP or Gravity.START
            isSingleLine = false
            inputType = InputType.TYPE_CLASS_TEXT or InputType.TYPE_TEXT_FLAG_MULTI_LINE
            layoutParams = LinearLayout.LayoutParams(
                LinearLayout.LayoutParams.MATCH_PARENT,
                LinearLayout.LayoutParams.WRAP_CONTENT
            ).apply { bottomMargin = dp(ctx, 12) }
        }
        wrap.addView(cookieInput)

        val dlg = AlertDialog.Builder(ctx)
            .setView(ScrollView(ctx).apply { addView(wrap) })
            .create()

        val btnRow = LinearLayout(ctx).apply {
            orientation = LinearLayout.HORIZONTAL
            layoutParams = LinearLayout.LayoutParams(
                LinearLayout.LayoutParams.MATCH_PARENT,
                LinearLayout.LayoutParams.WRAP_CONTENT
            )
        }

        btnRow.addView(Button(ctx).apply {
            text = "Clear"
            textSize = 12.5f
            isAllCaps = false
            setTextColor(Color.parseColor("#FCA5A5"))
            background = boxBg("#2B1218", "#7F1D1D", 8f, ctx)
            minimumHeight = dp(ctx, 42)
            layoutParams = LinearLayout.LayoutParams(0, dp(ctx, 42), 0.85f).apply { marginEnd = dp(ctx, 6) }
            setOnClickListener { cookieInput.setText("") }
        })
        btnRow.addView(Button(ctx).apply {
            text = "Cancel"
            textSize = 12.5f
            isAllCaps = false
            setTextColor(Color.parseColor("#CBD5E1"))
            background = boxBg("#1E293B", "#334155", 8f, ctx)
            minimumHeight = dp(ctx, 42)
            layoutParams = LinearLayout.LayoutParams(0, dp(ctx, 42), 0.9f).apply { marginEnd = dp(ctx, 6) }
            setOnClickListener { dlg.dismiss() }
        })
        btnRow.addView(Button(ctx).apply {
            text = "Login IG"
            textSize = 12.5f
            isAllCaps = false
            setTypeface(Typeface.DEFAULT_BOLD)
            setTextColor(Color.parseColor("#052E16"))
            background = boxBg("#22C55E", "#4ADE80", 8f, ctx)
            minimumHeight = dp(ctx, 42)
            layoutParams = LinearLayout.LayoutParams(0, dp(ctx, 42), 1.35f)
            setOnClickListener {
                val raw = cookieInput.text.toString().trim()
                val parsed = parseInstagramCookies(raw)
                val hasAuth = parsed.any {
                    it.first.equals("sessionid", ignoreCase = true) ||
                        it.first.equals("ds_user_id", ignoreCase = true)
                }
                if (parsed.isEmpty() || !hasAuth) {
                    cookieInput.error = "Paste valid Instagram cookie (must include sessionid)"
                    return@setOnClickListener
                }
                dlg.dismiss()
                onLogin(raw)
            }
        })

        wrap.addView(btnRow)
        dlg.window?.setBackgroundDrawableResource(android.R.color.transparent)
        dlg.show()
    }

    fun showSheetAndToolsDialog(
        ctx: Context,
        activeTabNum: Int,
        sheetRows: JSONArray,
        desktopMode: Boolean,
        devicePool: String,
        browserType: String,
        selectedLang: String,
        autoMailOnRegistered: Boolean,
        autoNameEnabled: Boolean,
        fpBadge: String,
        onToggleDesktop: () -> Unit,
        onTogglePool: () -> Unit,
        onToggleBrowser: () -> Unit,
        onSelectLanguage: () -> Unit,
        onToggleAutoMail: () -> Unit,
        onToggleAutoName: () -> Unit,
        onLoginByCookie: () -> Unit,
        onLoginRowCookie: (String) -> Unit,
        onRotateActiveFp: () -> Unit,
        onCopySingleCookie: (String) -> Unit,
        onCopyTsv: () -> Unit,
        onExportXlsx: () -> Unit,
        onDeleteRow: (Int) -> Unit,
        onClearSheet: () -> Unit
    ) {
        val wrap = LinearLayout(ctx).apply {
            orientation = LinearLayout.VERTICAL
            background = boxBg("#0F1520", "#243044", 14f, ctx)
            setPadding(dp(ctx, 16), dp(ctx, 16), dp(ctx, 16), dp(ctx, 14))
        }

        val dlg = AlertDialog.Builder(ctx).setView(ScrollView(ctx).apply { addView(wrap) }).create()

        val header = TextView(ctx).apply {
            text = "Saved Accounts & Tools (${sheetRows.length()})"
            textSize = 16.5f
            setTypeface(Typeface.DEFAULT_BOLD)
            setTextColor(Color.parseColor("#F8FAFC"))
        }
        wrap.addView(header)

        val fpText = TextView(ctx).apply {
            text = fpBadge
            textSize = 11f
            setTextColor(Color.parseColor("#94A3B8"))
            setPadding(0, dp(ctx, 3), 0, dp(ctx, 10))
        }
        wrap.addView(fpText)

        // Mode toggles row
        val togglesRow = LinearLayout(ctx).apply {
            orientation = LinearLayout.HORIZONTAL
            layoutParams = LinearLayout.LayoutParams(
                LinearLayout.LayoutParams.MATCH_PARENT,
                LinearLayout.LayoutParams.WRAP_CONTENT
            ).apply { bottomMargin = dp(ctx, 8) }
        }
        fun smallToggle(label: String, bg: String, stroke: String, onTap: () -> Unit): Button {
            return Button(ctx).apply {
                text = label
                textSize = 11.5f
                isAllCaps = false
                setTextColor(Color.WHITE)
                background = boxBg(bg, stroke, 7f, ctx)
                minimumHeight = dp(ctx, 38)
                layoutParams = LinearLayout.LayoutParams(0, dp(ctx, 38), 1f).apply { marginEnd = dp(ctx, 6) }
                setOnClickListener { dlg.dismiss(); onTap() }
            }
        }
        togglesRow.addView(
            smallToggle(
                if (desktopMode) "Desk: ON" else "Mobile",
                if (desktopMode) "#0284C7" else "#1E293B",
                if (desktopMode) "#38BDF8" else "#334155",
                onToggleDesktop
            )
        )
        val poolLabel = when (devicePool.lowercase(Locale.ROOT)) {
            "iphone" -> "Pool: iPhone"
            "android" -> "Pool: Android"
            else -> "Pool: Mix"
        }
        togglesRow.addView(smallToggle(poolLabel, "#0F766E", "#2DD4BF", onTogglePool))
        togglesRow.addView(smallToggle("Rotate FP", "#1D4ED8", "#60A5FA", onRotateActiveFp).apply {
            (layoutParams as LinearLayout.LayoutParams).marginEnd = 0
        })
        wrap.addView(togglesRow)

        val browserLangRow = LinearLayout(ctx).apply {
            orientation = LinearLayout.HORIZONTAL
            layoutParams = LinearLayout.LayoutParams(
                LinearLayout.LayoutParams.MATCH_PARENT,
                LinearLayout.LayoutParams.WRAP_CONTENT
            ).apply { bottomMargin = dp(ctx, 8) }
        }
        val normBrowser = browserType.trim().lowercase(Locale.ROOT)
        val (browserLabel, browserBg, browserStroke) = when (normBrowser) {
            "firefox" -> Triple("Browser: Firefox", "#431407", "#F97316")
            "chrome" -> Triple("Browser: Chrome", "#1E293B", "#64748B")
            else -> Triple("Browser: Mix (FF+CR)", "#3B2F0B", "#F59E0B")
        }
        browserLangRow.addView(smallToggle(browserLabel, browserBg, browserStroke, onToggleBrowser))
        val langSpec = LANG_OPTIONS.firstOrNull { it.code == normalizeLangCode(selectedLang) } ?: LANG_OPTIONS.first()
        browserLangRow.addView(
            smallToggle("Lang: ${langSpec.shortTag}", "#1E1B4B", "#6366F1", onSelectLanguage).apply {
                (layoutParams as LinearLayout.LayoutParams).marginEnd = 0
            }
        )
        wrap.addView(browserLangRow)

        val mailToggleBtn = Button(ctx).apply {
            text = if (autoMailOnRegistered) {
                "Auto TempMail + Cookie after I Agree: ON"
            } else {
                "Auto TempMail + Cookie after I Agree: OFF"
            }
            textSize = 12f
            isAllCaps = false
            setTextColor(Color.WHITE)
            background = boxBg(
                if (autoMailOnRegistered) "#065F46" else "#1E293B",
                if (autoMailOnRegistered) "#10B981" else "#334155",
                8f,
                ctx
            )
            minimumHeight = dp(ctx, 40)
            layoutParams = LinearLayout.LayoutParams(
                LinearLayout.LayoutParams.MATCH_PARENT,
                dp(ctx, 40)
            ).apply { bottomMargin = dp(ctx, 8) }
            setOnClickListener { dlg.dismiss(); onToggleAutoMail() }
        }
        wrap.addView(mailToggleBtn)

        val nameToggleBtn = Button(ctx).apply {
            text = if (autoNameEnabled) {
                "Auto Name (What's your name?): ON"
            } else {
                "Auto Name (What's your name?): OFF"
            }
            textSize = 12f
            isAllCaps = false
            setTextColor(Color.WHITE)
            background = boxBg(
                if (autoNameEnabled) "#065F46" else "#1E293B",
                if (autoNameEnabled) "#10B981" else "#334155",
                8f,
                ctx
            )
            minimumHeight = dp(ctx, 40)
            layoutParams = LinearLayout.LayoutParams(
                LinearLayout.LayoutParams.MATCH_PARENT,
                dp(ctx, 40)
            ).apply { bottomMargin = dp(ctx, 8) }
            setOnClickListener { dlg.dismiss(); onToggleAutoName() }
        }
        wrap.addView(nameToggleBtn)

        val cookieLoginBtn = Button(ctx).apply {
            text = "Login with Cookie (Tab $activeTabNum)"
            textSize = 12f
            isAllCaps = false
            setTypeface(Typeface.DEFAULT_BOLD)
            setTextColor(Color.parseColor("#E0F2FE"))
            background = boxBg("#0C4A6E", "#38BDF8", 8f, ctx)
            minimumHeight = dp(ctx, 40)
            layoutParams = LinearLayout.LayoutParams(
                LinearLayout.LayoutParams.MATCH_PARENT,
                dp(ctx, 40)
            ).apply { bottomMargin = dp(ctx, 12) }
            setOnClickListener { dlg.dismiss(); onLoginByCookie() }
        }
        wrap.addView(cookieLoginBtn)

        val listBox = LinearLayout(ctx).apply {
            orientation = LinearLayout.VERTICAL
            background = boxBg("#0B1018", "#1E293B", 10f, ctx)
            setPadding(dp(ctx, 10), dp(ctx, 8), dp(ctx, 10), dp(ctx, 8))
            layoutParams = LinearLayout.LayoutParams(
                LinearLayout.LayoutParams.MATCH_PARENT,
                LinearLayout.LayoutParams.WRAP_CONTENT
            ).apply { bottomMargin = dp(ctx, 10) }
        }
        if (sheetRows.length() == 0) {
            listBox.addView(TextView(ctx).apply {
                text = "No saved accounts yet.\nFinish manual signup + I agree to auto-add TempMail & save cookie."
                textSize = 12f
                setTextColor(Color.parseColor("#64748B"))
                gravity = Gravity.CENTER
                setPadding(dp(ctx, 6), dp(ctx, 14), dp(ctx, 6), dp(ctx, 14))
            })
        } else {
            for (i in (sheetRows.length() - 1) downTo 0) {
                val r = sheetRows.optJSONObject(i) ?: continue
                val num = r.optString("number", "")
                val usr = r.optString("user", "")
                val mail = r.optString("email", "")
                val pass = r.optString("pass", "")
                val cookie = r.optString("cookie", "")
                val rowView = LinearLayout(ctx).apply {
                    orientation = LinearLayout.HORIZONTAL
                    gravity = Gravity.CENTER_VERTICAL
                    setPadding(0, dp(ctx, 5), 0, dp(ctx, 5))
                }
                val label = TextView(ctx).apply {
                    val mainName = usr.ifBlank { num }.ifBlank { "Account" }
                    val mailStr = mail.ifBlank { "Pending Mail" }
                    val passStr = if (pass.isNotBlank()) " · $pass" else ""
                    text = "$mainName\n$mailStr$passStr"
                    textSize = 11.5f
                    setTextColor(Color.parseColor("#E2E8F0"))
                    maxLines = 2
                    ellipsize = TextUtils.TruncateAt.END
                    layoutParams = LinearLayout.LayoutParams(0, LinearLayout.LayoutParams.WRAP_CONTENT, 1f).apply {
                        marginEnd = dp(ctx, 6)
                    }
                }
                val copyBtn = Button(ctx).apply {
                    text = if (cookie.isNotBlank()) "Cookie" else "No CK"
                    textSize = 10.5f
                    isAllCaps = false
                    setTextColor(Color.WHITE)
                    background = boxBg(if (cookie.isNotBlank()) "#14532D" else "#334155", if (cookie.isNotBlank()) "#22C55E" else "#475569", 6f, ctx)
                    setPadding(dp(ctx, 8), 0, dp(ctx, 8), 0)
                    minimumHeight = dp(ctx, 32)
                    layoutParams = LinearLayout.LayoutParams(LinearLayout.LayoutParams.WRAP_CONTENT, dp(ctx, 32)).apply {
                        marginEnd = dp(ctx, 4)
                    }
                    setOnClickListener { onCopySingleCookie(cookie) }
                }
                val loginBtn = if (cookie.isNotBlank()) {
                    Button(ctx).apply {
                        text = "Login"
                        textSize = 10.5f
                        isAllCaps = false
                        setTextColor(Color.parseColor("#DBEAFE"))
                        background = boxBg("#1D4ED8", "#60A5FA", 6f, ctx)
                        setPadding(dp(ctx, 8), 0, dp(ctx, 8), 0)
                        minimumHeight = dp(ctx, 32)
                        layoutParams = LinearLayout.LayoutParams(LinearLayout.LayoutParams.WRAP_CONTENT, dp(ctx, 32)).apply {
                            marginEnd = dp(ctx, 4)
                        }
                        setOnClickListener {
                            dlg.dismiss()
                            onLoginRowCookie(cookie)
                        }
                    }
                } else null
                val delBtn = Button(ctx).apply {
                    text = "✕"
                    textSize = 11f
                    setTextColor(Color.parseColor("#FECACA"))
                    background = boxBg("#450A0A", "#DC2626", 6f, ctx)
                    setPadding(dp(ctx, 8), 0, dp(ctx, 8), 0)
                    minimumHeight = dp(ctx, 32)
                    layoutParams = LinearLayout.LayoutParams(dp(ctx, 34), dp(ctx, 32))
                    setOnClickListener {
                        dlg.dismiss()
                        onDeleteRow(i)
                    }
                }
                rowView.addView(label)
                rowView.addView(copyBtn)
                if (loginBtn != null) rowView.addView(loginBtn)
                rowView.addView(delBtn)
                listBox.addView(rowView)
            }
        }
        wrap.addView(listBox)

        val exportRow = LinearLayout(ctx).apply {
            orientation = LinearLayout.HORIZONTAL
            layoutParams = LinearLayout.LayoutParams(
                LinearLayout.LayoutParams.MATCH_PARENT,
                LinearLayout.LayoutParams.WRAP_CONTENT
            ).apply { bottomMargin = dp(ctx, 8) }
        }
        exportRow.addView(Button(ctx).apply {
            text = "Copy All (TSV)"
            textSize = 12f
            isAllCaps = false
            setTextColor(Color.WHITE)
            background = boxBg("#1D4ED8", "#3B82F6", 8f, ctx)
            minimumHeight = dp(ctx, 40)
            layoutParams = LinearLayout.LayoutParams(0, dp(ctx, 40), 1f).apply { marginEnd = dp(ctx, 6) }
            setOnClickListener { onCopyTsv() }
        })
        exportRow.addView(Button(ctx).apply {
            text = "Export .XLSX"
            textSize = 12f
            isAllCaps = false
            setTextColor(Color.WHITE)
            background = boxBg("#059669", "#10B981", 8f, ctx)
            minimumHeight = dp(ctx, 40)
            layoutParams = LinearLayout.LayoutParams(0, dp(ctx, 40), 1f)
            setOnClickListener { dlg.dismiss(); onExportXlsx() }
        })
        wrap.addView(exportRow)

        val bottomRow = LinearLayout(ctx).apply {
            orientation = LinearLayout.HORIZONTAL
            layoutParams = LinearLayout.LayoutParams(
                LinearLayout.LayoutParams.MATCH_PARENT,
                LinearLayout.LayoutParams.WRAP_CONTENT
            )
        }
        bottomRow.addView(Button(ctx).apply {
            text = "Clear Sheet"
            textSize = 12f
            isAllCaps = false
            setTextColor(Color.parseColor("#FCA5A5"))
            background = boxBg("#2B1218", "#7F1D1D", 8f, ctx)
            minimumHeight = dp(ctx, 40)
            layoutParams = LinearLayout.LayoutParams(0, dp(ctx, 40), 1f).apply { marginEnd = dp(ctx, 6) }
            setOnClickListener { dlg.dismiss(); onClearSheet() }
        })
        bottomRow.addView(Button(ctx).apply {
            text = "Close"
            textSize = 12f
            isAllCaps = false
            setTextColor(Color.parseColor("#CBD5E1"))
            background = boxBg("#1E293B", "#334155", 8f, ctx)
            minimumHeight = dp(ctx, 40)
            layoutParams = LinearLayout.LayoutParams(0, dp(ctx, 40), 1f)
            setOnClickListener { dlg.dismiss() }
        })
        wrap.addView(bottomRow)

        dlg.window?.setBackgroundDrawableResource(android.R.color.transparent)
        dlg.show()
    }

    private fun xmlEsc(raw: String): String {
        val cleaned = buildString(raw.length) {
            for (ch in raw) {
                val code = ch.code
                if (code >= 0x20 || code == 0x09 || code == 0x0A || code == 0x0D) append(ch)
            }
        }
        return cleaned
            .replace("&", "&amp;")
            .replace("<", "&lt;")
            .replace(">", "&gt;")
            .replace("\"", "&quot;")
            .replace("'", "&apos;")
    }

    private fun colLetters(idx: Int): String {
        var n = idx + 1
        val sb = StringBuilder()
        while (n > 0) {
            val m = (n - 1) % 26
            sb.insert(0, ('A'.code + m).toChar())
            n = (n - 1) / 26
        }
        return sb.toString()
    }

    fun buildXlsxBytes(sheetLines: JSONArray): ByteArray {
        val rows = ArrayList<List<String>>(sheetLines.length() + 1)
        rows.add(listOf("Number", "Username", "Email", "Password", "Cookie"))
        for (i in 0 until sheetLines.length()) {
            val r = sheetLines.optJSONObject(i) ?: continue
            rows.add(
                listOf(
                    r.optString("number", ""),
                    r.optString("user", ""),
                    r.optString("email", ""),
                    r.optString("pass", ""),
                    r.optString("cookie", "")
                )
            )
        }
        val sharedList = ArrayList<String>()
        val sharedMap = HashMap<String, Int>()
        var totalStrings = 0
        fun sid(str: String): Int {
            totalStrings++
            return sharedMap[str] ?: run {
                val id = sharedList.size
                sharedList.add(str)
                sharedMap[str] = id
                id
            }
        }

        val sheetRowsXml = StringBuilder()
        for ((rIdx, row) in rows.withIndex()) {
            sheetRowsXml.append("<row r=\"").append(rIdx + 1).append("\">")
            for ((cIdx, value) in row.withIndex()) {
                val id = sid(value)
                val styleAttr = if (rIdx == 0) " s=\"1\"" else ""
                sheetRowsXml.append("<c r=\"").append(colLetters(cIdx)).append(rIdx + 1).append("\"")
                    .append(styleAttr).append(" t=\"s\"><v>").append(id).append("</v></c>")
            }
            sheetRowsXml.append("</row>")
        }
        val sharedItemsXml = StringBuilder()
        for (s in sharedList) {
            sharedItemsXml.append("<si><t xml:space=\"preserve\">").append(xmlEsc(s)).append("</t></si>")
        }
        val maxRow = rows.size

        val entries = linkedMapOf(
            "[Content_Types].xml" to """<?xml version="1.0" encoding="UTF-8" standalone="yes"?><Types xmlns="http://schemas.openxmlformats.org/package/2006/content-types"><Default Extension="rels" ContentType="application/vnd.openxmlformats-officedocument.relationships+xml"/><Default Extension="xml" ContentType="application/xml"/><Override PartName="/xl/workbook.xml" ContentType="application/vnd.openxmlformats-officedocument.spreadsheetml.sheet.main+xml"/><Override PartName="/xl/worksheets/sheet1.xml" ContentType="application/vnd.openxmlformats-officedocument.spreadsheetml.worksheet+xml"/><Override PartName="/xl/styles.xml" ContentType="application/vnd.openxmlformats-officedocument.spreadsheetml.styles+xml"/><Override PartName="/xl/sharedStrings.xml" ContentType="application/vnd.openxmlformats-officedocument.spreadsheetml.sharedStrings+xml"/></Types>""",
            "_rels/.rels" to """<?xml version="1.0" encoding="UTF-8" standalone="yes"?><Relationships xmlns="http://schemas.openxmlformats.org/package/2006/relationships"><Relationship Id="rId1" Type="http://schemas.openxmlformats.org/officeDocument/2006/relationships/officeDocument" Target="xl/workbook.xml"/></Relationships>""",
            "xl/workbook.xml" to """<?xml version="1.0" encoding="UTF-8" standalone="yes"?><workbook xmlns="http://schemas.openxmlformats.org/spreadsheetml/2006/main" xmlns:r="http://schemas.openxmlformats.org/officeDocument/2006/relationships"><bookViews><workbookView xWindow="0" yWindow="0" windowWidth="16000" windowHeight="10000"/></bookViews><sheets><sheet name="Accounts" sheetId="1" r:id="rId1"/></sheets></workbook>""",
            "xl/_rels/workbook.xml.rels" to """<?xml version="1.0" encoding="UTF-8" standalone="yes"?><Relationships xmlns="http://schemas.openxmlformats.org/package/2006/relationships"><Relationship Id="rId1" Type="http://schemas.openxmlformats.org/officeDocument/2006/relationships/worksheet" Target="worksheets/sheet1.xml"/><Relationship Id="rId2" Type="http://schemas.openxmlformats.org/officeDocument/2006/relationships/styles" Target="styles.xml"/><Relationship Id="rId3" Type="http://schemas.openxmlformats.org/officeDocument/2006/relationships/sharedStrings" Target="sharedStrings.xml"/></Relationships>""",
            "xl/styles.xml" to """<?xml version="1.0" encoding="UTF-8" standalone="yes"?><styleSheet xmlns="http://schemas.openxmlformats.org/spreadsheetml/2006/main"><fonts count="2"><font><sz val="11"/><name val="Calibri"/></font><font><b/><sz val="11"/><name val="Calibri"/></font></fonts><fills count="2"><fill><patternFill patternType="none"/></fill><fill><patternFill patternType="gray125"/></fill></fills><borders count="1"><border><left/><right/><top/><bottom/><diagonal/></border></borders><cellStyleXfs count="1"><xf numFmtId="0" fontId="0" fillId="0" borderId="0"/></cellStyleXfs><cellXfs count="2"><xf numFmtId="0" fontId="0" fillId="0" borderId="0" xfId="0"/><xf numFmtId="0" fontId="1" fillId="0" borderId="0" xfId="0" applyFont="1"/></cellXfs><cellStyles count="1"><cellStyle name="Normal" xfId="0" builtinId="0"/></cellStyles></styleSheet>""",
            "xl/sharedStrings.xml" to """<?xml version="1.0" encoding="UTF-8" standalone="yes"?><sst xmlns="http://schemas.openxmlformats.org/package/2006/main" count="$totalStrings" uniqueCount="${sharedList.size}">$sharedItemsXml</sst>""",
            "xl/worksheets/sheet1.xml" to """<?xml version="1.0" encoding="UTF-8" standalone="yes"?><worksheet xmlns="http://schemas.openxmlformats.org/spreadsheetml/2006/main"><dimension ref="A1:E$maxRow"/><sheetViews><sheetView tabSelected="1" workbookViewId="0"/></sheetViews><sheetFormatPr defaultRowHeight="15"/><cols><col min="1" max="1" width="22" customWidth="1"/><col min="2" max="2" width="22" customWidth="1"/><col min="3" max="3" width="32" customWidth="1"/><col min="4" max="4" width="18" customWidth="1"/><col min="5" max="5" width="60" customWidth="1"/></cols><sheetData>$sheetRowsXml</sheetData></worksheet>"""
        )

        val baos = ByteArrayOutputStream()
        ZipOutputStream(baos).use { zos ->
            for ((name, xml) in entries) {
                zos.putNextEntry(ZipEntry(name))
                zos.write(xml.toByteArray(StandardCharsets.UTF_8))
                zos.closeEntry()
            }
        }
        return baos.toByteArray()
    }
}
