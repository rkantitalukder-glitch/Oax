package com.example

import android.annotation.SuppressLint
import android.app.DownloadManager
import android.content.ClipData
import android.content.ClipboardManager
import android.content.ContentValues
import android.content.Context
import android.content.Intent
import android.graphics.Bitmap
import android.graphics.Color
import android.graphics.Outline
import android.graphics.Typeface
import android.graphics.drawable.GradientDrawable
import android.net.Uri
import android.os.Build
import android.os.Bundle
import android.os.Environment
import android.os.Handler
import android.os.Looper
import android.os.Message
import android.provider.MediaStore
import android.text.InputType
import android.text.TextUtils
import android.util.Base64
import android.util.TypedValue
import android.view.Gravity
import android.view.View
import android.view.ViewGroup
import android.view.ViewOutlineProvider
import android.view.WindowManager
import android.view.inputmethod.EditorInfo
import android.view.inputmethod.InputMethodManager
import android.webkit.CookieManager
import android.webkit.HttpAuthHandler
import android.webkit.JavascriptInterface
import android.webkit.ValueCallback
import android.webkit.WebChromeClient
import android.webkit.WebResourceRequest
import android.webkit.WebSettings
import android.webkit.WebStorage
import android.webkit.WebView
import android.webkit.WebViewClient
import android.webkit.WebViewDatabase
import android.widget.Button
import android.widget.EditText
import android.widget.FrameLayout
import android.widget.ImageView
import android.widget.LinearLayout
import android.widget.ProgressBar
import android.widget.TextView
import android.widget.Toast
import androidx.activity.ComponentActivity
import androidx.activity.OnBackPressedCallback
import androidx.activity.result.ActivityResultLauncher
import androidx.activity.result.contract.ActivityResultContracts
import androidx.core.content.ContextCompat
import androidx.core.view.ViewCompat
import androidx.core.view.WindowCompat
import androidx.core.view.WindowInsetsCompat
import androidx.core.widget.TextViewCompat
import androidx.webkit.Profile
import androidx.webkit.ProfileStore
import androidx.webkit.ProxyConfig
import androidx.webkit.ProxyController
import androidx.webkit.UserAgentMetadata
import androidx.webkit.WebSettingsCompat
import androidx.webkit.WebViewCompat
import androidx.webkit.WebViewFeature
import com.metashop.igweb.gate.LicenseGate
import org.json.JSONArray
import org.json.JSONObject
import java.io.File
import java.io.FileOutputStream
import java.net.Authenticator
import java.net.HttpURLConnection
import java.net.InetSocketAddress
import java.net.PasswordAuthentication
import java.net.Proxy
import java.net.URL
import java.net.URLEncoder
import java.text.SimpleDateFormat
import java.util.Date
import java.util.Locale
import java.util.Random
import java.util.UUID
import java.util.concurrent.CountDownLatch
import java.util.concurrent.Executor
import java.util.concurrent.TimeUnit

class MainActivity : ComponentActivity() {

    private val main = Handler(Looper.getMainLooper())
    private val refresh = Handler(Looper.getMainLooper())
    private val rnd = Random()

    private val SIGNUP_URL = "https://www.instagram.com/accounts/emailsignup/"
    private val LOGIN_URL = "https://www.instagram.com/accounts/login/"

    private inner class TabSlot(val index: Int) {
        var webView: WebView? = null
        var alive: Boolean = false
        var currentUrl: String = ""
        var isStartPage: Boolean = true
        var fp: JSONObject? = null
        var pendingFp: JSONObject? = null
        var authRetryCount: Int = 0
        var lastAuthHost: String = ""
        var lastAuthAt: Long = 0L
        var allowManualFacebookUntil: Long = 0L
        var lastNonFbUrl: String = ""
        var lastFbRedirectAt: Long = 0L
    }

    private val tabs = Array(2) { TabSlot(it) }
    private var activeTabIndex = 0
    private var multiProfileSupported = false

    private lateinit var rootContainer: LinearLayout
    private lateinit var webViewContainer: FrameLayout
    private lateinit var progressBar: ProgressBar
    private lateinit var statusView: TextView
    private lateinit var proxySetButton: Button
    private lateinit var proxyToggleButton: Button
    private lateinit var urlInput: EditText
    private lateinit var goButton: Button
    private lateinit var backNavButton: Button
    private lateinit var fwdNavButton: Button
    private lateinit var reloadNavButton: Button
    private lateinit var dataButton: Button
    private lateinit var autoMailButton: Button
    private lateinit var autoNameButton: Button
    private lateinit var sheetButton: Button
    private lateinit var copyCookieButton: Button
    private lateinit var dlButton: Button

    private val tabCardLayouts = arrayOfNulls<LinearLayout>(2)
    private val tabTitleViews = arrayOfNulls<TextView>(2)
    private val tabDomainViews = arrayOfNulls<TextView>(2)
    private val tabReloadViews = arrayOfNulls<TextView>(2)

    private var filePathCallback: ValueCallback<Array<Uri>>? = null
    private lateinit var fileChooserLauncher: ActivityResultLauncher<Intent>

    private var downloadsCount = 0
    private var lastSavedName = ""

    private val stateLock = Object()
    private var state: JSONObject = defaultState()
    @Volatile
    private var proxySettings: ProxySettings = ProxySettings()
    @Volatile
    private var cachedIpGeo: JSONObject? = null
    @Volatile
    private var cachedIpGeoAt: Long = 0L
    @Volatile
    private var lastLiveGeoCc: String = ""
    @Volatile
    private var lastWebReqStatus: String = ""
    @Volatile
    private var lastWebReqAt: Long = 0L
    @Volatile
    private var realChromeMajor: Int = 0
    @Volatile
    private var realChromeVersion: String = ""
    private val ipGeoLock = Object()
    private val assetCache = HashMap<String, String>()

    private val proxyExecutor: Executor by lazy { ContextCompat.getMainExecutor(this) }

    private val TEMP_DOMAINS = listOf(
        "mailto.plus",
        "fexpost.com",
        "fexbox.org",
        "fextemp.com",
        "merepost.com",
        "any.pink",
        "rover.info",
        "mailbox.in.ua"
    )

    private val OTP_CTX = listOf(
        Regex("(?:confirmation|verification|security|login|instagram|meta)\\s*code\\s*(?:is|:)?\\s*#?\\s*(\\d{6,8})\\b", RegexOption.IGNORE_CASE),
        Regex("(?:enter\\s+(?:this|the)\\s+code|use\\s+(?:this|the)\\s+code|confirm\\s+your\\s+email)[^0-9]{0,50}(\\d{6,8})\\b", RegexOption.IGNORE_CASE),
        Regex("\\b(\\d{6,8})\\s*(?:is your|is the)\\s*(?:instagram|meta|confirmation|verification|security)\\s*code", RegexOption.IGNORE_CASE),
        Regex("\\bcode\\s*[:\\-]\\s*(\\d{6,8})\\b", RegexOption.IGNORE_CASE)
    )
    private val HEX6 = Regex("#[0-9a-f]{6}\\b", RegexOption.IGNORE_CASE)
    private val STANDALONE6 = Regex("(?:^|[^\\d])(\\d{6})(?:[^\\d]|$)")

    private val refreshLoop: Runnable = object : Runnable {
        override fun run() {
            if (!isFinishing && !isDestroyed) {
                refreshUi()
                refresh.postDelayed(this, 850L)
            }
        }
    }

    private fun activeTab(): TabSlot = tabs[activeTabIndex.coerceIn(0, 1)]
    private fun activeWebView(): WebView? = activeTab().webView

    private fun profileNameForTab(tabIndex: Int): String = "igpro_tab_${tabIndex + 1}"

    private fun getCookieManagerForTab(tabIndex: Int): CookieManager {
        if (multiProfileSupported) {
            try {
                val wv = tabs[tabIndex].webView
                if (wv != null) {
                    return WebViewCompat.getProfile(wv).cookieManager
                }
                return ProfileStore.getInstance().getOrCreateProfile(profileNameForTab(tabIndex)).cookieManager
            } catch (_: Exception) {
            }
        }
        return CookieManager.getInstance()
    }

    private fun getWebStorageForTab(tabIndex: Int): WebStorage {
        if (multiProfileSupported) {
            try {
                val wv = tabs[tabIndex].webView
                if (wv != null) {
                    return WebViewCompat.getProfile(wv).webStorage
                }
                return ProfileStore.getInstance().getOrCreateProfile(profileNameForTab(tabIndex)).webStorage
            } catch (_: Exception) {
            }
        }
        return WebStorage.getInstance()
    }

    private fun normalizeDevicePool(raw: String?): String {
        return when (raw?.trim()?.lowercase(Locale.ROOT)) {
            "iphone" -> "iphone"
            "android" -> "android"
            else -> "mix"
        }
    }

    private fun normalizeBrowserType(raw: String?): String {
        return when (raw?.trim()?.lowercase(Locale.ROOT)) {
            "chrome" -> "chrome"
            "firefox", "ff", "gecko" -> "firefox"
            else -> "mix"
        }
    }

    private fun normalizeSelectedLang(raw: String?): String = BrowserHelpers.normalizeLangCode(raw)

    private fun defaultState(): JSONObject = JSONObject().apply {
        put("queue", JSONArray())
        put("password", "")
        put("running", false)
        put("autoClearNext", false)
        put("autoProfilePhoto", false)
        put("autoMailOnRegistered", true)
        put("autoNameEnabled", true)
        put("multiLang", false)
        put("selectedLang", "en")
        put("browserType", "mix")
        put("desktopMode", false)
        put("devicePool", "mix")
        put("webSenderEnabled", true)
        put("startedTaskId", "")
        put("profilePendingTask", "")
        put("profileEditArrivedAt", 0)
        put("notNowHandledTask", "")
        put("profileChangeClickedTask", "")
        put("profileChangeClickedAt", 0)
        put("profileFileAttachedTask", "")
        put("profileFileAttachedAt", 0)
        put("profileStyleArrivedAt", 0)
        put("profileSaveClickedTask", "")
        put("profileSaveClickedAt", 0)
        put("profileToastSeenAt", 0)
        put("profileDoneTask", "")
        put("profileBeforeImgSrc", "")
        put("profilePostSaveRecheckedTask", "")
        put("profileSaveRetryUsedTask", "")
        put("contactStageTask", "")
        put("contactEmail", "")
        put("contactFetchedCode", "")
        put("contactEmailSubmittedAt", 0)
        put("contactCodeFilledAt", 0)
        put("contactAddedSeenAt", 0)
        put("contactCodeScreenSince", 0)
        put("contactResendUsedTask", "")
        put("emailDoneTask", "")
        put("contactDialogSeenAt", 0)
        put("completedCount", 0)
        put("skippedCount", 0)
        put("lastUsername", "")
        put("lastUsernameVerifiedTask", "")
        put("lastManualUser", "")
        put("lastManualPass", "")
        put("completedDsUserIds", JSONArray())
        put("cookieLoginDsUid", "")
        put("postMailActionStage", "")
        put("postMailTaskId", "")
        put("postMailStartedAt", 0)
        put("postMailAddIgClickedAt", 0)
        put("statusMsg", "Ready · Manual Browser")
        put("deviceProfile", "")
        put("customProfiles", JSONArray())
        put("sheetLines", JSONArray())
        put("proxy", ProxySettings().toJson())
    }

    private fun stateFile(): File = File(filesDir, "meta_shop_pro_v8.json")
    private fun stateBakFile(): File = File(filesDir, "meta_shop_pro_v8.json.bak")
    private fun stateTmpFile(): File = File(filesDir, "meta_shop_pro_v8.json.tmp")

    private fun parseStateText(txt: String?): JSONObject? {
        if (txt.isNullOrBlank()) return null
        return try {
            val parsed = JSONObject(txt)
            val def = defaultState()
            val keys = def.keys()
            while (keys.hasNext()) {
                val k = keys.next()
                if (!parsed.has(k)) {
                    parsed.put(k, def.get(k))
                }
            }
            val selLang = normalizeSelectedLang(parsed.optString("selectedLang", "en"))
            parsed.put("selectedLang", selLang)
            parsed.put("multiLang", selLang != "en")
            parsed.put("browserType", normalizeBrowserType(parsed.optString("browserType", "mix")))
            parsed.put("devicePool", normalizeDevicePool(parsed.optString("devicePool", "mix")))
            parsed.put("webSenderEnabled", parsed.optBoolean("webSenderEnabled", true))
            if (!parsed.has("autoMailOnRegistered")) {
                parsed.put("autoMailOnRegistered", true)
            }
            if (!parsed.has("autoNameEnabled")) {
                parsed.put("autoNameEnabled", true)
            }
            parsed
        } catch (_: Exception) {
            null
        }
    }

    private fun loadState() {
        synchronized(stateLock) {
            val primary = try {
                if (stateFile().exists()) parseStateText(stateFile().readText(Charsets.UTF_8)) else null
            } catch (_: Exception) {
                null
            }
            if (primary != null) {
                primary.put("autoMailOnRegistered", true)
                if (!primary.has("autoNameEnabled")) primary.put("autoNameEnabled", true)
                state = primary
                proxySettings = ProxySettings.fromJson(primary.optJSONObject("proxy"))
                return
            }
            val backup = try {
                if (stateBakFile().exists()) parseStateText(stateBakFile().readText(Charsets.UTF_8)) else null
            } catch (_: Exception) {
                null
            }
            if (backup != null) {
                backup.put("autoMailOnRegistered", true)
                if (!backup.has("autoNameEnabled")) backup.put("autoNameEnabled", true)
                state = backup
                proxySettings = ProxySettings.fromJson(backup.optJSONObject("proxy"))
                return
            }
            state = defaultState().apply {
                put("autoMailOnRegistered", true)
                put("autoNameEnabled", true)
            }
            proxySettings = ProxySettings()
        }
    }

    private fun persistState() {
        try {
            val snapshot = state.toString()
            val tmp = stateTmpFile()
            tmp.writeText(snapshot, Charsets.UTF_8)
            val dst = stateFile()
            if (dst.exists()) {
                try {
                    dst.copyTo(stateBakFile(), overwrite = true)
                } catch (_: Exception) {
                }
            }
            if (!tmp.renameTo(dst)) {
                dst.writeText(snapshot, Charsets.UTF_8)
                try {
                    tmp.delete()
                } catch (_: Exception) {
                }
            }
        } catch (_: Exception) {
        }
    }

    private fun <T> withState(save: Boolean = true, block: (JSONObject) -> T): T {
        synchronized(stateLock) {
            val res = block(state)
            if (save) persistState()
            return res
        }
    }

    @SuppressLint("InvalidFragmentVersionForActivityResult")
    override fun onCreate(savedInstanceState: Bundle?) {
        super.onCreate(savedInstanceState)

        try {
            System.setProperty("jdk.http.auth.tunneling.disabledSchemes", "")
            System.setProperty("jdk.http.auth.proxying.disabledSchemes", "")
        } catch (_: Exception) {
        }

        installProxyAuthenticator()

        WindowCompat.setDecorFitsSystemWindows(window, false)
        WindowCompat.getInsetsController(window, window.decorView)?.apply {
            isAppearanceLightStatusBars = false
            isAppearanceLightNavigationBars = false
        }
        window.addFlags(WindowManager.LayoutParams.FLAG_KEEP_SCREEN_ON)

        multiProfileSupported = try {
            WebViewFeature.isFeatureSupported(WebViewFeature.MULTI_PROFILE)
        } catch (_: Exception) {
            false
        }

        fileChooserLauncher = registerForActivityResult(
            ActivityResultContracts.StartActivityForResult()
        ) { result ->
            val cb = filePathCallback ?: return@registerForActivityResult
            filePathCallback = null
            val uris = ArrayList<Uri>()
            val data = result.data
            if (result.resultCode == RESULT_OK && data != null) {
                val clip = data.clipData
                if (clip != null) {
                    for (i in 0 until clip.itemCount) {
                        clip.getItemAt(i)?.uri?.let { uris.add(it) }
                    }
                } else {
                    data.data?.let { uris.add(it) }
                }
            }
            cb.onReceiveValue(if (uris.isEmpty()) null else uris.toTypedArray())
        }

        val backCallback = object : OnBackPressedCallback(true) {
            override fun handleOnBackPressed() {
                if (LicenseGate.onBack(this@MainActivity)) return
                val curWv = activeWebView()
                if (curWv != null && curWv.canGoBack()) {
                    curWv.goBack()
                    return
                }
                isEnabled = false
                onBackPressedDispatcher.onBackPressed()
            }
        }
        onBackPressedDispatcher.addCallback(this, backCallback)

        loadState()
        detectRealChromeVersion()
        val initialFp0 = ensureInitialFp(0)
        val initialFp1 = ensureInitialFp(1)
        tabs[0].fp = initialFp0
        tabs[1].fp = initialFp1

        buildUi()
        LicenseGate.attach(this)

        applyFpToTab(0, initialFp0, updateEngineUa = true)
        applyFpToTab(1, initialFp1, updateEngineUa = true)
        setIgSessionCookies(0, initialFp0)
        setIgSessionCookies(1, initialFp1)

        val savedProxy = proxySettings
        if (savedProxy.enabled && savedProxy.isConfigured()) {
            applyProxySettings(savedProxy, notify = false, skipGeoSync = true) {
                loadStartPage(0)
                loadStartPage(1)
                syncGeoAndFpsInBackground(forceRefresh = true, reloadStartPages = true)
            }
        } else {
            loadStartPage(0)
            loadStartPage(1)
            syncGeoAndFpsInBackground(forceRefresh = true, reloadStartPages = true)
        }

        refresh.postDelayed(refreshLoop, 850L)
    }

    private fun installProxyAuthenticator() {
        try {
            Authenticator.setDefault(object : Authenticator() {
                override fun getPasswordAuthentication(): PasswordAuthentication? {
                    if (requestorType != RequestorType.PROXY) return null
                    val p = proxySettings
                    if (!p.enabled || !p.isConfigured() || p.username.isBlank()) return null
                    return PasswordAuthentication(p.username, p.password.toCharArray())
                }
            })
        } catch (_: Exception) {
        }
    }

    override fun onResume() {
        super.onResume()
        LicenseGate.onResume(this)
    }

    override fun onDestroy() {
        refresh.removeCallbacksAndMessages(null)
        main.removeCallbacksAndMessages(null)
        LicenseGate.detach()
        LocalProxyRelay.stop()
        filePathCallback?.onReceiveValue(null)
        filePathCallback = null
        for (i in tabs.indices) {
            destroyTabWebViewOnUi(i)
        }
        super.onDestroy()
    }

    private fun dp(v: Int): Int = (v * resources.displayMetrics.density + 0.5f).toInt()

    private fun boxDrawable(fillHex: String, strokeHex: String, radiusDp: Int = 8): GradientDrawable {
        return GradientDrawable().apply {
            setColor(Color.parseColor(fillHex))
            setStroke(dp(1), Color.parseColor(strokeHex))
            cornerRadius = dp(radiusDp).toFloat()
        }
    }

    private fun actionBtn(
        label: String,
        fillHex: String = "#151E2C",
        strokeHex: String = "#2A374C",
        textHex: String = "#F8FAFC",
        textSp: Float = 12f,
        bold: Boolean = false,
        heightDp: Int = 40,
        radiusDp: Int = 8,
        onClick: (View) -> Unit
    ): Button {
        return Button(this).apply {
            text = label
            textSize = textSp
            isAllCaps = false
            maxLines = 1
            ellipsize = TextUtils.TruncateAt.END
            setTypeface(if (bold) Typeface.DEFAULT_BOLD else Typeface.DEFAULT)
            setTextColor(Color.parseColor(textHex))
            background = boxDrawable(fillHex, strokeHex, radiusDp)
            setPadding(dp(10), 0, dp(10), 0)
            minimumHeight = dp(heightDp)
            minHeight = dp(heightDp)
            minWidth = dp(40)
            minimumWidth = dp(40)
            stateListAnimator = null
            setOnClickListener(onClick)
        }
    }

    private fun buildUi() {
        val root = LinearLayout(this).apply {
            orientation = LinearLayout.VERTICAL
            setBackgroundColor(Color.parseColor("#0B0F15"))
        }
        rootContainer = root

        ViewCompat.setOnApplyWindowInsetsListener(root) { v, insets ->
            val bars = insets.getInsets(
                WindowInsetsCompat.Type.systemBars()
                    or WindowInsetsCompat.Type.displayCutout()
                    or WindowInsetsCompat.Type.ime()
            )
            v.setPadding(bars.left, bars.top, bars.right, bars.bottom)
            insets
        }

        // 1. Header Bar: Logo + Instagram Pro + Proxy Set + Proxy ON/OFF
        val headerBar = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL
            gravity = Gravity.CENTER_VERTICAL
            setBackgroundColor(Color.parseColor("#0D121A"))
            setPadding(dp(10), dp(7), dp(10), dp(6))
        }

        val logoImg = ImageView(this).apply {
            setImageResource(R.drawable.ic_igpro_logo_1796907889518)
            scaleType = ImageView.ScaleType.CENTER_CROP
            contentDescription = getString(R.string.app_name)
            outlineProvider = object : ViewOutlineProvider() {
                override fun getOutline(view: View, outline: Outline) {
                    outline.setRoundRect(0, 0, view.width, view.height, dp(8).toFloat())
                }
            }
            clipToOutline = true
            layoutParams = LinearLayout.LayoutParams(dp(34), dp(34)).apply {
                marginEnd = dp(9)
            }
        }
        headerBar.addView(logoImg)

        val titleCol = LinearLayout(this).apply {
            orientation = LinearLayout.VERTICAL
            layoutParams = LinearLayout.LayoutParams(0, LinearLayout.LayoutParams.WRAP_CONTENT, 1f).apply {
                marginEnd = dp(6)
            }
        }
        titleCol.addView(TextView(this).apply {
            text = "Instagram Pro"
            textSize = 15.5f
            setTypeface(Typeface.DEFAULT_BOLD)
            setTextColor(Color.parseColor("#F8FAFC"))
            maxLines = 1
            ellipsize = TextUtils.TruncateAt.END
        })
        titleCol.addView(TextView(this).apply {
            text = if (multiProfileSupported) "2-Tab Isolated Browser" else "2-Tab Manual Browser"
            textSize = 10.5f
            setTextColor(Color.parseColor("#64748B"))
            maxLines = 1
            ellipsize = TextUtils.TruncateAt.END
        })
        headerBar.addView(titleCol)

        proxySetButton = actionBtn(
            label = "Proxy Set",
            fillHex = "#121B28",
            strokeHex = "#2A374C",
            textHex = "#E2E8F0",
            textSp = 12f,
            bold = true,
            heightDp = 38,
            radiusDp = 9
        ) { openProxySetDialog() }.apply {
            layoutParams = LinearLayout.LayoutParams(
                LinearLayout.LayoutParams.WRAP_CONTENT,
                dp(38)
            ).apply {
                marginEnd = dp(6)
            }
        }
        headerBar.addView(proxySetButton)

        proxyToggleButton = actionBtn(
            label = "Proxy: OFF",
            fillHex = "#1E293B",
            strokeHex = "#334155",
            textHex = "#CBD5E1",
            textSp = 12f,
            bold = true,
            heightDp = 38,
            radiusDp = 9
        ) { toggleProxyLiveAction() }.apply {
            layoutParams = LinearLayout.LayoutParams(
                LinearLayout.LayoutParams.WRAP_CONTENT,
                dp(38)
            )
        }
        headerBar.addView(proxyToggleButton)

        root.addView(
            headerBar,
            LinearLayout.LayoutParams(LinearLayout.LayoutParams.MATCH_PARENT, LinearLayout.LayoutParams.WRAP_CONTENT)
        )

        // 2. Live Proxy + FP + Mail Status Strip
        statusView = TextView(this).apply {
            text = "● Proxy OFF · Direct · Starting…"
            textSize = 11f
            setTextColor(Color.parseColor("#94A3B8"))
            setBackgroundColor(Color.parseColor("#111722"))
            setSingleLine(true)
            ellipsize = TextUtils.TruncateAt.END
            setPadding(dp(10), dp(4), dp(10), dp(4))
        }
        root.addView(
            statusView,
            LinearLayout.LayoutParams(LinearLayout.LayoutParams.MATCH_PARENT, LinearLayout.LayoutParams.WRAP_CONTENT)
        )

        // 3. 2-Tab Bar (Tab 1 & Tab 2)
        val tabBar = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL
            setBackgroundColor(Color.parseColor("#0D121A"))
            setPadding(dp(8), dp(5), dp(8), dp(5))
        }

        for (i in 0..1) {
            val card = LinearLayout(this).apply {
                orientation = LinearLayout.HORIZONTAL
                gravity = Gravity.CENTER_VERTICAL
                setPadding(dp(10), dp(6), dp(6), dp(6))
                background = boxDrawable("#121924", "#1F2937", 10)
                layoutParams = LinearLayout.LayoutParams(0, dp(46), 1f).apply {
                    if (i == 0) marginEnd = dp(6)
                }
                setOnClickListener { switchToTab(i) }
            }

            val textCol = LinearLayout(this).apply {
                orientation = LinearLayout.VERTICAL
                layoutParams = LinearLayout.LayoutParams(0, LinearLayout.LayoutParams.WRAP_CONTENT, 1f).apply {
                    marginEnd = dp(4)
                }
            }
            val titleTv = TextView(this).apply {
                text = "Tab ${i + 1}"
                textSize = 11.5f
                setTypeface(Typeface.DEFAULT_BOLD)
                setTextColor(Color.parseColor("#94A3B8"))
                maxLines = 1
            }
            val domainTv = TextView(this).apply {
                text = "New Tab"
                textSize = 11f
                setTextColor(Color.parseColor("#64748B"))
                setSingleLine(true)
                ellipsize = TextUtils.TruncateAt.END
            }
            textCol.addView(titleTv)
            textCol.addView(domainTv)
            card.addView(textCol)

            val tabReload = TextView(this).apply {
                text = "↻"
                textSize = 14f
                gravity = Gravity.CENTER
                contentDescription = "Reload Tab ${i + 1}"
                setTextColor(Color.parseColor("#94A3B8"))
                background = boxDrawable("#182232", "#263349", 7)
                layoutParams = LinearLayout.LayoutParams(dp(32), dp(32))
                setOnClickListener {
                    if (activeTabIndex != i) switchToTab(i)
                    reloadTab(i)
                }
            }
            card.addView(tabReload)

            tabCardLayouts[i] = card
            tabTitleViews[i] = titleTv
            tabDomainViews[i] = domainTv
            tabReloadViews[i] = tabReload
            tabBar.addView(card)
        }
        root.addView(
            tabBar,
            LinearLayout.LayoutParams(LinearLayout.LayoutParams.MATCH_PARENT, LinearLayout.LayoutParams.WRAP_CONTENT)
        )

        // 4. Address & Action Toolbar (Back, Fwd, URL Input, Go, Reload, Data)
        val navBar = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL
            gravity = Gravity.CENTER_VERTICAL
            setBackgroundColor(Color.parseColor("#0D121A"))
            setPadding(dp(8), dp(3), dp(8), dp(6))
        }

        backNavButton = actionBtn("◀", "#141C28", "#273346", "#E2E8F0", 13f, false, 40, 8) {
            val wv = activeWebView()
            if (wv != null && wv.canGoBack()) {
                wv.goBack()
            } else {
                loadStartPage(activeTabIndex)
            }
        }.apply {
            contentDescription = "Back"
            setPadding(0, 0, 0, 0)
            layoutParams = LinearLayout.LayoutParams(dp(38), dp(40)).apply { marginEnd = dp(5) }
        }
        navBar.addView(backNavButton)

        fwdNavButton = actionBtn("▶", "#141C28", "#273346", "#E2E8F0", 13f, false, 40, 8) {
            val wv = activeWebView()
            if (wv != null && wv.canGoForward()) wv.goForward()
        }.apply {
            contentDescription = "Forward"
            setPadding(0, 0, 0, 0)
            layoutParams = LinearLayout.LayoutParams(dp(38), dp(40)).apply { marginEnd = dp(5) }
        }
        navBar.addView(fwdNavButton)

        urlInput = EditText(this).apply {
            hint = "Enter URL or..."
            textSize = 13f
            setTextColor(Color.parseColor("#F8FAFC"))
            setHintTextColor(Color.parseColor("#64748B"))
            background = boxDrawable("#121924", "#273346", 9)
            setPadding(dp(10), 0, dp(10), 0)
            setSingleLine(true)
            ellipsize = TextUtils.TruncateAt.END
            imeOptions = EditorInfo.IME_ACTION_GO
            inputType = InputType.TYPE_CLASS_TEXT or InputType.TYPE_TEXT_VARIATION_URI
            layoutParams = LinearLayout.LayoutParams(0, dp(40), 1f).apply { marginEnd = dp(5) }
            setOnEditorActionListener { _, actionId, _ ->
                if (actionId == EditorInfo.IME_ACTION_GO || actionId == EditorInfo.IME_ACTION_DONE) {
                    navigateFromUrlBar()
                    true
                } else {
                    false
                }
            }
        }
        navBar.addView(urlInput)

        goButton = actionBtn("Go", "#22C55E", "#4ADE80", "#052E16", 13f, true, 40, 9) {
            navigateFromUrlBar()
        }.apply {
            setPadding(dp(12), 0, dp(12), 0)
            layoutParams = LinearLayout.LayoutParams(LinearLayout.LayoutParams.WRAP_CONTENT, dp(40)).apply {
                marginEnd = dp(5)
            }
        }
        navBar.addView(goButton)

        reloadNavButton = actionBtn("↻", "#141C28", "#273346", "#E2E8F0", 15f, true, 40, 8) {
            reloadTab(activeTabIndex)
        }.apply {
            contentDescription = "Reload"
            setPadding(0, 0, 0, 0)
            layoutParams = LinearLayout.LayoutParams(dp(38), dp(40)).apply { marginEnd = dp(5) }
        }
        navBar.addView(reloadNavButton)

        dataButton = actionBtn("Data", "#2C1217", "#7F1D1D", "#FCA5A5", 12.5f, true, 40, 9) {
            openDataModal()
        }.apply {
            setPadding(dp(10), 0, dp(10), 0)
            layoutParams = LinearLayout.LayoutParams(LinearLayout.LayoutParams.WRAP_CONTENT, dp(40))
        }
        navBar.addView(dataButton)

        root.addView(
            navBar,
            LinearLayout.LayoutParams(LinearLayout.LayoutParams.MATCH_PARENT, LinearLayout.LayoutParams.WRAP_CONTENT)
        )

        progressBar = ProgressBar(this, null, android.R.attr.progressBarStyleHorizontal).apply {
            max = 100
            progress = 0
            visibility = View.GONE
            progressDrawable?.setTint(Color.parseColor("#22C55E"))
        }
        root.addView(
            progressBar,
            LinearLayout.LayoutParams(LinearLayout.LayoutParams.MATCH_PARENT, dp(3))
        )

        // 5. 2-Tab Isolated WebView Container
        webViewContainer = FrameLayout(this).apply {
            setBackgroundColor(Color.parseColor("#0B0F15"))
            layoutParams = LinearLayout.LayoutParams(LinearLayout.LayoutParams.MATCH_PARENT, 0, 1f)
        }
        for (i in 0..1) {
            val wv = createFreshWebViewInstance(i)
            tabs[i].webView = wv
            tabs[i].alive = true
            setupWebView(i, wv)
            wv.visibility = if (i == activeTabIndex) View.VISIBLE else View.GONE
            webViewContainer.addView(
                wv,
                FrameLayout.LayoutParams(FrameLayout.LayoutParams.MATCH_PARENT, FrameLayout.LayoutParams.MATCH_PARENT)
            )
        }
        root.addView(webViewContainer)

        // 6. Compact Bottom Tool Bar (Auto Mail, Auto Name, Sheet, Copy Cookie, Downloads)
        val bottomBar = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL
            gravity = Gravity.CENTER_VERTICAL
            setBackgroundColor(Color.parseColor("#0D121A"))
            setPadding(dp(6), dp(6), dp(6), dp(6))
        }

        fun fitBottomBtn(btn: Button) {
            btn.setSingleLine(true)
            btn.setPadding(dp(4), 0, dp(4), 0)
            TextViewCompat.setAutoSizeTextTypeUniformWithConfiguration(
                btn,
                8,
                11,
                1,
                TypedValue.COMPLEX_UNIT_SP
            )
        }

        autoMailButton = actionBtn("Auto Mail: ON", "#065F46", "#10B981", "#ECFDF5", 10.5f, true, 38, 8) {
            toggleAutoMailAction()
        }.apply {
            fitBottomBtn(this)
            layoutParams = LinearLayout.LayoutParams(0, dp(38), 1.05f).apply { marginEnd = dp(4) }
        }
        bottomBar.addView(autoMailButton)

        autoNameButton = actionBtn("Auto Name: ON", "#065F46", "#10B981", "#ECFDF5", 10.5f, true, 38, 8) {
            toggleAutoNameAction()
        }.apply {
            fitBottomBtn(this)
            layoutParams = LinearLayout.LayoutParams(0, dp(38), 1.05f).apply { marginEnd = dp(4) }
        }
        bottomBar.addView(autoNameButton)

        sheetButton = actionBtn("Sheet (0)", "#172554", "#3B82F6", "#EFF6FF", 10.5f, true, 38, 8) {
            openSheetAndToolsModal()
        }.apply {
            fitBottomBtn(this)
            layoutParams = LinearLayout.LayoutParams(0, dp(38), 0.85f).apply { marginEnd = dp(4) }
        }
        bottomBar.addView(sheetButton)

        copyCookieButton = actionBtn("Copy Cookie", "#1E3A5F", "#38BDF8", "#F0F9FF", 10.5f, true, 38, 8) {
            copyCookieAction()
        }.apply {
            fitBottomBtn(this)
            layoutParams = LinearLayout.LayoutParams(0, dp(38), 0.95f).apply { marginEnd = dp(4) }
        }
        bottomBar.addView(copyCookieButton)

        dlButton = actionBtn("⬇ 0", "#151E2C", "#2A374C", "#CBD5E1", 10.5f, false, 38, 8) {
            openDownloads()
        }.apply {
            setPadding(dp(7), 0, dp(7), 0)
            layoutParams = LinearLayout.LayoutParams(LinearLayout.LayoutParams.WRAP_CONTENT, dp(38))
        }
        bottomBar.addView(dlButton)

        root.addView(
            bottomBar,
            LinearLayout.LayoutParams(LinearLayout.LayoutParams.MATCH_PARENT, LinearLayout.LayoutParams.WRAP_CONTENT)
        )

        setContentView(root)
        ViewCompat.requestApplyInsets(root)
        updateTabCardsUi()
        updateProxyButtonsUi()
        updateBottomButtonsUi()
    }

    private fun updateProxyButtonsUi() {
        if (!::proxyToggleButton.isInitialized) return
        val p = proxySettings
        val active = p.enabled && p.isConfigured()
        proxyToggleButton.text = if (active) "Proxy: ON" else "Proxy: OFF"
        proxyToggleButton.setTextColor(Color.parseColor(if (active) "#052E16" else "#CBD5E1"))
        proxyToggleButton.background = boxDrawable(
            if (active) "#22C55E" else "#1E293B",
            if (active) "#4ADE80" else "#334155",
            9
        )
        proxySetButton.text = if (p.isConfigured()) "Proxy Set" else "Proxy Set"
        proxySetButton.background = boxDrawable(
            if (p.isConfigured()) "#162436" else "#121B28",
            if (p.isConfigured()) "#38BDF8" else "#2A374C",
            9
        )
    }

    private fun updateTabCardsUi() {
        for (i in 0..1) {
            val isActive = i == activeTabIndex
            val card = tabCardLayouts[i] ?: continue
            val titleTv = tabTitleViews[i] ?: continue
            val domainTv = tabDomainViews[i] ?: continue
            card.background = boxDrawable(
                if (isActive) "#0B1E14" else "#121924",
                if (isActive) "#22C55E" else "#1F2937",
                10
            )
            titleTv.setTextColor(Color.parseColor(if (isActive) "#4ADE80" else "#94A3B8"))
            val domainLabel = if (tabs[i].isStartPage) "New Tab" else BrowserHelpers.shortDomain(tabs[i].currentUrl)
            domainTv.text = domainLabel
            domainTv.setTextColor(Color.parseColor(if (isActive) "#F8FAFC" else "#64748B"))
        }
    }

    private fun updateBottomButtonsUi() {
        val (autoMailOn, autoNameOn, sheetCount) = withState(save = false) {
            Triple(
                it.optBoolean("autoMailOnRegistered", true),
                it.optBoolean("autoNameEnabled", true),
                it.optJSONArray("sheetLines")?.length() ?: 0
            )
        }
        if (::autoMailButton.isInitialized) {
            autoMailButton.text = if (autoMailOn) "Auto Mail: ON" else "Auto Mail: OFF"
            autoMailButton.background = boxDrawable(
                if (autoMailOn) "#065F46" else "#1E293B",
                if (autoMailOn) "#10B981" else "#334155",
                8
            )
            autoMailButton.setTextColor(Color.parseColor(if (autoMailOn) "#ECFDF5" else "#94A3B8"))
        }
        if (::autoNameButton.isInitialized) {
            autoNameButton.text = if (autoNameOn) "Auto Name: ON" else "Auto Name: OFF"
            autoNameButton.background = boxDrawable(
                if (autoNameOn) "#065F46" else "#1E293B",
                if (autoNameOn) "#10B981" else "#334155",
                8
            )
            autoNameButton.setTextColor(Color.parseColor(if (autoNameOn) "#ECFDF5" else "#94A3B8"))
        }
        if (::sheetButton.isInitialized) {
            sheetButton.text = "Sheet ($sheetCount)"
        }
    }

    private fun switchToTab(targetIndex: Int) {
        val idx = targetIndex.coerceIn(0, 1)
        if (idx == activeTabIndex) {
            updateTabCardsUi()
            return
        }
        activeTabIndex = idx
        for (i in 0..1) {
            tabs[i].webView?.visibility = if (i == idx) View.VISIBLE else View.GONE
        }
        val tab = tabs[idx]
        if (::urlInput.isInitialized) {
            urlInput.clearFocus()
            urlInput.setText(if (tab.isStartPage) "" else tab.currentUrl)
        }
        if (::progressBar.isInitialized) {
            progressBar.visibility = View.GONE
        }
        updateTabCardsUi()
        refreshUi()
    }

    private fun reloadTab(tabIndex: Int) {
        val tab = tabs[tabIndex]
        val wv = tab.webView ?: return
        if (tab.isStartPage || tab.currentUrl.isBlank()) {
            loadStartPage(tabIndex)
        } else {
            wv.reload()
        }
    }

    private fun navigateFromUrlBar() {
        val raw = urlInput.text?.toString().orEmpty()
        urlInput.clearFocus()
        hideKeyboard()
        val normalized = BrowserHelpers.normalizeUserUrl(raw)
        if (normalized == null) {
            loadStartPage(activeTabIndex)
            return
        }
        val tab = tabs[activeTabIndex]
        if (BrowserHelpers.isFbHostUrl(normalized)) {
            tab.allowManualFacebookUntil = System.currentTimeMillis() + 300_000L
        } else {
            tab.allowManualFacebookUntil = 0L
            tab.lastNonFbUrl = normalized
        }
        loadUrlInTab(activeTabIndex, normalized)
    }

    private fun hideKeyboard() {
        try {
            val imm = getSystemService(Context.INPUT_METHOD_SERVICE) as? InputMethodManager
            imm?.hideSoftInputFromWindow(urlInput.windowToken, 0)
        } catch (_: Exception) {
        }
    }

    private fun loadStartPage(tabIndex: Int) {
        val tab = tabs[tabIndex]
        val wv = tab.webView ?: return
        tab.isStartPage = true
        tab.currentUrl = ""
        tab.lastNonFbUrl = ""
        tab.allowManualFacebookUntil = 0L
        val fpBadge = formatFpBadgeShort(tab.fp)
        val html = BrowserHelpers.startPageHtml(proxySettings, tabIndex + 1, fpBadge)
        wv.loadDataWithBaseURL(BrowserHelpers.START_PAGE_BASE_URL, html, "text/html", "UTF-8", null)
        if (tabIndex == activeTabIndex && ::urlInput.isInitialized && !urlInput.hasFocus()) {
            urlInput.setText("")
        }
        updateTabCardsUi()
    }

    private fun loadUrlInTab(tabIndex: Int, url: String) {
        val tab = tabs[tabIndex]
        val wv = tab.webView ?: return
        tab.isStartPage = false
        tab.currentUrl = url
        if (!BrowserHelpers.isFbHostUrl(url)) {
            tab.lastNonFbUrl = url
        }
        val fp = tab.fp ?: ensureInitialFp(tabIndex)
        setIgSessionCookies(tabIndex, fp)
        wv.loadUrl(url, acceptLangHeaders(fp))
        if (tabIndex == activeTabIndex && ::urlInput.isInitialized && !urlInput.hasFocus()) {
            urlInput.setText(url)
        }
        updateTabCardsUi()
    }

    private fun createFreshWebViewInstance(tabIndex: Int): WebView {
        val wv = WebView(this).apply {
            layoutParams = FrameLayout.LayoutParams(
                FrameLayout.LayoutParams.MATCH_PARENT,
                FrameLayout.LayoutParams.MATCH_PARENT
            )
            isFocusable = true
            isFocusableInTouchMode = true
            setBackgroundColor(Color.parseColor("#0B0F15"))
        }
        if (multiProfileSupported) {
            try {
                WebViewCompat.setProfile(wv, profileNameForTab(tabIndex))
            } catch (_: Exception) {
            }
        }
        return wv
    }

    @SuppressLint("RestrictedApi")
    private fun disableRequestedWithHeader(settings: WebSettings) {
        try {
            if (WebViewFeature.isFeatureSupported(WebViewFeature.REQUESTED_WITH_HEADER_ALLOW_LIST)) {
                WebSettingsCompat.setRequestedWithHeaderOriginAllowList(settings, emptySet())
            }
        } catch (_: Exception) {
        }
    }

    @SuppressLint("SetJavaScriptEnabled")
    private fun setupWebView(tabIndex: Int, wv: WebView) {
        wv.settings.apply {
            javaScriptEnabled = true
            domStorageEnabled = true
            databaseEnabled = true
            setSupportZoom(true)
            builtInZoomControls = true
            displayZoomControls = false
            useWideViewPort = true
            loadWithOverviewMode = true
            setSupportMultipleWindows(true)
            javaScriptCanOpenWindowsAutomatically = true
            mediaPlaybackRequiresUserGesture = false
            setGeolocationEnabled(false)
            textZoom = 100
            mixedContentMode = WebSettings.MIXED_CONTENT_ALWAYS_ALLOW
            cacheMode = WebSettings.LOAD_DEFAULT
            allowFileAccess = true
            allowContentAccess = true
            @Suppress("DEPRECATION")
            saveFormData = false

            disableRequestedWithHeader(this)
        }

        wv.setLayerType(View.LAYER_TYPE_HARDWARE, null)
        wv.addJavascriptInterface(Bridge(tabIndex), "MSPBridge")

        try {
            if (WebViewFeature.isFeatureSupported(WebViewFeature.DOCUMENT_START_SCRIPT)) {
                val fpInject = assetSrc("ext/fp_inject.js")
                if (fpInject.isNotEmpty()) {
                    WebViewCompat.addDocumentStartJavaScript(wv, fpInject, setOf("*"))
                }
            }
        } catch (_: Exception) {
        }

        getCookieManagerForTab(tabIndex).apply {
            setAcceptCookie(true)
            try {
                setAcceptThirdPartyCookies(wv, true)
            } catch (_: Exception) {
            }
        }

        wv.webViewClient = object : WebViewClient() {
            override fun shouldOverrideUrlLoading(view: WebView, request: WebResourceRequest): Boolean {
                val targetUrl = request.url.toString()
                val scheme = request.url.scheme?.lowercase(Locale.ROOT) ?: return false
                val allowed = setOf("http", "https", "about", "data", "blob", "javascript", "file")
                if (scheme !in allowed) return true
                if (shouldBlockAutoFacebookRedirect(tabIndex, targetUrl)) {
                    redirectBlockedFacebookToAccountsCenter(tabIndex, view)
                    return true
                }
                return false
            }

            override fun onReceivedHttpAuthRequest(
                view: WebView,
                handler: HttpAuthHandler,
                host: String,
                realm: String
            ) {
                val p = proxySettings
                if (p.enabled && p.isConfigured() && p.username.isNotBlank() && host.equals(p.host.trim(), ignoreCase = true)) {
                    val tab = tabs[tabIndex]
                    val now = System.currentTimeMillis()
                    if (tab.lastAuthHost != host || now - tab.lastAuthAt > 10000L) {
                        tab.authRetryCount = 0
                        tab.lastAuthHost = host
                    }
                    tab.lastAuthAt = now
                    if (tab.authRetryCount < 3) {
                        tab.authRetryCount++
                        handler.proceed(p.username, p.password)
                        return
                    }
                }
                super.onReceivedHttpAuthRequest(view, handler, host, realm)
            }

            override fun onPageStarted(view: WebView, url: String?, favicon: Bitmap?) {
                val isStart = url.isNullOrBlank() || url == "about:blank" || url.startsWith(BrowserHelpers.START_PAGE_BASE_URL)
                val tab = tabs[tabIndex]
                if (!isStart && !url.isNullOrBlank()) {
                    if (shouldBlockAutoFacebookRedirect(tabIndex, url)) {
                        redirectBlockedFacebookToAccountsCenter(tabIndex, view)
                        return
                    }
                    if (!BrowserHelpers.isFbHostUrl(url)) {
                        tab.lastNonFbUrl = url
                    }
                }
                tab.isStartPage = isStart
                if (!isStart && url != null) {
                    tab.currentUrl = url
                } else if (isStart) {
                    tab.currentUrl = ""
                }
                if (tabIndex == activeTabIndex) {
                    if (::progressBar.isInitialized) {
                        progressBar.visibility = if (isStart) View.GONE else View.VISIBLE
                        progressBar.progress = 8
                    }
                    if (::urlInput.isInitialized && !urlInput.hasFocus()) {
                        urlInput.setText(if (isStart) "" else tab.currentUrl)
                    }
                }
                updateTabCardsUi()
                if (isIgHost(url)) {
                    injectEarly(tabIndex, url)
                }
            }

            override fun onPageCommitVisible(view: WebView, url: String?) {
                super.onPageCommitVisible(view, url)
                if (isIgHost(url)) {
                    injectEarly(tabIndex, url)
                }
            }

            override fun onPageFinished(view: WebView, url: String?) {
                if (tabIndex == activeTabIndex && ::progressBar.isInitialized) {
                    progressBar.visibility = View.GONE
                }
                try {
                    getCookieManagerForTab(tabIndex).flush()
                } catch (_: Exception) {
                }
                val targetUrl = url ?: view.url
                val isStart = targetUrl.isNullOrBlank() || targetUrl == "about:blank" || targetUrl.startsWith(BrowserHelpers.START_PAGE_BASE_URL)
                tabs[tabIndex].isStartPage = isStart
                if (!isStart && !targetUrl.isNullOrBlank()) {
                    tabs[tabIndex].currentUrl = targetUrl
                }
                if (tabIndex == activeTabIndex && ::urlInput.isInitialized && !urlInput.hasFocus()) {
                    urlInput.setText(if (isStart) "" else tabs[tabIndex].currentUrl)
                }
                updateTabCardsUi()
                if (isIgHost(targetUrl)) {
                    injectEarly(tabIndex, targetUrl)
                    injectIdle(tabIndex)
                }
            }
        }

        wv.webChromeClient = object : WebChromeClient() {
            override fun onProgressChanged(view: WebView, newProgress: Int) {
                if (tabIndex == activeTabIndex && ::progressBar.isInitialized) {
                    progressBar.progress = newProgress
                    val show = newProgress in 1..99 && !tabs[tabIndex].isStartPage
                    progressBar.visibility = if (show) View.VISIBLE else View.GONE
                }
                if (isIgHost(view.url)) {
                    if (newProgress in 10 until 100) {
                        injectEarly(tabIndex, view.url)
                    }
                    if (newProgress >= 100) {
                        injectIdle(tabIndex)
                    }
                }
            }

            override fun onCreateWindow(
                view: WebView,
                isDialog: Boolean,
                isUserGesture: Boolean,
                resultMsg: Message?
            ): Boolean {
                val hit = view.hitTestResult
                val hitUrl = hit.extra
                val fp = tabs[tabIndex].fp ?: withState(save = false) { it.optJSONObject("deviceProfile") }
                val langHeaders = acceptLangHeaders(fp)
                if (!hitUrl.isNullOrBlank() && (hitUrl.startsWith("http://") || hitUrl.startsWith("https://"))) {
                    if (shouldBlockAutoFacebookRedirect(tabIndex, hitUrl)) {
                        redirectBlockedFacebookToAccountsCenter(tabIndex, view)
                    } else {
                        view.loadUrl(hitUrl, langHeaders)
                    }
                    return false
                }
                val transport = resultMsg?.obj as? WebView.WebViewTransport ?: return false
                val popupBridge = WebView(this@MainActivity).apply {
                    settings.javaScriptEnabled = true
                    settings.userAgentString = view.settings.userAgentString
                    disableRequestedWithHeader(settings)
                    webViewClient = object : WebViewClient() {
                        override fun shouldOverrideUrlLoading(popup: WebView, request: WebResourceRequest): Boolean {
                            val target = request.url.toString()
                            val sch = request.url.scheme?.lowercase(Locale.ROOT)
                            if (sch == "http" || sch == "https") {
                                if (shouldBlockAutoFacebookRedirect(tabIndex, target)) {
                                    redirectBlockedFacebookToAccountsCenter(tabIndex, view)
                                } else {
                                    view.loadUrl(target, langHeaders)
                                }
                            }
                            popup.destroy()
                            return true
                        }

                        override fun onPageStarted(popup: WebView, url: String?, favicon: Bitmap?) {
                            if (!url.isNullOrBlank() && (url.startsWith("http://") || url.startsWith("https://"))) {
                                popup.stopLoading()
                                if (shouldBlockAutoFacebookRedirect(tabIndex, url)) {
                                    redirectBlockedFacebookToAccountsCenter(tabIndex, view)
                                } else {
                                    view.loadUrl(url, langHeaders)
                                }
                                popup.destroy()
                            }
                        }
                    }
                }
                main.postDelayed({
                    try {
                        popupBridge.destroy()
                    } catch (_: Exception) {
                    }
                }, 10000L)
                transport.webView = popupBridge
                resultMsg.sendToTarget()
                return true
            }

            override fun onShowFileChooser(
                wvChooser: WebView,
                fc: ValueCallback<Array<Uri>>,
                params: FileChooserParams
            ): Boolean {
                filePathCallback?.onReceiveValue(null)
                filePathCallback = fc
                return try {
                    val intent = Intent(Intent.ACTION_OPEN_DOCUMENT).apply {
                        addCategory(Intent.CATEGORY_OPENABLE)
                        type = "image/*"
                        putExtra(Intent.EXTRA_ALLOW_MULTIPLE, true)
                    }
                    val chooser = Intent.createChooser(intent, "Choose image")
                    fileChooserLauncher.launch(chooser)
                    true
                } catch (_: Exception) {
                    filePathCallback?.onReceiveValue(null)
                    filePathCallback = null
                    toast("Could not open file picker")
                    false
                }
            }
        }

        wv.setDownloadListener { url, _, contentDisposition, mimeType, _ ->
            handleDownload(tabIndex, url, mimeType ?: "application/octet-stream", contentDisposition ?: "")
        }
    }

    private fun openProxySetDialog() {
        BrowserHelpers.showProxySetDialog(
            ctx = this,
            current = proxySettings,
            onSave = { next ->
                applyProxySettings(next, notify = true)
            },
            onClear = {
                applyProxySettings(ProxySettings(enabled = false), notify = true)
            }
        )
    }

    private fun toggleProxyLiveAction() {
        val cur = proxySettings
        if (!cur.enabled && !cur.isConfigured()) {
            toast("Set proxy host & port first")
            openProxySetDialog()
            return
        }
        val next = cur.copy(enabled = !cur.enabled)
        applyProxySettings(next, notify = true)
    }

    private fun applyProxySettings(
        next: ProxySettings,
        notify: Boolean = true,
        skipGeoSync: Boolean = false,
        onApplied: (() -> Unit)? = null
    ) {
        proxySettings = next
        withState(save = true) { st ->
            st.put("proxy", next.toJson())
        }
        for (t in tabs) {
            t.authRetryCount = 0
        }
        updateProxyButtonsUi()
        refreshUi()

        val doneCallback = Runnable {
            if (!isFinishing && !isDestroyed) {
                updateProxyButtonsUi()
                refreshUi()
                if (notify) {
                    val msg = if (next.enabled && next.isConfigured()) {
                        "Proxy ON (${next.shortLabel()}) · No Reload"
                    } else {
                        "Proxy OFF (Direct) · No Reload"
                    }
                    toast(msg)
                }
                if (!skipGeoSync) {
                    syncGeoAndFpsInBackground(
                        forceRefresh = true,
                        reloadStartPages = true,
                        notifyProxyResult = notify && next.enabled && next.isConfigured()
                    )
                }
                onApplied?.invoke()
            }
        }

        try {
            if (WebViewFeature.isFeatureSupported(WebViewFeature.PROXY_OVERRIDE)) {
                val pc = ProxyController.getInstance()
                if (next.enabled && next.isConfigured()) {
                    val localPort = LocalProxyRelay.ensureRunning(next)
                    val cfg = ProxyConfig.Builder()
                        .addProxyRule("http://127.0.0.1:$localPort")
                        .build()
                    pc.setProxyOverride(cfg, proxyExecutor, doneCallback)
                    return
                } else {
                    pc.clearProxyOverride(proxyExecutor) {
                        LocalProxyRelay.stop()
                        doneCallback.run()
                    }
                    return
                }
            } else if (notify && next.enabled) {
                toast("Device WebView does not support Proxy Override")
            }
        } catch (e: Exception) {
            if (notify) toast("Proxy error: ${e.message ?: "failed"}")
        }
        doneCallback.run()
    }

    private fun syncGeoAndFpsInBackground(
        forceRefresh: Boolean,
        reloadStartPages: Boolean,
        notifyProxyResult: Boolean = false
    ) {
        Thread {
            val prevLiveCc = lastLiveGeoCc
            val geo = fetchLiveIpGeo(forceRefresh = forceRefresh)
            val proxyActive = proxySettings.enabled && proxySettings.isConfigured()
            main.post {
                if (isFinishing || isDestroyed) return@post
                for (i in 0..1) {
                    val tab = tabs[i]
                    val cur = tab.fp ?: ensureInitialFp(i)
                    val updated = if (geo != null) {
                        applyIpGeoToProfile(cur, geo, prevLiveCc) ?: cur
                    } else if (proxyActive) {
                        JSONObject(cur.toString()).apply { remove("ip") }
                    } else {
                        cur
                    }
                    tab.fp = updated
                    tab.pendingFp = updated
                    if (i == activeTabIndex) {
                        withState(save = true) { st -> st.put("deviceProfile", updated) }
                    }
                    applyFpToTab(i, updated, updateEngineUa = false)
                    setIgSessionCookies(i, updated)
                    if (reloadStartPages && tab.isStartPage) {
                        loadStartPage(i)
                    }
                }
                if (notifyProxyResult && proxyActive) {
                    val liveIp = geo?.optString("ip", "").orEmpty()
                    val liveCc = geo?.optString("countryCode", "").orEmpty()
                    if (liveIp.isNotBlank()) {
                        withState(save = true) { st ->
                            st.put("statusMsg", "Proxy Live: $liveIp ($liveCc)")
                        }
                        toast("✅ Proxy Live · $liveIp ($liveCc)")
                    } else {
                        val relayErr = LocalProxyRelay.lastError
                        val errHint = if (relayErr.contains("auth", true)) {
                            "Proxy Auth Failed (check user/pass)"
                        } else {
                            "Proxy Check Failed (check host/port/type)"
                        }
                        withState(save = true) { st -> st.put("statusMsg", errHint) }
                        toast("⚠️ $errHint")
                    }
                }
                refreshUi()
            }
        }.start()
    }

    private fun openDataModal() {
        BrowserHelpers.showDataModal(
            ctx = this,
            onClearTab1 = { clearTabAndRotate(0) },
            onClearTab2 = { clearTabAndRotate(1) },
            onClearAllAndRotate = { clearAllTabsAndRotate() }
        )
    }

    private fun clearTabAndRotate(tabIndex: Int) {
        toast("Clearing Tab ${tabIndex + 1} data & rotating FP…")
        rotateAndReloadTab(tabIndex, navigate = false, openStartPage = true)
    }

    private fun clearAllTabsAndRotate() {
        toast("Clearing ALL tabs & rotating FP…")
        rotateAndReloadTab(0, navigate = false, openStartPage = true)
        rotateAndReloadTab(1, navigate = false, openStartPage = true)
    }

    private fun openSheetAndToolsModal() {
        val snap = withState(save = false) { st ->
            val arrStr = st.optJSONArray("sheetLines")?.toString() ?: "[]"
            SheetModalSnap(
                rows = JSONArray(arrStr),
                desktopMode = st.optBoolean("desktopMode", false),
                devicePool = normalizeDevicePool(st.optString("devicePool", "mix")),
                browserType = normalizeBrowserType(st.optString("browserType", "mix")),
                selectedLang = normalizeSelectedLang(st.optString("selectedLang", "en")),
                autoMailOnRegistered = st.optBoolean("autoMailOnRegistered", true),
                autoNameEnabled = st.optBoolean("autoNameEnabled", true)
            )
        }
        BrowserHelpers.showSheetAndToolsDialog(
            ctx = this,
            activeTabNum = activeTabIndex + 1,
            sheetRows = snap.rows,
            desktopMode = snap.desktopMode,
            devicePool = snap.devicePool,
            browserType = snap.browserType,
            selectedLang = snap.selectedLang,
            autoMailOnRegistered = snap.autoMailOnRegistered,
            autoNameEnabled = snap.autoNameEnabled,
            fpBadge = formatFpBadgeShort(activeTab().fp),
            onToggleDesktop = { toggleDesktopModeAction() },
            onTogglePool = { toggleDevicePoolAction() },
            onToggleBrowser = { toggleBrowserTypeAction() },
            onSelectLanguage = { openLanguagePickerAction() },
            onToggleAutoMail = { toggleAutoMailAction() },
            onToggleAutoName = { toggleAutoNameAction() },
            onLoginByCookie = { openCookieLoginDialog() },
            onLoginRowCookie = { ck -> loginWithCookieAction(activeTabIndex, ck) },
            onRotateActiveFp = {
                toast("Rotating Tab ${activeTabIndex + 1} FP…")
                rotateAndReloadTab(activeTabIndex, navigate = false, openStartPage = activeTab().isStartPage)
            },
            onCopySingleCookie = { ck ->
                if (ck.isBlank()) {
                    toast("No cookie saved in this row")
                } else {
                    copyTextToClipboard("Instagram Cookie", ck, "Cookie copied!")
                }
            },
            onCopyTsv = {
                val tsv = buildSheetTsv(snap.rows)
                if (tsv.isBlank()) {
                    toast("Sheet is empty")
                } else {
                    copyTextToClipboard("Instagram Pro Sheet", tsv, "Sheet copied (TSV)!")
                }
            },
            onExportXlsx = {
                if (snap.rows.length() == 0) {
                    toast("No saved accounts to export")
                } else {
                    exportSheetXlsx(snap.rows)
                }
            },
            onDeleteRow = { rowIdx ->
                withState(save = true) { st ->
                    val arr = st.optJSONArray("sheetLines") ?: JSONArray()
                    val rebuilt = JSONArray()
                    for (i in 0 until arr.length()) {
                        if (i != rowIdx) rebuilt.put(arr.get(i))
                    }
                    st.put("sheetLines", rebuilt)
                }
                updateBottomButtonsUi()
                toast("Row removed")
            },
            onClearSheet = {
                withState(save = true) { st ->
                    st.put("sheetLines", JSONArray())
                    st.put("completedCount", 0)
                    st.put("completedDsUserIds", JSONArray())
                    st.put("cookieLoginDsUid", "")
                    st.put("statusMsg", "Sheet cleared")
                }
                updateBottomButtonsUi()
                refreshUi()
                toast("Sheet cleared")
            }
        )
    }

    private data class SheetModalSnap(
        val rows: JSONArray,
        val desktopMode: Boolean,
        val devicePool: String,
        val browserType: String,
        val selectedLang: String,
        val autoMailOnRegistered: Boolean,
        val autoNameEnabled: Boolean
    )

    private fun buildSheetTsv(rows: JSONArray): String {
        val sb = StringBuilder()
        for (i in 0 until rows.length()) {
            val r = rows.optJSONObject(i) ?: continue
            val idCol = r.optString("user").ifBlank { r.optString("number") }
            if (sb.isNotEmpty()) sb.append('\n')
            sb.append(idCol).append('\t')
                .append(r.optString("email")).append('\t')
                .append(r.optString("pass")).append('\t')
                .append(r.optString("cookie"))
        }
        return sb.toString()
    }

    private fun exportSheetXlsx(rows: JSONArray) {
        Thread {
            try {
                val bytes = BrowserHelpers.buildXlsxBytes(rows)
                val stamp = SimpleDateFormat("yyyyMMdd_HHmmss", Locale.US).format(Date())
                val fileName = "instagram_pro_$stamp.xlsx"
                val saved = saveFile(bytes, fileName, "application/vnd.openxmlformats-officedocument.spreadsheetml.sheet")
                downloadsCount++
                lastSavedName = saved
                main.post {
                    if (::dlButton.isInitialized) dlButton.text = "⬇ $downloadsCount"
                    toast("Exported: $saved")
                }
            } catch (e: Exception) {
                toast("Export failed: ${e.message ?: "err"}")
            }
        }.start()
    }

    private fun copyTextToClipboard(label: String, text: String, successMsg: String) {
        try {
            val cb = getSystemService(CLIPBOARD_SERVICE) as ClipboardManager
            cb.setPrimaryClip(ClipData.newPlainText(label, text))
            toast(successMsg)
        } catch (_: Exception) {
            toast("Clipboard copy failed")
        }
    }

    private fun toggleAutoMailAction() {
        val next = withState(save = true) { st ->
            val v = !st.optBoolean("autoMailOnRegistered", true)
            st.put("autoMailOnRegistered", v)
            st.put("statusMsg", if (v) "Auto Mail + Cookie: ON" else "Auto Mail + Cookie: OFF (Manual)")
            v
        }
        updateBottomButtonsUi()
        refreshUi()
        toast(if (next) "Auto Mail + Cookie ON (I agree এর পর অটো)" else "Auto Mail + Cookie OFF")
    }

    private fun toggleAutoNameAction() {
        val next = withState(save = true) { st ->
            val v = !st.optBoolean("autoNameEnabled", true)
            st.put("autoNameEnabled", v)
            st.put("statusMsg", if (v) "Auto Name: ON" else "Auto Name: OFF")
            v
        }
        updateBottomButtonsUi()
        refreshUi()
        if (next) {
            fillRandomNameNowInActiveTab()
        } else {
            toast("Auto Name OFF")
        }
    }

    private fun fillRandomNameNowInActiveTab() {
        val tabIdx = activeTabIndex
        val wv = activeWebView()
        if (wv == null || tabs[tabIdx].isStartPage) {
            toast("Auto Name ON")
            return
        }
        val jsCall = "(function(){try{if(window.__mspFillRandomNameNow){return window.__mspFillRandomNameNow(true);}return 'missing';}catch(e){return 'err';}})();"
        wv.evaluateJavascript(jsCall) { rawRes ->
            val cleaned = rawRes?.trim()?.trim('"').orEmpty()
            when (cleaned) {
                "filled" -> toast("Auto Name ON · Random name filled")
                "missing" -> {
                    injectIdle(tabIdx)
                    main.postDelayed({
                        tabs[tabIdx].webView?.evaluateJavascript(jsCall) { delayedRes ->
                            val dc = delayedRes?.trim()?.trim('"').orEmpty()
                            toast(if (dc == "filled") "Auto Name ON · Random name filled" else "Auto Name ON")
                        }
                    }, 350L)
                }
                else -> toast("Auto Name ON")
            }
        }
    }

    private fun openCookieLoginDialog() {
        BrowserHelpers.showCookieLoginDialog(this, activeTabIndex + 1) { rawCookie ->
            loginWithCookieAction(activeTabIndex, rawCookie)
        }
    }

    private fun loginWithCookieAction(tabIndex: Int, rawInput: String) {
        val parsedCookies = BrowserHelpers.parseInstagramCookies(rawInput)
        val hasAuth = parsedCookies.any {
            it.first.equals("sessionid", ignoreCase = true) ||
                it.first.equals("ds_user_id", ignoreCase = true)
        }
        if (parsedCookies.isEmpty() || !hasAuth) {
            toast("Valid Instagram cookie (with sessionid) required")
            return
        }

        val dsUid = parsedCookies.firstOrNull { it.first.equals("ds_user_id", ignoreCase = true) }?.second.orEmpty()
        withState(save = true) { st ->
            if (dsUid.isNotBlank()) {
                // Remove dsUid from completedDsUserIds so Cookie Login keeps screen-text detection active
                val arr = st.optJSONArray("completedDsUserIds") ?: JSONArray()
                val filtered = JSONArray()
                for (i in 0 until arr.length()) {
                    val item = arr.optString(i)
                    if (item.isNotBlank() && item != dsUid) {
                        filtered.put(item)
                    }
                }
                st.put("completedDsUserIds", filtered)
            }
            st.put("cookieLoginDsUid", dsUid)
            st.put("autoMailOnRegistered", true)
            st.put("startedTaskId", "")
            st.put("lastUsername", "")
            st.put("lastUsernameVerifiedTask", "")
            st.put("lastManualUser", "")
            st.put("lastManualPass", "")
            st.put("contactStageTask", "")
            st.put("contactEmail", "")
            st.put("contactFetchedCode", "")
            st.put("contactEmailSubmittedAt", 0)
            st.put("contactCodeFilledAt", 0)
            st.put("contactAddedSeenAt", 0)
            st.put("contactCodeScreenSince", 0)
            st.put("emailDoneTask", "")
            st.put("postMailActionStage", "")
            st.put("postMailTaskId", "")
            st.put("postMailStartedAt", 0)
            st.put("postMailAddIgClickedAt", 0)
            st.put("statusMsg", "Cookie Login: Tab ${tabIndex + 1} · Auto Mail ON")
        }
        tabs[tabIndex].allowManualFacebookUntil = 0L
        tabs[tabIndex].lastNonFbUrl = ""
        tabs[tabIndex].lastFbRedirectAt = 0L

        updateBottomButtonsUi()
        toast("Cookie Login: Loading Instagram in Tab ${tabIndex + 1}…")
        refreshUi()

        wipeTabStorageAndCookiesAsync(tabIndex, destroyFirst = true) {
            recreateTabWebViewOnUi(tabIndex)
            val fp = applyPendingFp(tabIndex) ?: ensureInitialFp(tabIndex).also {
                tabs[tabIndex].fp = it
                applyFpToTab(tabIndex, it, updateEngineUa = true)
            }
            val cm = getCookieManagerForTab(tabIndex)
            cm.setAcceptCookie(true)
            tabs[tabIndex].webView?.let { wv ->
                try {
                    cm.setAcceptThirdPartyCookies(wv, true)
                } catch (_: Exception) {
                }
            }
            val hosts = listOf(
                "https://www.instagram.com/",
                "https://m.instagram.com/",
                "https://i.instagram.com/",
                "https://accountscenter.instagram.com/"
            )
            var hasCustomLang = false
            for ((k, rawVal) in parsedCookies) {
                if (k.equals("ig_lang", ignoreCase = true)) hasCustomLang = true
                val cleanVal = if (k.equals("rur", ignoreCase = true)) {
                    formatRurCookieValue(rawVal).ifBlank { rawVal }
                } else {
                    rawVal
                }
                for (h in hosts) {
                    cm.setCookie(h, "$k=$cleanVal; Domain=.instagram.com; Path=/; Secure")
                }
            }
            if (!hasCustomLang) {
                setIgSessionCookies(tabIndex, fp)
            }
            try {
                cm.flush()
            } catch (_: Exception) {
            }

            val selLang = withState(save = false) { normalizeSelectedLang(it.optString("selectedLang", "en")) }
            val cc = fp.optString("countryCode", "").trim()
            val spec = BrowserHelpers.resolveLanguageSpec(selLang, cc)
            val targetUrl = "https://www.instagram.com/?hl=${spec.igLang}"

            main.postDelayed({
                try {
                    val wv = tabs[tabIndex].webView
                    if (!isFinishing && !isDestroyed && tabs[tabIndex].alive && wv != null) {
                        tabs[tabIndex].isStartPage = false
                        tabs[tabIndex].currentUrl = targetUrl
                        if (tabIndex == activeTabIndex && ::urlInput.isInitialized && !urlInput.hasFocus()) {
                            urlInput.setText(targetUrl)
                        }
                        updateTabCardsUi()
                        wv.loadUrl(targetUrl, acceptLangHeaders(fp))
                    }
                } catch (_: Exception) {
                }
            }, 180L)
        }
    }

    private fun assetBytes(path: String): ByteArray? {
        LicenseGate.getAssetBytes(path)?.let { return it }
        return try {
            assets.open(path).use { it.readBytes() }
        } catch (_: Exception) {
            null
        }
    }

    private fun assetSrc(path: String): String {
        synchronized(assetCache) {
            assetCache[path]?.let { return it }
        }
        val text = LicenseGate.getAsset(path) ?: try {
            assets.open(path).bufferedReader(Charsets.UTF_8).use { it.readText() }
        } catch (_: Exception) {
            ""
        }
        if (text.isNotEmpty()) {
            synchronized(assetCache) {
                assetCache[path] = text
            }
        }
        return text
    }

    private fun isIgHost(url: String?): Boolean = BrowserHelpers.isIgHostUrl(url)

    private fun shouldBlockAutoFacebookRedirect(tabIndex: Int, targetUrl: String?): Boolean {
        val tab = tabs[tabIndex]
        val (autoMailOn, contactTask, postMailStage) = withState(save = false) { st ->
            Triple(
                st.optBoolean("autoMailOnRegistered", true),
                st.optString("contactStageTask", ""),
                st.optString("postMailActionStage", "")
            )
        }
        return BrowserHelpers.shouldBlockAutoFacebookRedirect(
            targetUrl = targetUrl,
            lastNonFbUrl = tab.lastNonFbUrl,
            currentUrl = tab.currentUrl,
            allowManualFacebookUntilMs = tab.allowManualFacebookUntil,
            nowMs = System.currentTimeMillis(),
            autoMailOnRegistered = autoMailOn,
            contactStageTask = contactTask,
            postMailActionStage = postMailStage
        )
    }

    private fun redirectBlockedFacebookToAccountsCenter(tabIndex: Int, view: WebView?) {
        val tab = tabs[tabIndex]
        val now = System.currentTimeMillis()
        if (now - tab.lastFbRedirectAt < 1200L) {
            main.post {
                try {
                    view?.stopLoading()
                } catch (_: Exception) {
                }
            }
            return
        }
        tab.lastFbRedirectAt = now
        val contactTask = withState(save = false) { it.optString("contactStageTask", "") }
        val nextUrl = BrowserHelpers.redirectTargetAfterBlockedFacebook(contactTask)
        tab.isStartPage = false
        tab.currentUrl = nextUrl
        tab.lastNonFbUrl = nextUrl
        val fp = tab.fp ?: withState(save = false) { it.optJSONObject("deviceProfile") }
        withState(save = true) { st ->
            st.put("statusMsg", "Blocked Facebook redirect -> Accounts Center")
        }
        toast("Opening Accounts Center (Facebook blocked)")
        main.post {
            try {
                refreshUi()
                if (!isFinishing && !isDestroyed && tab.alive && view != null) {
                    view.stopLoading()
                    view.loadUrl(nextUrl, acceptLangHeaders(fp))
                    if (tabIndex == activeTabIndex && ::urlInput.isInitialized && !urlInput.hasFocus()) {
                        urlInput.setText(nextUrl)
                    }
                    updateTabCardsUi()
                }
            } catch (_: Exception) {
            }
        }
    }

    private fun injectEarly(tabIndex: Int, hintUrl: String? = null) {
        main.post {
            try {
                if (isFinishing || isDestroyed) return@post
                val tab = tabs[tabIndex]
                val wv = tab.webView ?: return@post
                if (!tab.alive) return@post
                val currentUrl = wv.url
                val targetUrl = if (!currentUrl.isNullOrBlank() && currentUrl != "about:blank") currentUrl else hintUrl
                if (!isIgHost(targetUrl)) return@post
                val fp = tab.fp ?: withState(save = false) { it.optJSONObject("deviceProfile") }
                val fpLiteral = fp?.toString() ?: "null"
                val fpInject = assetSrc("ext/fp_inject.js")
                if (fpInject.isEmpty()) return@post
                val js = "(function(){if(window.__mspEarly)return;window.__mspEarly=1;try{var __p=" +
                    fpLiteral +
                    ";if(__p&&__p.ua)sessionStorage.setItem('__msp_active_fp',JSON.stringify(__p));}catch(e){}\n" +
                    fpInject +
                    "})()"
                wv.evaluateJavascript(js, null)
            } catch (_: Exception) {
            }
        }
    }

    private fun injectIdle(tabIndex: Int) {
        main.post {
            try {
                if (isFinishing || isDestroyed) return@post
                val tab = tabs[tabIndex]
                val wv = tab.webView ?: return@post
                if (!tab.alive) return@post
                val currentUrl = wv.url
                if (!isIgHost(currentUrl) || currentUrl == "about:blank") return@post
                val shim = assetSrc("ext/chrome_shim.js")
                val fpData = assetSrc("ext/fp_data.js")
                val fpBridge = assetSrc("ext/fp_bridge.js")
                val content = assetSrc("ext/content.js")
                if (shim.isEmpty() || content.isEmpty()) return@post
                val js = "(function(){if(window.__mspIdle)return;window.__mspIdle=1;\n" +
                    shim + "\n" + fpData + "\n" + fpBridge + "\n" + content + "})()"
                wv.evaluateJavascript(js, null)
            } catch (_: Exception) {
            }
        }
    }

    private fun buildFallbackFp(
        desktopMode: Boolean,
        devicePool: String = "mix",
        browserType: String = "mix",
        selectedLang: String = "en"
    ): JSONObject {
        val normPool = normalizeDevicePool(devicePool)
        val normBrowser = normalizeBrowserType(browserType)
        val normLang = normalizeSelectedLang(selectedLang)
        val useFirefox = when (normBrowser) {
            "firefox" -> true
            "chrome" -> false
            else -> rnd.nextInt(100) < 35
        }
        val langSpec = BrowserHelpers.resolveLanguageSpec(normLang, "US")
        val webDeviceId = UUID.randomUUID().toString().uppercase(Locale.ROOT)
        val deviceGuid = UUID.randomUUID().toString().lowercase(Locale.ROOT)
        val webSessionId = UUID.randomUUID().toString().replace("-", "").take(6).lowercase(Locale.ROOT)
        val senderOn = withState(save = false) { it.optBoolean("webSenderEnabled", true) }
        val ffMajor = 138
        return if (desktopMode && useFirefox) {
            JSONObject().apply {
                put("id", "fp_ff_desk_" + System.currentTimeMillis().toString(36))
                put("webDeviceId", webDeviceId)
                put("deviceGuid", deviceGuid)
                put("webSessionId", webSessionId)
                put("webAppId", "936619743392459")
                put("connectionType", "WIFI")
                put("webSenderEnabled", senderOn)
                put("devicePool", normPool)
                put("browserType", "firefox")
                put("selectedLang", normLang)
                put("langCode", langSpec.code)
                put("isDesktop", true)
                put("desktopMode", true)
                put("osFamily", "Windows")
                put("brand", "Windows")
                put("rawModel", "Win32")
                put("model", "Windows 11")
                put("androidVer", 15)
                put("platform", "Win32")
                put("oscpu", "Windows NT 10.0; Win64; x64")
                put("chPlatform", "Windows")
                put("chPlatformVer", "15.0.0")
                put("vendor", "")
                put("productSub", "20100101")
                put("buildID", "20181001000000")
                put("hasUaData", false)
                put("arch", "x86")
                put("bitness", "64")
                put("chromeMajor", 0)
                put("chromeVersion", "$ffMajor.0")
                put("browserBrand", "Firefox")
                put("browserMajor", ffMajor.toString())
                put("dpr", 1)
                put("locale", langSpec.locale)
                put("igLang", langSpec.igLang)
                put("countryCode", "US")
                put("tz", "America/New_York")
                put("tzOff", 300)
                put("lat", 40.7128)
                put("lon", -74.0060)
                put("geoAccuracy", 10.0)
                put("city", "New York, USA")
                put("screenW", 1920)
                put("screenH", 1080)
                put("cores", 8)
                put("memory", JSONObject.NULL)
                put("maxTouchPoints", 0)
                put("gpuVendor", "Mozilla")
                put("gpuRenderer", "NVIDIA GeForce RTX 3060, or similar")
                put("canvasDelta", 1)
                put("audioDelta", 0.000002)
                put(
                    "ua",
                    "Mozilla/5.0 (Windows NT 10.0; Win64; x64; rv:$ffMajor.0) Gecko/20100101 Firefox/$ffMajor.0"
                )
            }
        } else if (desktopMode) {
            JSONObject().apply {
                put("id", "fp_desk_" + System.currentTimeMillis().toString(36))
                put("webDeviceId", webDeviceId)
                put("deviceGuid", deviceGuid)
                put("webSessionId", webSessionId)
                put("webAppId", "936619743392459")
                put("connectionType", "WIFI")
                put("webSenderEnabled", senderOn)
                put("devicePool", normPool)
                put("browserType", "chrome")
                put("selectedLang", normLang)
                put("langCode", langSpec.code)
                put("isDesktop", true)
                put("desktopMode", true)
                put("osFamily", "Windows")
                put("brand", "Windows")
                put("rawModel", "Win32")
                put("model", "Windows 11")
                put("androidVer", 15)
                put("platform", "Win32")
                put("chPlatform", "Windows")
                put("chPlatformVer", "15.0.0")
                put("vendor", "Google Inc.")
                put("productSub", "20030107")
                put("hasUaData", true)
                put("arch", "x86")
                put("bitness", "64")
                val dChMaj = if (realChromeMajor in 120..150) realChromeMajor else 145
                put("chromeMajor", dChMaj)
                put("chromeVersion", "$dChMaj.0.0.0")
                put("browserBrand", "Google Chrome")
                put("browserMajor", dChMaj.toString())
                put("dpr", 1)
                put("locale", langSpec.locale)
                put("igLang", langSpec.igLang)
                put("countryCode", "US")
                put("tz", "America/New_York")
                put("tzOff", 300)
                put("lat", 40.7128)
                put("lon", -74.0060)
                put("geoAccuracy", 10.0)
                put("city", "New York, USA")
                put("screenW", 1920)
                put("screenH", 1080)
                put("cores", 8)
                put("memory", 8)
                put("maxTouchPoints", 0)
                put("gpuVendor", "Google Inc. (NVIDIA)")
                put("gpuRenderer", "ANGLE (NVIDIA, NVIDIA GeForce RTX 3060 Direct3D11 vs_5_0 ps_5_0, D3D11)")
                put("canvasDelta", 1)
                put("audioDelta", 0.000002)
                put(
                    "ua",
                    "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/$dChMaj.0.0.0 Safari/537.36"
                )
            }
        } else if (normPool == "iphone" && useFirefox) {
            JSONObject().apply {
                put("id", "fp_ff_ios_" + System.currentTimeMillis().toString(36))
                put("webDeviceId", webDeviceId)
                put("deviceGuid", deviceGuid)
                put("webSessionId", webSessionId)
                put("webAppId", "936619743392459")
                put("connectionType", "WIFI")
                put("webSenderEnabled", senderOn)
                put("devicePool", "iphone")
                put("browserType", "firefox")
                put("selectedLang", normLang)
                put("langCode", langSpec.code)
                put("isDesktop", false)
                put("desktopMode", false)
                put("osFamily", "iOS")
                put("brand", "Apple")
                put("rawModel", "iPhone 15 Pro")
                put("model", "iPhone")
                put("androidVer", 0)
                put("platform", "iPhone")
                put("chPlatform", "iOS")
                put("chPlatformVer", "18.3")
                put("vendor", "Apple Computer, Inc.")
                put("productSub", "20030107")
                put("hasUaData", false)
                put("arch", "")
                put("bitness", 64)
                put("chromeMajor", 0)
                put("chromeVersion", "$ffMajor.0")
                put("browserBrand", "Firefox")
                put("browserMajor", ffMajor.toString())
                put("dpr", 3)
                put("locale", langSpec.locale)
                put("igLang", langSpec.igLang)
                put("countryCode", "US")
                put("tz", "America/New_York")
                put("tzOff", 300)
                put("lat", 40.7128)
                put("lon", -74.0060)
                put("geoAccuracy", 10.0)
                put("city", "New York, USA")
                put("screenW", 393)
                put("screenH", 852)
                put("cores", 6)
                put("memory", 6)
                put("maxTouchPoints", 5)
                put("gpuVendor", "Apple Inc.")
                put("gpuRenderer", "Apple GPU")
                put("canvasDelta", 1)
                put("audioDelta", 0.000002)
                put(
                    "ua",
                    "Mozilla/5.0 (iPhone; CPU iPhone OS 18_3 like Mac OS X) AppleWebKit/605.1.15 (KHTML, like Gecko) FxiOS/$ffMajor.0 Mobile/15E148 Safari/605.1.15"
                )
            }
        } else if (normPool == "iphone") {
            JSONObject().apply {
                put("id", "fp_ios_" + System.currentTimeMillis().toString(36))
                put("webDeviceId", webDeviceId)
                put("deviceGuid", deviceGuid)
                put("webSessionId", webSessionId)
                put("webAppId", "936619743392459")
                put("connectionType", "WIFI")
                put("webSenderEnabled", senderOn)
                put("devicePool", "iphone")
                put("browserType", "chrome")
                put("selectedLang", normLang)
                put("langCode", langSpec.code)
                put("isDesktop", false)
                put("desktopMode", false)
                put("osFamily", "iOS")
                put("brand", "Apple")
                put("rawModel", "iPhone 15 Pro")
                put("model", "iPhone")
                put("androidVer", 0)
                put("platform", "iPhone")
                put("chPlatform", "iOS")
                put("chPlatformVer", "18.3")
                put("vendor", "Apple Computer, Inc.")
                put("productSub", "20030107")
                put("hasUaData", false)
                put("arch", "")
                put("bitness", 64)
                put("chromeMajor", 0)
                put("chromeVersion", "18.3")
                put("browserBrand", "Safari")
                put("browserMajor", "18")
                put("dpr", 3)
                put("locale", langSpec.locale)
                put("igLang", langSpec.igLang)
                put("countryCode", "US")
                put("tz", "America/New_York")
                put("tzOff", 300)
                put("lat", 40.7128)
                put("lon", -74.0060)
                put("geoAccuracy", 10.0)
                put("city", "New York, USA")
                put("screenW", 393)
                put("screenH", 852)
                put("cores", 6)
                put("memory", 6)
                put("maxTouchPoints", 5)
                put("gpuVendor", "Apple Inc.")
                put("gpuRenderer", "Apple GPU")
                put("canvasDelta", 1)
                put("audioDelta", 0.000002)
                put(
                    "ua",
                    "Mozilla/5.0 (iPhone; CPU iPhone OS 18_3 like Mac OS X) AppleWebKit/605.1.15 (KHTML, like Gecko) Version/18.3 Mobile/15E148 Safari/604.1"
                )
            }
        } else if (useFirefox) {
            JSONObject().apply {
                put("id", "fp_ff_mob_" + System.currentTimeMillis().toString(36))
                put("webDeviceId", webDeviceId)
                put("deviceGuid", deviceGuid)
                put("webSessionId", webSessionId)
                put("webAppId", "936619743392459")
                put("connectionType", "WIFI")
                put("webSenderEnabled", senderOn)
                put("devicePool", normPool)
                put("browserType", "firefox")
                put("selectedLang", normLang)
                put("langCode", langSpec.code)
                put("isDesktop", false)
                put("desktopMode", false)
                put("osFamily", "Android")
                put("brand", "Samsung")
                put("rawModel", "SM-A556E")
                put("model", "SM-A556E")
                put("androidVer", 14)
                put("platform", "Linux aarch64")
                put("oscpu", "Linux aarch64")
                put("chPlatform", "Android")
                put("chPlatformVer", "14.0.0")
                put("vendor", "")
                put("productSub", "20100101")
                put("buildID", "20181001000000")
                put("hasUaData", false)
                put("arch", "arm")
                put("bitness", "64")
                put("chromeMajor", 0)
                put("chromeVersion", "$ffMajor.0")
                put("browserBrand", "Firefox")
                put("browserMajor", ffMajor.toString())
                put("build", "UP1A.231005.007")
                put("dpr", 2.625)
                put("locale", langSpec.locale)
                put("igLang", langSpec.igLang)
                put("countryCode", "US")
                put("tz", "America/New_York")
                put("tzOff", 300)
                put("lat", 40.7128)
                put("lon", -74.0060)
                put("geoAccuracy", 10.0)
                put("city", "New York, USA")
                put("screenW", 384)
                put("screenH", 854)
                put("cores", 8)
                put("memory", JSONObject.NULL)
                put("maxTouchPoints", 5)
                put("gpuVendor", "ARM")
                put("gpuRenderer", "Mali-G68 MP5")
                put("canvasDelta", 1)
                put("audioDelta", 0.000002)
                put(
                    "ua",
                    "Mozilla/5.0 (Android 14; Mobile; rv:$ffMajor.0) Gecko/$ffMajor.0 Firefox/$ffMajor.0"
                )
            }
        } else {
            JSONObject().apply {
                put("id", "fp_mob_" + System.currentTimeMillis().toString(36))
                put("webDeviceId", webDeviceId)
                put("deviceGuid", deviceGuid)
                put("webSessionId", webSessionId)
                put("webAppId", "936619743392459")
                put("connectionType", "WIFI")
                put("webSenderEnabled", senderOn)
                put("devicePool", normPool)
                put("browserType", "chrome")
                put("selectedLang", normLang)
                put("langCode", langSpec.code)
                put("isDesktop", false)
                put("desktopMode", false)
                put("osFamily", "Android")
                put("brand", "Samsung")
                put("rawModel", "SM-A556E")
                put("model", "SM-A556E")
                put("androidVer", 14)
                put("platform", "Linux armv8l")
                put("chPlatform", "Android")
                put("chPlatformVer", "14.0.0")
                put("vendor", "Google Inc.")
                put("productSub", "20030107")
                put("hasUaData", true)
                put("arch", "arm")
                put("bitness", "64")
                val chMaj = if (realChromeMajor in 120..150) realChromeMajor else 145
                val chFull = if (realChromeVersion.isNotBlank() && chMaj == realChromeMajor) realChromeVersion else "$chMaj.0.7632.159"
                put("chromeMajor", chMaj)
                put("chromeVersion", chFull)
                put("browserBrand", "Google Chrome")
                put("browserMajor", chMaj.toString())
                put("build", "UP1A.231005.007")
                put("dpr", 2.625)
                put("locale", langSpec.locale)
                put("igLang", langSpec.igLang)
                put("countryCode", "US")
                put("tz", "America/New_York")
                put("tzOff", 300)
                put("lat", 40.7128)
                put("lon", -74.0060)
                put("geoAccuracy", 10.0)
                put("city", "New York, USA")
                put("screenW", 384)
                put("screenH", 854)
                put("cores", 8)
                put("memory", 8)
                put("maxTouchPoints", 5)
                put("gpuVendor", "ARM")
                put("gpuRenderer", "Mali-G68 MP5")
                put("canvasDelta", 1)
                put("audioDelta", 0.000002)
                put(
                    "ua",
                    "Mozilla/5.0 (Linux; Android 14; SM-A556E Build/UP1A.231005.007) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/$chFull Mobile Safari/537.36"
                )
            }
        }
    }

    private fun ensureInitialFp(tabIndex: Int): JSONObject {
        val (deskOn, pool, browser, selLang) = withState(save = false) { st ->
            listOf(
                st.optBoolean("desktopMode", false),
                normalizeDevicePool(st.optString("devicePool", "mix")),
                normalizeBrowserType(st.optString("browserType", "mix")),
                normalizeSelectedLang(st.optString("selectedLang", "en"))
            )
        }.let { Quad(it[0] as Boolean, it[1] as String, it[2] as String, it[3] as String) }
        val stateKey = if (tabIndex == 0) "deviceProfile" else "deviceProfileTab2"
        val existing = withState(save = false) { it.optJSONObject(stateKey) }
        val poolOk = existing != null && (
            deskOn ||
                pool == "mix" ||
                (pool == "iphone" && existing.optString("osFamily").equals("iOS", ignoreCase = true)) ||
                (pool == "android" && !existing.optString("osFamily").equals("iOS", ignoreCase = true))
            )
        val isFfFp = existing?.optString("browserBrand").equals("Firefox", ignoreCase = true)
        val browserOk = when (browser) {
            "firefox" -> isFfFp
            "chrome" -> !isFfFp
            else -> true
        }
        val langOk = existing?.optString("selectedLang", "en").equals(selLang, ignoreCase = true)
        if (existing != null &&
            poolOk &&
            browserOk &&
            langOk &&
            existing.optString("ua").isNotBlank() &&
            existing.optString("webDeviceId").isNotBlank() &&
            existing.optBoolean("isDesktop", false) == deskOn
        ) {
            return existing
        }
        val fallback = buildFallbackFp(deskOn, pool, browser, selLang)
        withState(save = true) {
            it.put("selectedLang", selLang)
            it.put("multiLang", selLang != "en")
            it.put("browserType", browser)
            it.put("devicePool", pool)
            it.put(stateKey, fallback)
        }
        return fallback
    }

    private data class Quad<A, B, C, D>(val first: A, val second: B, val third: C, val fourth: D)

    private fun acceptLangHeaders(profile: JSONObject?): Map<String, String> {
        val selLang = withState(save = false) { it.optString("selectedLang", "en") }
        val rawLoc = profile?.optString("locale")?.trim().orEmpty()
        val cc = profile?.optString("countryCode")?.trim().orEmpty()
        val spec = BrowserHelpers.resolveLanguageSpec(
            profile?.optString("selectedLang")?.ifBlank { selLang } ?: selLang,
            cc
        )
        val loc = if (rawLoc.isNotBlank()) rawLoc else spec.locale
        val baseLang = loc.substringBefore('-').lowercase(Locale.ROOT)
        val headerVal = when {
            loc.equals("en-US", ignoreCase = true) -> "en-US,en;q=0.9"
            baseLang == "en" -> "$loc,en;q=0.9"
            else -> "$loc,$baseLang;q=0.9,en-US;q=0.8,en;q=0.7"
        }
        return mapOf("Accept-Language" to headerVal)
    }

    private fun detectRealChromeVersion() {
        try {
            val defUa = WebSettings.getDefaultUserAgent(this)
            val m = Regex("Chrome/(\\d+)\\.(\\d+\\.\\d+\\.\\d+)").find(defUa)
            if (m != null) {
                val maj = m.groupValues[1].toIntOrNull() ?: 0
                if (maj in 100..150) {
                    realChromeMajor = maj
                    realChromeVersion = "${m.groupValues[1]}.${m.groupValues[2]}"
                }
            }
        } catch (_: Exception) {
        }
    }

    private fun setIgSessionCookies(tabIndex: Int, profile: JSONObject?) {
        try {
            val cm = getCookieManagerForTab(tabIndex)
            val selLang = withState(save = false) { it.optString("selectedLang", "en") }
            val cc = profile?.optString("countryCode")?.trim().orEmpty()
            val spec = BrowserHelpers.resolveLanguageSpec(
                profile?.optString("selectedLang")?.ifBlank { selLang } ?: selLang,
                cc
            )
            val lang = profile?.optString("igLang")?.trim()?.takeIf { it.isNotBlank() } ?: spec.igLang
            val hosts = listOf(
                "https://www.instagram.com/",
                "https://m.instagram.com/",
                "https://accountscenter.instagram.com/"
            )
            for (h in hosts) {
                cm.setCookie(h, "ig_lang=$lang; Domain=.instagram.com; Path=/; Secure")
            }
            cm.flush()
        } catch (_: Exception) {
        }
    }

    private fun applyPendingFp(tabIndex: Int): JSONObject? {
        val tab = tabs[tabIndex]
        val stateKey = if (tabIndex == 0) "deviceProfile" else "deviceProfileTab2"
        val p = tab.pendingFp ?: tab.fp ?: withState(save = false) { it.optJSONObject(stateKey) }
        tab.pendingFp = null
        if (p != null) {
            tab.fp = p
            applyFpToTab(tabIndex, p, updateEngineUa = true)
            setIgSessionCookies(tabIndex, p)
        }
        return p
    }

    private fun destroyTabWebViewOnUi(tabIndex: Int) {
        if (isFinishing || isDestroyed) return
        val tab = tabs[tabIndex]
        val wv = tab.webView ?: return
        tab.alive = false
        tab.webView = null
        try {
            wv.stopLoading()
            wv.removeJavascriptInterface("MSPBridge")
            wv.clearHistory()
            wv.clearCache(true)
            @Suppress("DEPRECATION")
            wv.clearFormData()
            wv.clearSslPreferences()
            wv.removeAllViews()
            if (::webViewContainer.isInitialized) {
                webViewContainer.removeView(wv)
            }
            wv.destroy()
        } catch (_: Exception) {
        }
    }

    private fun recreateTabWebViewOnUi(tabIndex: Int) {
        if (isFinishing || isDestroyed || !::webViewContainer.isInitialized) return
        destroyTabWebViewOnUi(tabIndex)
        val freshWv = createFreshWebViewInstance(tabIndex)
        tabs[tabIndex].webView = freshWv
        tabs[tabIndex].alive = true
        setupWebView(tabIndex, freshWv)
        freshWv.visibility = if (tabIndex == activeTabIndex) View.VISIBLE else View.GONE
        webViewContainer.addView(
            freshWv,
            FrameLayout.LayoutParams(FrameLayout.LayoutParams.MATCH_PARENT, FrameLayout.LayoutParams.MATCH_PARENT)
        )
    }

    private fun tzOffsetMinutesForId(tzId: String?): Int? {
        if (tzId.isNullOrBlank()) return null
        return try {
            val tz = java.util.TimeZone.getTimeZone(tzId)
            if (tz.id == "GMT" && !tzId.equals("GMT", ignoreCase = true) && !tzId.equals("UTC", ignoreCase = true)) {
                null
            } else {
                -(tz.getOffset(System.currentTimeMillis()) / 60000)
            }
        } catch (_: Exception) {
            null
        }
    }

    private fun defaultTzForCountry(cc: String): String? = when (cc.uppercase(Locale.ROOT)) {
        "BD" -> "Asia/Dhaka"
        "IN" -> "Asia/Kolkata"
        "PK" -> "Asia/Karachi"
        "US" -> "America/New_York"
        "GB" -> "Europe/London"
        "CA" -> "America/Toronto"
        "AU" -> "Australia/Sydney"
        "DE" -> "Europe/Berlin"
        "FR" -> "Europe/Paris"
        "ES" -> "Europe/Madrid"
        "MX" -> "America/Mexico_City"
        "BR" -> "America/Sao_Paulo"
        "PT" -> "Europe/Lisbon"
        "IT" -> "Europe/Rome"
        "ID" -> "Asia/Jakarta"
        "TR" -> "Europe/Istanbul"
        "VN" -> "Asia/Ho_Chi_Minh"
        "PL" -> "Europe/Warsaw"
        "NL" -> "Europe/Amsterdam"
        "MY" -> "Asia/Kuala_Lumpur"
        "PH" -> "Asia/Manila"
        "RO" -> "Europe/Bucharest"
        "CZ" -> "Europe/Prague"
        "HU" -> "Europe/Budapest"
        "SE" -> "Europe/Stockholm"
        "SA" -> "Asia/Riyadh"
        "AE" -> "Asia/Dubai"
        "RU" -> "Europe/Moscow"
        "TH" -> "Asia/Bangkok"
        "JP" -> "Asia/Tokyo"
        "KR" -> "Asia/Seoul"
        "SG" -> "Asia/Singapore"
        else -> null
    }

    private fun fetchJsonUrl(urlStr: String, timeoutMs: Int = 2500, useActiveProxy: Boolean = true): JSONObject? {
        return try {
            val p = proxySettings
            val url = URL(urlStr)
            val conn = if (useActiveProxy && p.enabled && p.isConfigured()) {
                val localPort = LocalProxyRelay.ensureRunning(p)
                val javaProxy = Proxy(Proxy.Type.HTTP, InetSocketAddress("127.0.0.1", localPort))
                url.openConnection(javaProxy) as HttpURLConnection
            } else {
                url.openConnection() as HttpURLConnection
            }
            conn.apply {
                connectTimeout = timeoutMs
                readTimeout = timeoutMs
                requestMethod = "GET"
                setRequestProperty("Accept", "application/json")
                setRequestProperty("Cache-Control", "no-cache")
            }
            if (conn.responseCode in 200..299) {
                val txt = conn.inputStream.bufferedReader(Charsets.UTF_8).use { it.readText() }
                JSONObject(txt)
            } else {
                null
            }
        } catch (_: Exception) {
            null
        }
    }

    private fun fetchLiveIpGeo(forceRefresh: Boolean = false): JSONObject? {
        val now = System.currentTimeMillis()
        if (!forceRefresh && cachedIpGeo != null && now - cachedIpGeoAt < 12000L) {
            return cachedIpGeo
        }
        synchronized(ipGeoLock) {
            val now2 = System.currentTimeMillis()
            if (!forceRefresh && cachedIpGeo != null && now2 - cachedIpGeoAt < 12000L) {
                return cachedIpGeo
            }
            var ip = ""
            var cc = ""
            var tz = ""
            var tzOff: Int? = null
            var city = ""
            val proxyActive = proxySettings.enabled && proxySettings.isConfigured()
            val timeout = if (proxyActive) 6500 else 2500

            val who = fetchJsonUrl("https://ipwho.is/", timeout, useActiveProxy = proxyActive)
            if (who != null && who.optBoolean("success", true)) {
                ip = who.optString("ip", "").trim()
                cc = who.optString("country_code", "").trim().uppercase(Locale.ROOT)
                city = who.optString("city", "").trim()
                val tzObj = who.optJSONObject("timezone")
                if (tzObj != null) {
                    tz = tzObj.optString("id", "").trim()
                    if (tzObj.has("offset")) {
                        tzOff = -(tzObj.optInt("offset", 0) / 60)
                    }
                }
            }

            if (ip.isBlank() || cc.isBlank() || tz.isBlank()) {
                val info = fetchJsonUrl("https://ipinfo.io/json", timeout, useActiveProxy = proxyActive)
                if (info != null) {
                    if (ip.isBlank()) ip = info.optString("ip", "").trim()
                    if (cc.isBlank()) cc = info.optString("country", "").trim().uppercase(Locale.ROOT)
                    if (tz.isBlank()) tz = info.optString("timezone", "").trim()
                    if (city.isBlank()) city = info.optString("city", "").trim()
                }
            }

            if (ip.isBlank() || cc.isBlank()) {
                val cty = fetchJsonUrl("https://api.country.is/", timeout, useActiveProxy = proxyActive)
                if (cty != null) {
                    if (ip.isBlank()) ip = cty.optString("ip", "").trim()
                    if (cc.isBlank()) cc = cty.optString("country", "").trim().uppercase(Locale.ROOT)
                }
            }

            if (ip.isBlank()) {
                val ipify = fetchJsonUrl("https://api.ipify.org?format=json", timeout, useActiveProxy = proxyActive)
                if (ipify != null) {
                    ip = ipify.optString("ip", "").trim()
                }
            }

            if (tz.isBlank() && cc.isNotBlank()) {
                tz = defaultTzForCountry(cc) ?: ""
            }
            if (tzOff == null && tz.isNotBlank()) {
                tzOff = tzOffsetMinutesForId(tz)
            }

            if (ip.isBlank() && cc.isBlank() && tz.isBlank()) {
                if (proxyActive) {
                    cachedIpGeo = null
                    cachedIpGeoAt = 0L
                }
                return if (proxyActive) null else cachedIpGeo
            }

            val geo = JSONObject().apply {
                if (ip.isNotBlank()) put("ip", ip)
                if (cc.isNotBlank()) put("countryCode", cc)
                if (tz.isNotBlank()) put("timezone", tz)
                if (tzOff != null) put("tzOff", tzOff)
                if (city.isNotBlank()) put("city", city)
            }
            cachedIpGeo = geo
            cachedIpGeoAt = System.currentTimeMillis()
            return geo
        }
    }

    private fun applyIpGeoToProfile(fp: JSONObject?, geo: JSONObject?, prevLiveCc: String = ""): JSONObject? {
        if (fp == null) return null
        return try {
            val copy = JSONObject(fp.toString())
            if (geo != null) {
                val ip = geo.optString("ip", "").trim()
                val liveCc = geo.optString("countryCode", "").trim().uppercase(Locale.ROOT)
                val liveTz = geo.optString("timezone", "").trim()
                if (ip.isNotBlank()) copy.put("ip", ip)
                if (liveCc.isNotBlank()) {
                    lastLiveGeoCc = liveCc
                    copy.put("countryCode", liveCc)
                    copy.put("countryMode", "live")
                }
                if (liveTz.isNotBlank()) {
                    copy.put("timezone", liveTz)
                    copy.put("tz", liveTz)
                    val off = if (geo.has("tzOff")) geo.optInt("tzOff") else (tzOffsetMinutesForId(liveTz) ?: copy.optInt("tzOff", 0))
                    copy.put("tzOff", off)
                }
                val city = geo.optString("city", "").trim()
                if (city.isNotBlank()) copy.put("city", city)
            }
            val selLang = normalizeSelectedLang(
                copy.optString("selectedLang").ifBlank {
                    withState(save = false) { it.optString("selectedLang", "en") }
                }
            )
            val effCc = copy.optString("countryCode", prevLiveCc).trim()
            val spec = BrowserHelpers.resolveLanguageSpec(selLang, effCc)
            copy.put("selectedLang", selLang)
            copy.put("langCode", spec.code)
            copy.put("locale", spec.locale)
            copy.put("igLang", spec.igLang)
            copy
        } catch (_: Exception) {
            fp
        }
    }

    private fun wipeTabStorageAndCookiesAsync(tabIndex: Int, destroyFirst: Boolean = true, then: () -> Unit) {
        runOnUi {
            val tab = tabs[tabIndex]
            if (destroyFirst) {
                destroyTabWebViewOnUi(tabIndex)
            } else {
                tab.webView?.let { wv ->
                    try {
                        wv.stopLoading()
                        wv.clearCache(true)
                        wv.clearHistory()
                        @Suppress("DEPRECATION")
                        wv.clearFormData()
                        wv.clearSslPreferences()
                    } catch (_: Exception) {
                    }
                }
            }
            Thread {
                if (!multiProfileSupported) {
                    try {
                        cacheDir?.listFiles()?.forEach { f ->
                            if (f.name.contains("webview", ignoreCase = true) ||
                                f.name.contains("cache", ignoreCase = true) ||
                                f.name.contains("http", ignoreCase = true)
                            ) {
                                f.deleteRecursively()
                            }
                        }
                    } catch (_: Exception) {
                    }
                    try {
                        codeCacheDir?.listFiles()?.forEach { it.deleteRecursively() }
                    } catch (_: Exception) {
                    }
                }
                main.post {
                    try {
                        if (isFinishing || isDestroyed) return@post
                        try {
                            getWebStorageForTab(tabIndex).deleteAllData()
                        } catch (_: Exception) {
                        }
                        try {
                            @Suppress("DEPRECATION")
                            WebViewDatabase.getInstance(this).apply {
                                clearFormData()
                                clearHttpAuthUsernamePassword()
                            }
                        } catch (_: Exception) {
                        }
                        val cm = getCookieManagerForTab(tabIndex)
                        cm.removeAllCookies {
                            cm.removeSessionCookies {
                                try {
                                    cm.flush()
                                } catch (_: Exception) {
                                }
                                main.post {
                                    if (!isFinishing && !isDestroyed) then()
                                }
                            }
                        }
                    } catch (_: Exception) {
                        main.post {
                            if (!isFinishing && !isDestroyed) then()
                        }
                    }
                }
            }.start()
        }
    }

    private fun navigateFreshTab(
        tabIndex: Int,
        url: String,
        recreateInstance: Boolean = true,
        navigate: Boolean = true,
        openStartPage: Boolean = false
    ) {
        main.post {
            try {
                if (isFinishing || isDestroyed) return@post
                val tab = tabs[tabIndex]
                if (recreateInstance || !tab.alive || tab.webView == null) {
                    recreateTabWebViewOnUi(tabIndex)
                } else {
                    tab.webView?.stopLoading()
                    tab.webView?.loadUrl("about:blank")
                }
                val activeFp = applyPendingFp(tabIndex)
                if (openStartPage) {
                    loadStartPage(tabIndex)
                } else if (navigate) {
                    main.postDelayed({
                        try {
                            val wv = tabs[tabIndex].webView
                            if (!isFinishing && !isDestroyed && tabs[tabIndex].alive && wv != null) {
                                setIgSessionCookies(tabIndex, activeFp)
                                tabs[tabIndex].isStartPage = false
                                tabs[tabIndex].currentUrl = url
                                wv.loadUrl(url, acceptLangHeaders(activeFp))
                                if (tabIndex == activeTabIndex && ::urlInput.isInitialized && !urlInput.hasFocus()) {
                                    urlInput.setText(url)
                                }
                                updateTabCardsUi()
                            }
                        } catch (_: Exception) {
                        }
                    }, 180L)
                } else {
                    loadStartPage(tabIndex)
                }
            } catch (_: Exception) {
            }
        }
    }

    private fun rotateAndReloadTab(
        tabIndex: Int,
        forceDesktop: Boolean? = null,
        forcePool: String? = null,
        forceBrowser: String? = null,
        forceLang: String? = null,
        navigate: Boolean = false,
        redirectUrl: String = SIGNUP_URL,
        openStartPage: Boolean = true
    ) {
        val (curDesk, curPool, curBrowser, curLang) = withState(save = false) { st ->
            Quad(
                st.optBoolean("desktopMode", false),
                normalizeDevicePool(st.optString("devicePool", "mix")),
                normalizeBrowserType(st.optString("browserType", "mix")),
                normalizeSelectedLang(st.optString("selectedLang", "en"))
            )
        }
        val useDesktop = forceDesktop ?: curDesk
        val usePool = normalizeDevicePool(forcePool ?: curPool)
        val useBrowser = normalizeBrowserType(forceBrowser ?: curBrowser)
        val useLang = normalizeSelectedLang(forceLang ?: curLang)
        val stateKey = if (tabIndex == 0) "deviceProfile" else "deviceProfileTab2"
        Thread {
            val prevLive = lastLiveGeoCc
            val geo = fetchLiveIpGeo(forceRefresh = true)
            main.post {
                if (isFinishing || isDestroyed) return@post
                genProfileAsync(
                    tabIndex = tabIndex,
                    forceDesktop = useDesktop,
                    forcePool = usePool,
                    forceBrowser = useBrowser,
                    forceLang = useLang,
                    liveGeoOverride = geo
                ) { profile ->
                    val finalProfile = applyIpGeoToProfile(
                        profile ?: buildFallbackFp(useDesktop, usePool, useBrowser, useLang),
                        geo,
                        prevLive
                    )
                    if (finalProfile != null) {
                        tabs[tabIndex].fp = finalProfile
                        tabs[tabIndex].pendingFp = finalProfile
                        withState(save = true) { st ->
                            st.put("selectedLang", useLang)
                            st.put("multiLang", useLang != "en")
                            st.put("desktopMode", useDesktop)
                            st.put("devicePool", usePool)
                            st.put("browserType", useBrowser)
                            st.put(stateKey, finalProfile)
                            if (tabIndex == activeTabIndex) {
                                st.put("deviceProfile", finalProfile)
                            }
                            st.put("autoMailOnRegistered", true)
                            st.put("cookieLoginDsUid", "")
                            st.put("startedTaskId", "")
                            st.put("lastUsername", "")
                            st.put("lastUsernameVerifiedTask", "")
                            st.put("lastManualUser", "")
                            st.put("lastManualPass", "")
                            st.put("contactStageTask", "")
                            st.put("contactEmail", "")
                            st.put("contactFetchedCode", "")
                            st.put("contactEmailSubmittedAt", 0)
                            st.put("contactCodeFilledAt", 0)
                            st.put("contactAddedSeenAt", 0)
                            st.put("contactCodeScreenSince", 0)
                            st.put("emailDoneTask", "")
                            st.put("postMailActionStage", "")
                            st.put("postMailTaskId", "")
                            st.put("postMailStartedAt", 0)
                            st.put("postMailAddIgClickedAt", 0)
                            st.put("statusMsg", "Tab ${tabIndex + 1} cleared & FP rotated")
                        }
                        tabs[tabIndex].allowManualFacebookUntil = 0L
                        tabs[tabIndex].lastNonFbUrl = ""
                        tabs[tabIndex].lastFbRedirectAt = 0L
                        updateBottomButtonsUi()
                    }
                    wipeTabStorageAndCookiesAsync(tabIndex, destroyFirst = true) {
                        navigateFreshTab(
                            tabIndex = tabIndex,
                            url = redirectUrl,
                            recreateInstance = true,
                            navigate = navigate,
                            openStartPage = openStartPage
                        )
                    }
                }
            }
        }.start()
    }

    private fun toggleDesktopModeAction() {
        val (nextDesktop, curPool, curBrowser, curLang) = withState(save = true) { st ->
            val next = !st.optBoolean("desktopMode", false)
            val pool = normalizeDevicePool(st.optString("devicePool", "mix"))
            val br = normalizeBrowserType(st.optString("browserType", "mix"))
            val lang = normalizeSelectedLang(st.optString("selectedLang", "en"))
            st.put("desktopMode", next)
            st.put("selectedLang", lang)
            st.put("multiLang", lang != "en")
            st.put("statusMsg", if (next) "Desktop Mode: ON" else "Desktop Mode: OFF (Mobile)")
            Quad(next, pool, br, lang)
        }
        toast(if (nextDesktop) "Desktop Mode: ON" else "Desktop Mode: OFF (Mobile)")
        rotateAndReloadTab(
            activeTabIndex,
            forceDesktop = nextDesktop,
            forcePool = curPool,
            forceBrowser = curBrowser,
            forceLang = curLang,
            navigate = !activeTab().isStartPage,
            redirectUrl = activeTab().currentUrl.ifBlank { SIGNUP_URL },
            openStartPage = activeTab().isStartPage
        )
    }

    private fun toggleDevicePoolAction() {
        val (nextPool, curBrowser, curLang) = withState(save = true) { st ->
            val cur = normalizeDevicePool(st.optString("devicePool", "mix"))
            val next = when (cur) {
                "mix" -> "iphone"
                "iphone" -> "android"
                else -> "mix"
            }
            val br = normalizeBrowserType(st.optString("browserType", "mix"))
            val lang = normalizeSelectedLang(st.optString("selectedLang", "en"))
            st.put("devicePool", next)
            st.put("desktopMode", false)
            st.put("selectedLang", lang)
            st.put("multiLang", lang != "en")
            st.put(
                "statusMsg",
                when (next) {
                    "iphone" -> "Device Pool: iPhone Only"
                    "android" -> "Device Pool: Android Only"
                    else -> "Device Pool: Mix (iPhone + Android)"
                }
            )
            Triple(next, br, lang)
        }
        toast(
            when (nextPool) {
                "iphone" -> "Device Pool: iPhone Only"
                "android" -> "Device Pool: Android Only"
                else -> "Device Pool: Mix (iPhone + Android)"
            }
        )
        rotateAndReloadTab(
            activeTabIndex,
            forceDesktop = false,
            forcePool = nextPool,
            forceBrowser = curBrowser,
            forceLang = curLang,
            navigate = !activeTab().isStartPage,
            redirectUrl = activeTab().currentUrl.ifBlank { SIGNUP_URL },
            openStartPage = activeTab().isStartPage
        )
    }

    private fun toggleBrowserTypeAction() {
        val (nextBrowser, curDesk, curPool, curLang) = withState(save = true) { st ->
            val cur = normalizeBrowserType(st.optString("browserType", "mix"))
            val next = when (cur) {
                "mix" -> "firefox"
                "firefox" -> "chrome"
                else -> "mix"
            }
            val desk = st.optBoolean("desktopMode", false)
            val pool = normalizeDevicePool(st.optString("devicePool", "mix"))
            val lang = normalizeSelectedLang(st.optString("selectedLang", "en"))
            st.put("browserType", next)
            st.put("selectedLang", lang)
            st.put("multiLang", lang != "en")
            st.put(
                "statusMsg",
                when (next) {
                    "firefox" -> "Browser: Firefox Only"
                    "chrome" -> "Browser: Chrome Only"
                    else -> "Browser: Mix (Firefox + Chrome)"
                }
            )
            Quad(next, desk, pool, lang)
        }
        toast(
            when (nextBrowser) {
                "firefox" -> "Browser: Firefox Only"
                "chrome" -> "Browser: Chrome Only"
                else -> "Browser: Mix (Firefox + Chrome)"
            }
        )
        rotateAndReloadTab(
            activeTabIndex,
            forceDesktop = curDesk,
            forcePool = curPool,
            forceBrowser = nextBrowser,
            forceLang = curLang,
            navigate = !activeTab().isStartPage,
            redirectUrl = activeTab().currentUrl.ifBlank { SIGNUP_URL },
            openStartPage = activeTab().isStartPage
        )
    }

    private fun openLanguagePickerAction() {
        val curLang = withState(save = false) { normalizeSelectedLang(it.optString("selectedLang", "en")) }
        BrowserHelpers.showLanguagePickerDialog(this, curLang) { chosen ->
            withState(save = true) { st ->
                st.put("selectedLang", chosen.code)
                st.put("multiLang", chosen.code != "en")
                st.put("statusMsg", "Language: ${chosen.label}")
            }
            var activeSpec: LangOption = chosen
            var activeUpdatedFp: JSONObject? = null
            for (i in 0..1) {
                val curFp = tabs[i].fp ?: ensureInitialFp(i)
                val cc = curFp.optString("countryCode").ifBlank { cachedIpGeo?.optString("countryCode").orEmpty() }
                val spec = BrowserHelpers.resolveLanguageSpec(chosen.code, cc)
                val copy = JSONObject(curFp.toString()).apply {
                    put("selectedLang", chosen.code)
                    put("langCode", spec.code)
                    put("locale", spec.locale)
                    put("igLang", spec.igLang)
                }
                tabs[i].fp = copy
                tabs[i].pendingFp = copy
                val sk = if (i == 0) "deviceProfile" else "deviceProfileTab2"
                withState(save = true) { st ->
                    st.put(sk, copy)
                    if (i == activeTabIndex) st.put("deviceProfile", copy)
                }
                applyFpToTab(i, copy, updateEngineUa = false)
                setIgSessionCookies(i, copy)
                if (tabs[i].isStartPage) {
                    loadStartPage(i)
                }
                if (i == activeTabIndex) {
                    activeSpec = spec
                    activeUpdatedFp = copy
                }
            }
            val act = activeTab()
            val wv = act.webView
            if (!act.isStartPage && wv != null) {
                val curUrl = act.currentUrl.ifBlank { wv.url.orEmpty() }
                if (curUrl.startsWith("http", ignoreCase = true)) {
                    val nextUrl = if (isIgHost(curUrl)) {
                        try {
                            val parsed = Uri.parse(curUrl)
                            val host = parsed.host?.lowercase(Locale.ROOT).orEmpty()
                            if (host == "accountscenter.instagram.com") {
                                curUrl
                            } else {
                                val builder = parsed.buildUpon().clearQuery()
                                for (name in parsed.queryParameterNames) {
                                    if (!name.equals("hl", ignoreCase = true)) {
                                        for (v in parsed.getQueryParameters(name)) {
                                            builder.appendQueryParameter(name, v)
                                        }
                                    }
                                }
                                builder.appendQueryParameter("hl", activeSpec.igLang)
                                builder.build().toString()
                            }
                        } catch (_: Exception) {
                            curUrl
                        }
                    } else {
                        curUrl
                    }
                    act.currentUrl = nextUrl
                    if (::urlInput.isInitialized && !urlInput.hasFocus()) {
                        urlInput.setText(nextUrl)
                    }
                    wv.loadUrl(nextUrl, acceptLangHeaders(activeUpdatedFp))
                }
            }
            refreshUi()
            toast("Language: ${chosen.label}")
        }
    }

    private fun openDownloads() {
        if (lastSavedName.isNotBlank()) {
            toast("Last saved: $lastSavedName")
        }
        try {
            startActivity(Intent(DownloadManager.ACTION_VIEW_DOWNLOADS))
        } catch (_: Exception) {
            toast("Could not open Downloads")
        }
    }

    private fun copyCookieAction() {
        val cookies = fullCookieString(activeTabIndex)
        if (cookies.isBlank()) {
            toast("No Instagram cookie found in Tab ${activeTabIndex + 1}")
            return
        }
        try {
            val cb = getSystemService(CLIPBOARD_SERVICE) as ClipboardManager
            cb.setPrimaryClip(ClipData.newPlainText("Instagram Cookie", cookies))
            val count = cookies.split("; ").count { it.isNotBlank() }
            val hasSession = cookies.contains("sessionid=")
            toast(
                if (hasSession) {
                    "Tab ${activeTabIndex + 1} Cookie copied! ($count cookies)"
                } else {
                    "Cookie copied ($count · pre-login)"
                }
            )
            if (::copyCookieButton.isInitialized) {
                copyCookieButton.text = "Copied!"
                main.postDelayed({
                    if (!isFinishing && !isDestroyed && ::copyCookieButton.isInitialized) {
                        copyCookieButton.text = "Copy Cookie"
                    }
                }, 1500L)
            }
        } catch (_: Exception) {
            toast("Cookie copy failed")
        }
    }

    private fun handleDownload(tabIndex: Int, url: String, mimeType: String, contentDisposition: String) {
        if (url.startsWith("blob:")) {
            val stamp = SimpleDateFormat("yyyyMMdd_HHmmss", Locale.US).format(Date())
            val lowerMime = mimeType.lowercase(Locale.ROOT)
            val ext = when {
                lowerMime.contains("xlsx") || lowerMime.contains("spreadsheet") -> "xlsx"
                lowerMime.contains("pdf") -> "pdf"
                lowerMime.contains("csv") -> "csv"
                else -> "xlsx"
            }
            val fileName = "instagram_pro_$stamp.$ext"
            val effectiveMime = if (mimeType.isBlank() || mimeType == "application/octet-stream") {
                "application/vnd.openxmlformats-officedocument.spreadsheetml.sheet"
            } else {
                mimeType
            }
            val script = "(function(){try{fetch(" + jsQuote(url) +
                ").then(function(r){return r.blob()}).then(function(b){var fr=new FileReader();" +
                "fr.onload=function(){try{var parts=String(fr.result).split(',');window.MSPBridge.saveBlobBase64(" +
                jsQuote(fileName) + "," + jsQuote(effectiveMime) +
                ",parts[1]||'');}catch(e){}};fr.readAsDataURL(b);}).catch(function(){});}catch(e){}})()"
            runOnUi { tabs[tabIndex].webView?.evaluateJavascript(script, null) }
            return
        }

        if (url.startsWith("http")) {
            try {
                val fileName = guessFileName(contentDisposition, mimeType)
                val req = DownloadManager.Request(Uri.parse(url))
                    .setNotificationVisibility(DownloadManager.Request.VISIBILITY_VISIBLE_NOTIFY_COMPLETED)
                try {
                    req.setDestinationInExternalPublicDir(Environment.DIRECTORY_DOWNLOADS, fileName)
                } catch (_: Exception) {
                    req.setDestinationInExternalFilesDir(this, Environment.DIRECTORY_DOWNLOADS, fileName)
                }
                val dm = getSystemService(DOWNLOAD_SERVICE) as DownloadManager
                dm.enqueue(req)
                toast("Downloading: $fileName")
            } catch (_: Exception) {
                toast("Download failed")
            }
        }
    }

    private fun guessFileName(contentDisposition: String, mimeType: String): String {
        val m = Regex("filename\\*?=\"?([^\";]+)\"?").find(contentDisposition)
        val raw = m?.groupValues?.getOrNull(1)?.trim().orEmpty()
        val base = raw.ifBlank { "instagram_pro_${System.currentTimeMillis()}" }
        if (base.contains('.')) return base
        val lower = mimeType.lowercase(Locale.ROOT)
        val ext = when {
            lower.contains("xlsx") || lower.contains("spreadsheet") -> ".xlsx"
            lower.contains("pdf") -> ".pdf"
            lower.contains("jpeg") -> ".jpg"
            lower.contains("png") -> ".png"
            lower.isBlank() -> ".xlsx"
            else -> ".bin"
        }
        return base + ext
    }

    private fun applyFpToTab(tabIndex: Int, fp: JSONObject?, updateEngineUa: Boolean = true) {
        val ua = fp?.optString("ua")?.takeIf { it.isNotBlank() } ?: return
        val isDesk = fp.optBoolean("isDesktop", false) || fp.optBoolean("desktopMode", false)
        val osFamily = fp.optString("osFamily", if (isDesk) "Windows" else "Android")
        val isIos = osFamily.equals("iOS", ignoreCase = true)
        val chPlatform = fp.optString("chPlatform", if (isDesk) "Windows" else if (isIos) "iOS" else "Android")
            .ifBlank { if (isDesk) "Windows" else if (isIos) "iOS" else "Android" }
        val chPlatformVer = fp.optString("chPlatformVer", if (isDesk) "15.0.0" else if (isIos) "18.3" else "14.0.0")
        val arch = fp.optString("arch", if (isDesk) "x86" else if (isIos) "" else "arm")
        val bitness = fp.optInt("bitness", 64).let { if (it == 32 || it == 64) it else 64 }
        val model = if (isDesk) "" else if (isIos) "iPhone" else fp.optString("model", "")
        val browserBrand = fp.optString("browserBrand", if (isIos) "Safari" else "Google Chrome")
            .ifBlank { if (isIos) "Safari" else "Google Chrome" }
        val defaultMaj = if (isIos) "18" else "145"
        val browserMajor = fp.optString(
            "browserMajor",
            fp.optInt("chromeMajor", 145).takeIf { it > 0 }?.toString() ?: defaultMaj
        )
        val chMajorInt = fp.optInt("chromeMajor", 0)
        val chMajor = if (chMajorInt > 0) chMajorInt.toString() else browserMajor
        val chFull = fp.optString("chromeVersion", "$chMajor.0.0.0").ifBlank { "$chMajor.0.0.0" }
        val fpJsonLit = fp.toString()

        runOnUi {
            val tab = tabs[tabIndex]
            val wv = tab.webView
            if (tab.alive && wv != null) {
                if (updateEngineUa) {
                    wv.settings.apply {
                        userAgentString = ua
                        useWideViewPort = true
                        loadWithOverviewMode = true
                        if (isDesk) {
                            wv.setInitialScale(0)
                        }
                        val hasUaData = fp.optBoolean("hasUaData", !isIos)
                        try {
                            if (hasUaData && WebViewFeature.isFeatureSupported(WebViewFeature.USER_AGENT_METADATA)) {
                                val brands = ArrayList<UserAgentMetadata.BrandVersion>(3)
                                brands.add(
                                    UserAgentMetadata.BrandVersion.Builder()
                                        .setBrand("Not(A:Brand")
                                        .setMajorVersion("24")
                                        .setFullVersion("24.0.0.0")
                                        .build()
                                )
                                if (!isIos || browserBrand.contains("Chrome", ignoreCase = true)) {
                                    brands.add(
                                        UserAgentMetadata.BrandVersion.Builder()
                                            .setBrand("Chromium")
                                            .setMajorVersion(chMajor)
                                            .setFullVersion(chFull)
                                            .build()
                                    )
                                }
                                brands.add(
                                    UserAgentMetadata.BrandVersion.Builder()
                                        .setBrand(browserBrand)
                                        .setMajorVersion(browserMajor)
                                        .setFullVersion(chFull)
                                        .build()
                                )
                                val meta = UserAgentMetadata.Builder()
                                    .setBrandVersionList(brands)
                                    .setFullVersion(chFull)
                                    .setPlatform(chPlatform)
                                    .setPlatformVersion(chPlatformVer)
                                    .setArchitecture(arch)
                                    .setModel(model)
                                    .setMobile(!isDesk)
                                    .setBitness(bitness)
                                    .setWow64(false)
                                    .build()
                                WebSettingsCompat.setUserAgentMetadata(this, meta)
                            }
                        } catch (_: Exception) {
                        }
                    }
                }
                try {
                    val syncJs = "(function(){try{var p=$fpJsonLit;if(p&&p.ua){try{sessionStorage.setItem('__msp_active_fp',JSON.stringify(p));}catch(e){}window.dispatchEvent(new CustomEvent('__msp_fp_sync',{detail:p}));}}catch(e){}})()"
                    wv.evaluateJavascript(syncJs, null)
                } catch (_: Exception) {
                }
            }
        }
    }

    private fun genProfileAsync(
        tabIndex: Int,
        forceDesktop: Boolean? = null,
        forcePool: String? = null,
        forceBrowser: String? = null,
        forceLang: String? = null,
        liveGeoOverride: JSONObject? = null,
        cb: (JSONObject?) -> Unit
    ) {
        val snap = withState(save = false) { st ->
            val useDesk = forceDesktop ?: st.optBoolean("desktopMode", false)
            val usePool = normalizeDevicePool(forcePool ?: st.optString("devicePool", "mix"))
            val useBrowser = normalizeBrowserType(forceBrowser ?: st.optString("browserType", "mix"))
            val useLang = normalizeSelectedLang(forceLang ?: st.optString("selectedLang", "en"))
            val senderOn = st.optBoolean("webSenderEnabled", true)
            val prev = tabs[tabIndex].fp ?: st.optJSONObject("deviceProfile")
            val exModel = prev?.optString("rawModel", "")?.ifBlank { prev.optString("model", "") }.orEmpty()
            listOf(
                useDesk,
                usePool,
                useBrowser,
                useLang,
                senderOn,
                prev?.optString("ua", "").orEmpty(),
                exModel,
                prev?.optString("countryCode", "").orEmpty()
            )
        }
        val useDesktop = snap[0] as Boolean
        val usePool = snap[1] as String
        val useBrowser = snap[2] as String
        val useLang = snap[3] as String
        val senderOn = snap[4] as Boolean
        val excludeUa = snap[5] as String
        val excludeModel = snap[6] as String
        val excludeCountry = snap[7] as String
        val activeGeo = liveGeoOverride ?: cachedIpGeo
        val geoLit = activeGeo?.toString() ?: "null"
        main.post {
            val wv = tabs[tabIndex].webView
            if (isFinishing || isDestroyed || !tabs[tabIndex].alive || wv == null) {
                cb(applyIpGeoToProfile(buildFallbackFp(useDesktop, usePool, useBrowser, useLang), activeGeo, lastLiveGeoCc))
                return@post
            }
            val fpDataSrc = assetSrc("ext/fp_data.js")
            val optsObj = JSONObject().apply {
                put("multiLang", useLang != "en")
                put("selectedLang", useLang)
                put("browserType", useBrowser)
                put("desktopMode", useDesktop)
                put("devicePool", usePool)
                put("webSenderEnabled", senderOn)
                if (realChromeMajor in 100..150) put("realChromeMajor", realChromeMajor)
                if (realChromeVersion.isNotBlank()) put("realChromeVersion", realChromeVersion)
                if (excludeUa.isNotBlank()) put("excludeUa", excludeUa)
                if (excludeModel.isNotBlank()) put("excludeModel", excludeModel)
                if (excludeCountry.isNotBlank()) put("excludeCountry", excludeCountry)
            }
            val script = "(function(){try{if(!window.MSP_FP_DATA){" + fpDataSrc + "}\n" +
                "if(!window.MSP_FP_DATA)return null;" +
                "var opts=" + optsObj.toString() + ";opts.ipGeo=" + geoLit + ";" +
                "return JSON.stringify(window.MSP_FP_DATA.pickDeviceSignature(opts));}catch(e){return null}})()"
            wv.evaluateJavascript(script) { raw ->
                val unwrapped = evalUnwrap(raw)
                val parsed = if (unwrapped.isNotBlank()) {
                    try {
                        JSONObject(unwrapped)
                    } catch (_: Exception) {
                        null
                    }
                } else {
                    null
                }
                cb(parsed ?: applyIpGeoToProfile(buildFallbackFp(useDesktop, usePool, useBrowser, useLang), activeGeo, lastLiveGeoCc))
            }
        }
    }

    private fun runOnUi(timeoutMs: Long = 2000L, block: () -> Unit) {
        if (Looper.myLooper() == Looper.getMainLooper()) {
            block()
            return
        }
        val latch = CountDownLatch(1)
        main.post {
            try {
                if (!isFinishing && !isDestroyed) block()
            } finally {
                latch.countDown()
            }
        }
        try {
            latch.await(timeoutMs, TimeUnit.MILLISECONDS)
        } catch (_: InterruptedException) {
        }
    }

    private fun formatRurCookieValue(rawVal: String): String {
        var v = rawVal.trim()
        if (v.length >= 2 && v.startsWith("\"") && v.endsWith("\"")) {
            v = v.substring(1, v.length - 1)
        }
        v = v
            .replace("%5C054", "\\054", ignoreCase = true)
            .replace("%2C", ",", ignoreCase = true)
            .replace("%3A", ":", ignoreCase = true)
            .replace("\\\\054", "\\054")
            .replace(",", "\\054")
        return if (v.isBlank()) "" else "\"$v\""
    }

    private fun fullCookieString(tabIndex: Int = activeTabIndex): String {
        val cm = getCookieManagerForTab(tabIndex)
        cm.flush()
        val hosts = listOf(
            "https://accountscenter.instagram.com",
            "https://instagram.com",
            "https://www.instagram.com",
            "https://m.instagram.com",
            "https://i.instagram.com"
        )
        val map = LinkedHashMap<String, String>()
        for (h in hosts) {
            val raw = cm.getCookie(h) ?: continue
            for (part in raw.split(";")) {
                val eq = part.indexOf('=')
                if (eq <= 0) continue
                val k = part.substring(0, eq).trim()
                val v = part.substring(eq + 1).trim()
                if (k.isNotEmpty() && v.isNotEmpty() && v != "\"\"") {
                    map[k] = if (k == "rur") formatRurCookieValue(v) else v
                }
            }
        }
        val priorityOrder = listOf("datr", "ig_did", "wd", "dpr", "mid", "ds_user_id", "sessionid", "rur", "csrftoken")
        val ordered = ArrayList<String>(map.size)
        for (k in priorityOrder) {
            val v = map[k]
            if (!v.isNullOrBlank()) ordered.add("$k=$v")
        }
        for ((k, v) in map) {
            if (k !in priorityOrder && k != "ig_lang" && v.isNotBlank()) {
                ordered.add("$k=$v")
            }
        }
        return ordered.joinToString("; ")
    }

    inner class Bridge(private val tabIndex: Int) {
        @JavascriptInterface
        fun getActiveFpJson(): String {
            val tab = tabs[tabIndex]
            val fp = tab.pendingFp ?: tab.fp ?: withState(save = false) { it.optJSONObject("deviceProfile") }
            return fp?.toString() ?: ""
        }

        @JavascriptInterface
        fun getIpGeoJson(): String {
            return cachedIpGeo?.toString() ?: ""
        }

        @JavascriptInterface
        fun getRealChromeInfo(): String {
            return JSONObject().apply {
                put("major", realChromeMajor)
                put("version", realChromeVersion)
            }.toString()
        }

        @JavascriptInterface
        fun isWebSenderEnabled(): Boolean {
            return withState(save = false) { it.optBoolean("webSenderEnabled", true) }
        }

        @JavascriptInterface
        fun reportWebRequest(statusCode: Int, path: String) {
            val label = when {
                statusCode in 200..299 -> "$statusCode OK"
                statusCode == 102 -> "Sending"
                statusCode == 429 -> "429 Limit"
                statusCode in 400..499 -> "$statusCode Block"
                statusCode >= 500 -> "$statusCode Err"
                statusCode == 0 -> "Net Err"
                else -> "HTTP $statusCode"
            }
            lastWebReqStatus = label
            lastWebReqAt = System.currentTimeMillis()
            if (statusCode != 102) {
                main.post { refreshUi() }
            }
        }

        @JavascriptInterface
        fun storageGet(key: String): String {
            if (key != "meta_shop_pro_v8") return ""
            return withState(save = false) { it.toString() }
        }

        @JavascriptInterface
        fun storageSet(key: String, value: String): String {
            if (key != "meta_shop_pro_v8") return "ignored"
            synchronized(stateLock) {
                try {
                    val parsed = JSONObject(value)
                    val curBrowser = normalizeBrowserType(state.optString("browserType", "mix"))
                    val curLang = normalizeSelectedLang(state.optString("selectedLang", "en"))
                    val nextBrowser = if (parsed.has("browserType")) normalizeBrowserType(parsed.optString("browserType", curBrowser)) else curBrowser
                    val nextLang = if (parsed.has("selectedLang")) normalizeSelectedLang(parsed.optString("selectedLang", curLang)) else curLang
                    parsed.put("browserType", nextBrowser)
                    parsed.put("selectedLang", nextLang)
                    parsed.put("multiLang", nextLang != "en")
                    val oldProxy = state.optJSONObject("proxy")
                    if (oldProxy != null) {
                        parsed.put("proxy", oldProxy)
                    }
                    if (state.has("autoMailOnRegistered")) {
                        parsed.put("autoMailOnRegistered", state.optBoolean("autoMailOnRegistered", true))
                    }
                    if (state.has("autoNameEnabled")) {
                        parsed.put("autoNameEnabled", state.optBoolean("autoNameEnabled", true))
                    }
                    if (!parsed.has("cookieLoginDsUid") && state.has("cookieLoginDsUid")) {
                        parsed.put("cookieLoginDsUid", state.optString("cookieLoginDsUid", ""))
                    }
                    val oldTab2Profile = state.optJSONObject("deviceProfileTab2")
                    if (oldTab2Profile != null && !parsed.has("deviceProfileTab2")) {
                        parsed.put("deviceProfileTab2", oldTab2Profile)
                    }
                    val oldSheet = state.optJSONArray("sheetLines")
                    val newSheet = parsed.optJSONArray("sheetLines")
                    val status = parsed.optString("statusMsg", "")
                    if (oldSheet != null && oldSheet.length() > 0 && (newSheet == null || newSheet.length() == 0) && status != "Sheet cleared") {
                        parsed.put("sheetLines", oldSheet)
                    }
                    state = parsed
                } catch (_: Exception) {
                }
                persistState()
            }
            main.post {
                updateBottomButtonsUi()
                refreshUi()
            }
            return "ok"
        }

        @JavascriptInterface
        fun assetDataUrl(path: String): String {
            val clean = path.trimStart('/')
            val bytes = assetBytes("ext/$clean") ?: assetBytes(clean)
            if (bytes != null) {
                return "data:image/png;base64," + Base64.encodeToString(bytes, Base64.NO_WRAP)
            }
            return ""
        }

        @JavascriptInterface
        fun saveBlobBase64(name: String, mimeType: String, b64: String): String {
            return try {
                val decoded = Base64.decode(b64, Base64.DEFAULT)
                if (decoded == null || decoded.isEmpty()) return "empty"
                val savedName = saveFile(decoded, name, mimeType)
                downloadsCount++
                lastSavedName = savedName
                main.post {
                    if (::dlButton.isInitialized) {
                        dlButton.text = "⬇ $downloadsCount"
                    }
                    toast("Saved: $savedName")
                }
                "ok:$savedName"
            } catch (e: Exception) {
                "error:${e.message}"
            }
        }

        @JavascriptInterface
        fun bgMessage(type: String, msgJson: String, extraJson: String): String {
            val msg = try {
                if (msgJson.isBlank()) JSONObject() else JSONObject(msgJson)
            } catch (_: Exception) {
                JSONObject()
            }
            val extra = try {
                if (extraJson.isBlank()) JSONObject() else JSONObject(extraJson)
            } catch (_: Exception) {
                JSONObject()
            }
            return handleBgMessage(tabIndex, type, msg, extra)
        }
    }

    private fun handleBgMessage(tabIndex: Int, type: String, msg: JSONObject, extra: JSONObject): String {
        return try {
            when (type) {
                "ROTATE_DEVICE_FP" -> {
                    val (curDesk, curPool, curBrowser, curLang) = withState(save = false) { st ->
                        Quad(
                            st.optBoolean("desktopMode", false),
                            normalizeDevicePool(st.optString("devicePool", "mix")),
                            normalizeBrowserType(st.optString("browserType", "mix")),
                            normalizeSelectedLang(st.optString("selectedLang", "en"))
                        )
                    }
                    val deskOn = if (msg.has("desktopMode")) msg.optBoolean("desktopMode", curDesk) else curDesk
                    val pool = normalizeDevicePool(msg.optString("devicePool", curPool))
                    val browser = normalizeBrowserType(msg.optString("browserType", curBrowser))
                    val lang = normalizeSelectedLang(msg.optString("selectedLang", curLang))
                    val reload = msg.optBoolean("reload", false)
                    val ua = extra.optString("ua")
                    val prevLive = lastLiveGeoCc
                    val geo = fetchLiveIpGeo(forceRefresh = true)
                    val candidate = if (ua.isNotBlank()) extra else buildFallbackFp(deskOn, pool, browser, lang)
                    if (candidate.optString("webDeviceId").isBlank()) {
                        candidate.put("webDeviceId", UUID.randomUUID().toString().uppercase(Locale.ROOT))
                    }
                    if (candidate.optString("deviceGuid").isBlank()) {
                        candidate.put("deviceGuid", UUID.randomUUID().toString().lowercase(Locale.ROOT))
                    }
                    val enriched = applyIpGeoToProfile(candidate, geo, prevLive) ?: candidate
                    tabs[tabIndex].fp = enriched
                    tabs[tabIndex].pendingFp = enriched
                    val stateKey = if (tabIndex == 0) "deviceProfile" else "deviceProfileTab2"
                    withState {
                        it.put("browserType", browser)
                        it.put("selectedLang", lang)
                        it.put("multiLang", lang != "en")
                        it.put(stateKey, enriched)
                        if (tabIndex == activeTabIndex) it.put("deviceProfile", enriched)
                    }
                    if (reload) {
                        wipeTabStorageAndCookiesAsync(tabIndex, destroyFirst = true) {
                            navigateFreshTab(tabIndex, SIGNUP_URL, recreateInstance = true, navigate = false, openStartPage = true)
                        }
                    } else {
                        applyFpToTab(tabIndex, enriched, updateEngineUa = false)
                        setIgSessionCookies(tabIndex, enriched)
                    }
                    JSONObject().apply {
                        put("ok", true)
                        put("deviceProfile", enriched)
                    }.toString()
                }

                "SET_DESKTOP_MODE" -> {
                    val nextDesk = msg.optBoolean("desktopMode", false)
                    val (pool, browser, lang) = withState(save = false) { st ->
                        Triple(
                            normalizeDevicePool(msg.optString("devicePool", st.optString("devicePool", "mix"))),
                            normalizeBrowserType(msg.optString("browserType", st.optString("browserType", "mix"))),
                            normalizeSelectedLang(msg.optString("selectedLang", st.optString("selectedLang", "en")))
                        )
                    }
                    val prevLive = lastLiveGeoCc
                    val geo = fetchLiveIpGeo(forceRefresh = true)
                    val ua = extra.optString("ua")
                    val candidate = if (ua.isNotBlank()) extra else buildFallbackFp(nextDesk, pool, browser, lang)
                    val enriched = applyIpGeoToProfile(candidate, geo, prevLive) ?: candidate
                    tabs[tabIndex].fp = enriched
                    tabs[tabIndex].pendingFp = enriched
                    val stateKey = if (tabIndex == 0) "deviceProfile" else "deviceProfileTab2"
                    withState {
                        it.put("desktopMode", nextDesk)
                        it.put("devicePool", pool)
                        it.put("browserType", browser)
                        it.put("selectedLang", lang)
                        it.put("multiLang", lang != "en")
                        it.put(stateKey, enriched)
                        it.put("deviceProfile", enriched)
                    }
                    wipeTabStorageAndCookiesAsync(tabIndex, destroyFirst = true) {
                        navigateFreshTab(tabIndex, SIGNUP_URL, recreateInstance = true, navigate = false, openStartPage = true)
                    }
                    JSONObject().apply {
                        put("ok", true)
                        put("desktopMode", nextDesk)
                        put("devicePool", pool)
                        put("browserType", browser)
                        put("deviceProfile", enriched)
                    }.toString()
                }

                "SET_DEVICE_POOL" -> {
                    val nextPool = normalizeDevicePool(msg.optString("devicePool", "mix"))
                    val nextDesk = msg.optBoolean("desktopMode", false)
                    val (browser, lang) = withState(save = false) { st ->
                        normalizeBrowserType(msg.optString("browserType", st.optString("browserType", "mix"))) to
                            normalizeSelectedLang(msg.optString("selectedLang", st.optString("selectedLang", "en")))
                    }
                    val prevLive = lastLiveGeoCc
                    val geo = fetchLiveIpGeo(forceRefresh = true)
                    val ua = extra.optString("ua")
                    val candidate = if (ua.isNotBlank()) extra else buildFallbackFp(nextDesk, nextPool, browser, lang)
                    val enriched = applyIpGeoToProfile(candidate, geo, prevLive) ?: candidate
                    tabs[tabIndex].fp = enriched
                    tabs[tabIndex].pendingFp = enriched
                    val stateKey = if (tabIndex == 0) "deviceProfile" else "deviceProfileTab2"
                    withState {
                        it.put("devicePool", nextPool)
                        it.put("desktopMode", nextDesk)
                        it.put("browserType", browser)
                        it.put("selectedLang", lang)
                        it.put("multiLang", lang != "en")
                        it.put(stateKey, enriched)
                        it.put("deviceProfile", enriched)
                    }
                    wipeTabStorageAndCookiesAsync(tabIndex, destroyFirst = true) {
                        navigateFreshTab(tabIndex, SIGNUP_URL, recreateInstance = true, navigate = false, openStartPage = true)
                    }
                    JSONObject().apply {
                        put("ok", true)
                        put("devicePool", nextPool)
                        put("desktopMode", nextDesk)
                        put("browserType", browser)
                        put("deviceProfile", enriched)
                    }.toString()
                }

                "SET_BROWSER_TYPE" -> {
                    val nextBrowser = normalizeBrowserType(msg.optString("browserType", "mix"))
                    val (curDesk, curPool, curLang) = withState(save = false) { st ->
                        Triple(
                            st.optBoolean("desktopMode", false),
                            normalizeDevicePool(st.optString("devicePool", "mix")),
                            normalizeSelectedLang(st.optString("selectedLang", "en"))
                        )
                    }
                    val prevLive = lastLiveGeoCc
                    val geo = fetchLiveIpGeo(forceRefresh = true)
                    val ua = extra.optString("ua")
                    val candidate = if (ua.isNotBlank()) extra else buildFallbackFp(curDesk, curPool, nextBrowser, curLang)
                    val enriched = applyIpGeoToProfile(candidate, geo, prevLive) ?: candidate
                    tabs[tabIndex].fp = enriched
                    tabs[tabIndex].pendingFp = enriched
                    val stateKey = if (tabIndex == 0) "deviceProfile" else "deviceProfileTab2"
                    withState {
                        it.put("browserType", nextBrowser)
                        it.put(stateKey, enriched)
                        it.put("deviceProfile", enriched)
                    }
                    wipeTabStorageAndCookiesAsync(tabIndex, destroyFirst = true) {
                        navigateFreshTab(tabIndex, SIGNUP_URL, recreateInstance = true, navigate = false, openStartPage = true)
                    }
                    JSONObject().apply {
                        put("ok", true)
                        put("browserType", nextBrowser)
                        put("deviceProfile", enriched)
                    }.toString()
                }

                "SET_WEB_SENDER" -> {
                    val enabled = msg.optBoolean("webSenderEnabled", true)
                    val updatedFp = withState { st ->
                        st.put("webSenderEnabled", enabled)
                        val curFp = tabs[tabIndex].fp ?: st.optJSONObject("deviceProfile")
                        if (curFp != null) {
                            curFp.put("webSenderEnabled", enabled)
                            tabs[tabIndex].fp = curFp
                            st.put("deviceProfile", curFp)
                        }
                        curFp
                    }
                    if (updatedFp != null) {
                        tabs[tabIndex].pendingFp = updatedFp
                        applyFpToTab(tabIndex, updatedFp, updateEngineUa = false)
                    }
                    main.post { refreshUi() }
                    JSONObject().apply {
                        put("ok", true)
                        put("webSenderEnabled", enabled)
                    }.toString()
                }

                "GET_PROFILES_COUNT" -> {
                    val customArr = withState(save = false) { it.optJSONArray("customProfiles") } ?: JSONArray()
                    val customCount = customArr.length()
                    val folderCount = folderPhotos().size
                    JSONObject().apply {
                        put("ok", true)
                        put("count", customCount + folderCount)
                        put("folderCount", folderCount)
                        put("customCount", customCount)
                    }.toString()
                }

                "PICK_RANDOM_PROFILE_PIC" -> pickRandomPhoto().toString()

                "GET_FULL_COOKIES" -> {
                    val cookies = fullCookieString(tabIndex)
                    JSONObject().apply {
                        put("ok", true)
                        put("cookieString", cookies)
                    }.toString()
                }

                "NOTIFY_ACCOUNT_SAVED" -> {
                    val email = msg.optString("email", "")
                    val user = msg.optString("user", "")
                    main.post {
                        updateBottomButtonsUi()
                        refreshUi()
                        val label = user.ifBlank { email }.ifBlank { "Account" }
                        toast("✅ Saved $label (Mail + Cookie)")
                    }
                    JSONObject().apply { put("ok", true) }.toString()
                }

                "CLEAR_IG_AND_NEXT" -> {
                    val openStart = msg.optBoolean("openStartPage", true)
                    val redirectUrl = msg.optString("redirectUrl").ifBlank { SIGNUP_URL }
                    val navigate = msg.optBoolean("navigate", !openStart)
                    rotateAndReloadTab(
                        tabIndex = tabIndex,
                        navigate = navigate,
                        redirectUrl = redirectUrl,
                        openStartPage = openStart
                    )
                    JSONObject().apply { put("ok", true) }.toString()
                }

                "OPEN_IG_LOGIN" -> {
                    navigateFreshTab(tabIndex, LOGIN_URL, recreateInstance = false, navigate = true, openStartPage = false)
                    JSONObject().apply { put("ok", true) }.toString()
                }

                "CREATE_TEMP_EMAIL" -> {
                    val prefix = extra.optString("prefix").ifBlank {
                        "mail" + System.currentTimeMillis().toString(36)
                    }
                    val email = createVerifiedTempEmail(prefix)
                    if (email.isNotEmpty()) {
                        JSONObject().apply {
                            put("ok", true)
                            put("email", email)
                            put("domain", email.substringAfterLast('@', ""))
                        }.toString()
                    } else {
                        JSONObject().apply {
                            put("ok", false)
                            put("error", "Failed to create TempMail.Plus inbox")
                        }.toString()
                    }
                }

                "FETCH_TEMP_MAIL_CODE" -> {
                    val email = msg.optString("email")
                    fetchTempMailCode(email).toString()
                }

                else -> JSONObject().apply {
                    put("ok", false)
                    put("error", "Unknown message: $type")
                }.toString()
            }
        } catch (e: Exception) {
            JSONObject().apply {
                put("ok", false)
                put("error", e.message ?: "err")
            }.toString()
        }
    }

    private fun folderPhotos(): List<String> {
        val out = ArrayList<String>()
        try {
            val list = assets.list("profiles") ?: return out
            for (name in list) {
                val low = name.lowercase(Locale.ROOT)
                if (low.endsWith(".jpg") || low.endsWith(".jpeg") || low.endsWith(".png") || low.endsWith(".webp")) {
                    out.add(name)
                }
            }
        } catch (_: Exception) {
        }
        return out
    }

    private fun pickRandomPhoto(): JSONObject {
        val customArr = withState(save = false) { it.optJSONArray("customProfiles") } ?: JSONArray()
        val folderList = folderPhotos()
        val total = customArr.length() + folderList.size
        if (total == 0) {
            return JSONObject().apply {
                put("ok", false)
                put("error", "No photos in profiles/ folder")
            }
        }
        val idx = rnd.nextInt(total)
        if (idx < customArr.length()) {
            val item = customArr.optJSONObject(idx)
            val b64 = item?.optString("b64").orEmpty()
            if (b64.isNotBlank()) {
                return JSONObject().apply {
                    put("ok", true)
                    put("name", "avatar_${System.currentTimeMillis()}_${rnd.nextInt(999)}.jpg")
                    put("type", item?.optString("type", "image/jpeg") ?: "image/jpeg")
                    put("b64", b64)
                    put("poolSize", total)
                }
            }
        }
        if (folderList.isNotEmpty()) {
            val file = folderList[rnd.nextInt(folderList.size)]
            val bytes = assetBytes("profiles/$file")
                ?: return JSONObject().apply {
                    put("ok", false)
                    put("error", "Could not read profiles/$file")
                }
            val ext = file.substringAfterLast('.', "jpg").lowercase(Locale.ROOT)
            val mime = when (ext) {
                "png" -> "image/png"
                "webp" -> "image/webp"
                else -> "image/jpeg"
            }
            return JSONObject().apply {
                put("ok", true)
                put("name", file)
                put("type", mime)
                put("b64", Base64.encodeToString(bytes, Base64.NO_WRAP))
                put("poolSize", total)
            }
        }
        return JSONObject().apply {
            put("ok", false)
            put("error", "No photos in profiles/ folder")
        }
    }

    private fun httpGetJson(urlStr: String): JSONObject? {
        var conn: HttpURLConnection? = null
        return try {
            conn = (URL(urlStr).openConnection() as HttpURLConnection).apply {
                requestMethod = "GET"
                connectTimeout = 15000
                readTimeout = 15000
                setRequestProperty("Accept", "application/json, text/javascript, */*; q=0.01")
                setRequestProperty("X-Requested-With", "XMLHttpRequest")
            }
            val code = conn.responseCode
            if (code in 200..299) {
                val body = conn.inputStream.use { String(it.readBytes(), Charsets.UTF_8) }
                JSONObject(body)
            } else {
                null
            }
        } catch (_: Exception) {
            null
        } finally {
            try {
                conn?.disconnect()
            } catch (_: Exception) {
            }
        }
    }

    private fun createVerifiedTempEmail(prefix: String): String {
        val start = rnd.nextInt(TEMP_DOMAINS.size)
        for (i in TEMP_DOMAINS.indices) {
            val domain = TEMP_DOMAINS[(start + i) % TEMP_DOMAINS.size]
            val candidate = "$prefix@$domain"
            val enc = URLEncoder.encode(candidate, "UTF-8")
            val res = httpGetJson("https://tempmail.plus/api/mails?email=$enc&limit=20&epin=") ?: continue
            val ok = res.optBoolean("result", false) || res.has("mail_list") || res.optInt("count", -1) >= 0
            if (ok) return candidate
        }
        return ""
    }

    private fun fetchTempMailCode(email: String): JSONObject {
        if (email.isBlank()) {
            return JSONObject().apply {
                put("ok", false)
                put("found", false)
                put("error", "Empty email")
            }
        }
        val encEmail = URLEncoder.encode(email, "UTF-8")
        val listRes = httpGetJson("https://tempmail.plus/api/mails?email=$encEmail&limit=20&epin=")
            ?: return JSONObject().apply {
                put("ok", false)
                put("found", false)
                put("error", "HTTP/network error")
            }
        val arr = listRes.optJSONArray("mail_list") ?: JSONArray()
        if (arr.length() == 0) {
            return JSONObject().apply {
                put("ok", true)
                put("found", false)
                put("count", 0)
            }
        }
        val mails = ArrayList<JSONObject>(arr.length())
        for (i in 0 until arr.length()) {
            arr.optJSONObject(i)?.let { mails.add(it) }
        }
        val igHint = Regex("instagram|meta|facebook|confirm|code", RegexOption.IGNORE_CASE)
        val prioritized = mails
            .sortedByDescending { it.optLong("mail_id", 0L) }
            .sortedByDescending { m ->
                val hintStr = "${m.optString("from_name")} ${m.optString("from_mail")} ${m.optString("subject")}"
                if (igHint.containsMatchIn(hintStr)) 1 else 0
            }
            .take(5)

        for (m in prioritized) {
            val mailId = m.optLong("mail_id", 0L)
            val subj = m.optString("subject")
            val subjCode = extractOtp(subj, "", "")
            if (subjCode.isNotEmpty()) {
                return JSONObject().apply {
                    put("ok", true)
                    put("found", true)
                    put("code", subjCode)
                    put("mailId", mailId)
                    put("subject", subj)
                }
            }
            val detail = httpGetJson(
                "https://tempmail.plus/api/mails/${URLEncoder.encode(mailId.toString(), "UTF-8")}?email=$encEmail&epin="
            ) ?: continue
            val dSubj = detail.optString("subject").ifBlank { subj }
            val dText = detail.optString("text")
            val dHtml = detail.optString("html")
            val fullCode = extractOtp(dSubj, dText, dHtml)
            if (fullCode.isNotEmpty()) {
                return JSONObject().apply {
                    put("ok", true)
                    put("found", true)
                    put("code", fullCode)
                    put("mailId", mailId)
                    put("subject", dSubj)
                }
            }
        }
        return JSONObject().apply {
            put("ok", true)
            put("found", false)
            put("count", arr.length())
        }
    }

    private fun stripHtmlForOtp(html: String): String {
        var s = Regex("<style[\\s\\S]*?</style>", RegexOption.IGNORE_CASE).replace(html, " ")
        s = Regex("<script[\\s\\S]*?</script>", RegexOption.IGNORE_CASE).replace(s, " ")
        s = Regex("<[^>]+>").replace(s, " ")
        s = Regex("&nbsp;", RegexOption.IGNORE_CASE).replace(s, " ")
        s = Regex("&amp;", RegexOption.IGNORE_CASE).replace(s, "&")
        s = Regex("&#\\d+;").replace(s, " ")
        return Regex("\\s+").replace(s, " ").trim()
    }

    private fun extractOtp(subject: String, text: String, html: String): String {
        val candidates = listOf(subject, text, stripHtmlForOtp(html))
        for (src in candidates) {
            if (src.isBlank()) continue
            for (rx in OTP_CTX) {
                val g = rx.find(src)?.groupValues?.getOrNull(1)
                if (!g.isNullOrEmpty()) return g
            }
        }
        for (src in candidates) {
            if (src.isBlank()) continue
            val noHex = HEX6.replace(src, " ")
            val g = STANDALONE6.find(noHex)?.groupValues?.getOrNull(1)
            if (!g.isNullOrEmpty()) return g
        }
        return ""
    }

    private fun saveFile(bytes: ByteArray, fileName: String, mimeType: String): String {
        if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.Q) {
            val values = ContentValues().apply {
                put(MediaStore.MediaColumns.DISPLAY_NAME, fileName)
                put(MediaStore.MediaColumns.MIME_TYPE, mimeType)
                put(MediaStore.MediaColumns.IS_PENDING, 1)
            }
            val uri = contentResolver.insert(MediaStore.Downloads.EXTERNAL_CONTENT_URI, values)
                ?: throw IllegalStateException("MediaStore insert failed for $fileName")
            try {
                val out = contentResolver.openOutputStream(uri)
                    ?: throw IllegalStateException("Downloads/$fileName write failed")
                out.use { it.write(bytes) }
                values.clear()
                values.put(MediaStore.MediaColumns.IS_PENDING, 0)
                contentResolver.update(uri, values, null, null)
                return "Downloads/$fileName"
            } catch (e: Exception) {
                try {
                    contentResolver.delete(uri, null, null)
                } catch (_: Exception) {
                }
                throw e
            }
        } else {
            return try {
                @Suppress("DEPRECATION")
                val dir = Environment.getExternalStoragePublicDirectory(Environment.DIRECTORY_DOWNLOADS)
                dir.mkdirs()
                val f = File(dir, fileName)
                FileOutputStream(f).use { it.write(bytes) }
                f.absolutePath
            } catch (_: Exception) {
                val appDir = getExternalFilesDir(Environment.DIRECTORY_DOWNLOADS) ?: filesDir
                appDir.mkdirs()
                val f = File(appDir, fileName)
                FileOutputStream(f).use { it.write(bytes) }
                f.absolutePath
            }
        }
    }

    private fun formatFpBadgeShort(fp: JSONObject?): String {
        if (fp == null) return "FP: ready"
        val isDeskFp = fp.optBoolean("isDesktop", false)
        val isIosFp = fp.optString("osFamily").equals("iOS", ignoreCase = true)
        val isFf = fp.optString("browserBrand").equals("Firefox", ignoreCase = true) ||
            fp.optString("ua").contains("Firefox/", ignoreCase = true) ||
            fp.optString("ua").contains("FxiOS/", ignoreCase = true)
        val brTag = if (isFf) "FF" else "CR"
        val devTag = if (isDeskFp) {
            fp.optString("osFamily", "Desktop")
        } else if (isIosFp) {
            fp.optString("rawModel", "").ifBlank { "iPhone" }
        } else {
            val b = fp.optString("brand", "").trim()
            val m = fp.optString("model", "").trim()
            if (b.isNotBlank() && !m.startsWith(b, ignoreCase = true)) "$b $m" else m
        }
        val cc = fp.optString("countryCode").takeIf { it.isNotBlank() } ?: cachedIpGeo?.optString("countryCode").orEmpty()
        val ip = fp.optString("ip").takeIf { it.isNotBlank() } ?: cachedIpGeo?.optString("ip").orEmpty()
        val igLang = fp.optString("igLang").ifBlank { "en" }.uppercase(Locale.ROOT)
        val locTag = if (cc.isNotBlank()) "$igLang/$cc" else igLang
        val ipTag = if (ip.isNotBlank()) " · $ip" else ""
        return "$brTag · $devTag · $locTag$ipTag"
    }

    private fun refreshUi() {
        if (!::statusView.isInitialized) return
        updateBottomButtonsUi()
        val p = proxySettings
        val proxyOn = p.enabled && p.isConfigured()
        val proxyTag = if (proxyOn) {
            "● Proxy ON (${p.shortLabel()})"
        } else if (p.isConfigured()) {
            "○ Proxy OFF (${p.shortLabel()})"
        } else {
            "○ Direct IP"
        }
        val fpStr = formatFpBadgeShort(activeTab().fp ?: withState(save = false) { it.optJSONObject("deviceProfile") })
        val statusMsg = withState(save = false) { it.optString("statusMsg", "Ready") }
        statusView.setTextColor(Color.parseColor(if (proxyOn) "#4ADE80" else "#94A3B8"))
        statusView.text = "$proxyTag · $fpStr · $statusMsg"
    }

    private fun toast(msg: String) {
        main.post {
            if (!isFinishing && !isDestroyed) {
                Toast.makeText(this, msg, Toast.LENGTH_SHORT).show()
            }
        }
    }

    private fun jsQuote(s: String): String = JSONObject.quote(s)

    private fun evalUnwrap(raw: String?): String {
        if (raw == null || raw == "null" || raw == "undefined") return ""
        return try {
            val wrapped = "{\"v\":$raw}"
            val v = JSONObject(wrapped).opt("v")
            if (v == null || v === JSONObject.NULL) "" else v.toString()
        } catch (_: Exception) {
            ""
        }
    }
}
