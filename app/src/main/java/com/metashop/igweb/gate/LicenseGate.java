package com.metashop.igweb.gate;

import android.app.Activity;
import android.content.ClipData;
import android.content.ClipboardManager;
import android.content.Context;
import android.graphics.Outline;
import android.graphics.Typeface;
import android.graphics.drawable.GradientDrawable;
import android.graphics.drawable.StateListDrawable;
import android.os.Build;
import android.os.Handler;
import android.os.Looper;
import android.provider.Settings;
import android.util.Base64;
import android.view.Gravity;
import android.view.View;
import android.view.ViewGroup;
import android.view.ViewOutlineProvider;
import android.view.Window;
import android.widget.Button;
import android.widget.FrameLayout;
import android.widget.ImageView;
import android.widget.LinearLayout;
import android.widget.ProgressBar;
import android.widget.ScrollView;
import android.widget.TextView;
import androidx.core.graphics.Insets;
import androidx.core.view.ViewCompat;
import androidx.core.view.WindowCompat;
import androidx.core.view.WindowInsetsCompat;
import androidx.core.view.WindowInsetsControllerCompat;

import android.widget.Toast;

import com.example.R;

import org.json.JSONObject;

import java.io.ByteArrayOutputStream;
import java.io.InputStream;
import java.lang.ref.WeakReference;
import java.net.HttpURLConnection;
import java.net.URL;
import java.nio.charset.StandardCharsets;
import java.security.MessageDigest;
import java.text.SimpleDateFormat;
import java.util.Arrays;
import java.util.Date;
import java.util.Locale;

/**
 * LicenseGate - strict HWID approval lock + force-update gate for Instagram Pro.
 *
 * - Fail-closed: the app stays locked unless the device HWID is found live in
 *   Userkey.txt on GitHub. No approval flag is ever persisted locally.
 * - Force update: while Update.json exists with updateEnabled=true, the whole app
 *   is locked behind an update screen that cannot be dismissed.
 * - Fetch order: GitHub Contents API first, raw.githubusercontent.com fallback
 *   with cache-busting (?t=timestamp) and Cache-Control: no-cache.
 */
public final class LicenseGate implements View.OnClickListener {

    // ------------------------------------------------------------------ config

    private static final String OWNER = "milon77777778-code";
    private static final String REPO  = "IN-SHA-ALLAH";
    private static final String BRANCH = "main";

    private static final String API_USERKEY =
            "https://api.github.com/repos/" + OWNER + "/" + REPO + "/contents/Userkey.txt?ref=" + BRANCH;
    private static final String RAW_USERKEY =
            "https://raw.githubusercontent.com/" + OWNER + "/" + REPO + "/" + BRANCH + "/Userkey.txt";
    private static final String BLOB_USERKEY =
            "https://github.com/" + OWNER + "/" + REPO + "/blob/" + BRANCH + "/Userkey.txt";
    private static final String API_UPDATE =
            "https://api.github.com/repos/" + OWNER + "/" + REPO + "/contents/Update.json?ref=" + BRANCH;
    private static final String RAW_UPDATE =
            "https://raw.githubusercontent.com/" + OWNER + "/" + REPO + "/" + BRANCH + "/Update.json";

    private static final long TICK_MS = 60000L;            // periodic update re-check
    private static final int  LICENSE_EVERY_TICKS = 5;     // license re-verify every 5th tick (5 min)
    private static final long API_BLOCK_MS = 60000L;       // retry api.github.com after 60s
    private static final long RESUME_THROTTLE_MS = 90000L; // avoid re-checking on every photo-picker resume

    // ------------------------------------------------------------------ colors

    private static final int C_BG        = 0xFF070910;
    private static final int C_CARD      = 0xFF0F131F;
    private static final int C_CARD_ST   = 0xFF1F293D;
    private static final int C_INNER     = 0xFF0B0E18;
    private static final int C_INNER_ST  = 0xFF1E293B;
    private static final int C_TEXT2     = 0xFF9DB0D6;
    private static final int C_TEXT3     = 0xFF6E82AC;
    private static final int C_ACCENT    = 0xFF2DD4BF;
    private static final int C_ACCENT_PR = 0xFF1FA392;
    private static final int C_ACCENT_TX = 0xFF062A24;
    private static final int C_OUTLINE   = 0xFF2C3B63;
    private static final int C_BTN_FILL  = 0xFF15203C;
    private static final int C_BTN_FILL_P= 0xFF1D2A4C;
    private static final int C_AMBER     = 0xFFFBBF24;
    private static final int C_RED       = 0xFFF87171;
    private static final int C_DIVIDER   = 0xFF1D2A4A;
    private static final int C_HWID_TX   = 0xFF5EEAD4;
    private static final int C_PILL_BG   = 0xFF18233F;
    private static final int C_CHIP_BG   = 0xFF331C22;
    private static final int C_CHIP_ST   = 0xFF7F1D1D;
    private static final int C_CHIP_TX   = 0xFFFCA5A5;

    // ------------------------------------------------------------------ state

    private static final int LS_CHECKING = 0, LS_DENIED = 1, LS_ERROR = 2;
    private static final int UP_CLEARED = 0, UP_ACTIVE = 1, UP_UNKNOWN = 2;
    private static final int R_ERROR = 0, R_OK = 1, R_MISSING = 2;

    private static final Object LOCK_OBJ = new Object();

    private static WeakReference<Activity> activity;
    private static Handler main;
    private static Runnable periodic;
    private static boolean attached;
    private static volatile boolean inFlight;
    private static volatile boolean verified;      // RAM only - never persisted
    private static volatile boolean updateActive;
    private static volatile int licenseState = LS_CHECKING;
    private static volatile int consecutiveDenials = 0;
    private static volatile long apiBlockedUntil;
    private static volatile long lastCheckAt;
    private static volatile long lastVerifiedAt;
    private static volatile String lastVerifiedHwid = "";
    private static String hwid = "";
    private static UpdateInfo currentUpdate;

    // ui refs
    private static FrameLayout root;
    private static LinearLayout lockPanel, updatePanel;
    private static View dot;
    private static ProgressBar spinner;
    private static TextView statusText, detail, hwidView, footer;
    private static TextView updTitle, updVersion, updMessage, updUpdated;
    private static Button copyBtn, verifyBtn, checkAgainBtn;
    private static long lastBackToast;

    private LicenseGate() {}

    // ================================================================ public API

    /** Called from MainActivity.onCreate right after buildUi(). */
    public static void attach(final Activity a) {
        if (a == null) return;
        if (attached && activity != null && activity.get() == a) return;
        detach();
        activity = new WeakReference<Activity>(a);
        main = new Handler(Looper.getMainLooper());
        if (hwid == null || hwid.length() == 0) hwid = computeHwid(a);
        boolean keepVerified = hwid.equals(lastVerifiedHwid)
                && lastVerifiedAt > 0L
                && (System.currentTimeMillis() - lastVerifiedAt) < 30 * 60000L;
        verified = keepVerified;
        consecutiveDenials = 0;
        updateActive = false;
        currentUpdate = null;
        licenseState = LS_CHECKING;
        buildUi(a);
        attached = true;
        try {
            Window w = a.getWindow();
            if (w != null) {
                WindowCompat.setDecorFitsSystemWindows(w, false);
                WindowInsetsControllerCompat ctrl = WindowCompat.getInsetsController(w, w.getDecorView());
                if (ctrl != null) {
                    ctrl.setAppearanceLightStatusBars(false);
                    ctrl.setAppearanceLightNavigationBars(false);
                }
            }
        } catch (Throwable ignored) {}
        applyUi();
        periodic = new Periodic();
        main.postDelayed(periodic, TICK_MS);
        runCheck(true, !keepVerified);
    }

    /** Called from MainActivity.onResume. */
    public static void onResume(final Activity a) {
        if (!attached) { attach(a); return; }
        if (verified && !updateActive && lastCheckAt > 0L
                && (System.currentTimeMillis() - lastCheckAt) < RESUME_THROTTLE_MS) {
            return;
        }
        runCheck(true, !verified);
    }

    /**
     * Called from MainActivity.onBackPressed.
     * Returns true when the gate consumed the back press (app must stay locked).
     */
    public static boolean onBack(final Activity a) {
        if (!attached) return false;
        if (updateActive) {
            backToast(a, "Update required - the app stays locked until the admin removes the update");
            return true;
        }
        if (!verified) {
            backToast(a, "Device not approved yet - send your HWID to the admin");
            return true;
        }
        return false;
    }

    /** Called from MainActivity.onDestroy. */
    public static void detach() {
        if (main != null) main.removeCallbacksAndMessages(null);
        attached = false;
        verified = false;
        inFlight = false;
        periodic = null;
        activity = null;
        root = null;
        lockPanel = null;
        updatePanel = null;
        dot = null;
        spinner = null;
        statusText = null;
        detail = null;
        hwidView = null;
        footer = null;
        updTitle = null;
        updVersion = null;
        updMessage = null;
        updUpdated = null;
        copyBtn = null;
        verifyBtn = null;
        checkAgainBtn = null;
        currentUpdate = null;
    }

    private static void backToast(final Activity a, final String msg) {
        long now = System.currentTimeMillis();
        if (now - lastBackToast < 2500L) return;
        lastBackToast = now;
        try { Toast.makeText(a, msg, Toast.LENGTH_SHORT).show(); } catch (Throwable ignored) {}
    }

    // ================================================================ HWID

    /** Permanent device HWID: SHA-256(ANDROID_ID + device info) -> XXXX-XXXX-XXXX-XXXX-XXXX */
    static String computeHwid(final Context ctx) {
        String aid = null;
        try {
            aid = Settings.Secure.getString(ctx.getContentResolver(), Settings.Secure.ANDROID_ID);
        } catch (Throwable ignored) {}
        if (aid == null) aid = "";
        String raw = "MetaShopPro.IG|" + safe(Build.MANUFACTURER) + "|" + safe(Build.MODEL)
                + "|" + safe(Build.DEVICE) + "|" + safe(Build.BOARD) + "|" + aid;
        try {
            MessageDigest md = MessageDigest.getInstance("SHA-256");
            byte[] d = md.digest(raw.getBytes(StandardCharsets.UTF_8));
            char[] hex = new char[d.length * 2];
            for (int i = 0; i < d.length; i++) {
                int v = d[i] & 0xFF;
                hex[i * 2] = HEX_CHARS[v >>> 4];
                hex[i * 2 + 1] = HEX_CHARS[v & 0x0F];
            }
            StringBuilder sb = new StringBuilder(24);
            for (int i = 0; i < 20; i++) {
                if (i > 0 && i % 4 == 0) sb.append('-');
                sb.append(hex[i]);
            }
            Arrays.fill(hex, '\0'); // clear temp buffer
            Arrays.fill(d, (byte) 0);
            return sb.toString();
        } catch (Throwable t) {
            return "0000-0000-0000-0000-0000";
        }
    }

    private static final char[] HEX_CHARS = {
            '0','1','2','3','4','5','6','7','8','9','A','B','C','D','E','F'
    };

    private static String safe(String s) { return s == null ? "" : s.trim(); }

    /** Flexible line-by-line / token match of the device HWID against Userkey.txt content. */
    static boolean matchHwid(final String fileText, final String deviceHwid) {
        if (fileText == null || deviceHwid == null || deviceHwid.length() == 0) return false;
        final String targetUpper = deviceHwid.trim().toUpperCase(Locale.ROOT);
        final String targetCompact = targetUpper.replace("-", "");
        final String targetSpaced = targetUpper.replace('-', ' ');
        String[] lines = fileText.split("\\r\\n|\\r|\\n");
        for (int i = 0; i < lines.length; i++) {
            String t = lines[i];
            if (t == null) continue;
            if (t.length() > 0 && t.charAt(0) == '\uFEFF') t = t.substring(1); // strip BOM
            t = t.trim();
            if (t.length() == 0) continue;
            final String low = t.toLowerCase(Locale.ROOT);
            if (low.startsWith("//") || low.startsWith("revoked") || low.startsWith("blocked")
                    || low.startsWith("disabled") || low.startsWith("ban")) {
                continue;
            }
            if (t.equalsIgnoreCase(targetUpper)) return true;
            final String upper = t.toUpperCase(Locale.ROOT);
            if (containsHexToken(upper, targetUpper)) return true;
            if (targetCompact.length() >= 16 && containsHexToken(upper, targetCompact)) return true;
            if (!targetSpaced.equals(targetUpper) && containsHexToken(upper, targetSpaced)) return true;
        }
        return false;
    }

    private static boolean containsHexToken(final String lineUpper, final String tokenUpper) {
        int idx = 0;
        while (idx <= lineUpper.length() - tokenUpper.length()) {
            int hit = lineUpper.indexOf(tokenUpper, idx);
            if (hit < 0) return false;
            boolean leftOk = (hit == 0) || !isHexChar(lineUpper.charAt(hit - 1));
            int end = hit + tokenUpper.length();
            boolean rightOk = (end == lineUpper.length()) || !isHexChar(lineUpper.charAt(end));
            if (leftOk && rightOk) return true;
            idx = hit + 1;
        }
        return false;
    }

    private static boolean isHexChar(final char ch) {
        return (ch >= '0' && ch <= '9') || (ch >= 'A' && ch <= 'F') || (ch >= 'a' && ch <= 'f');
    }

    // ================================================================ networking

    private static final class HttpResult { int code = -1; String body; }
    private static final class Fetch { int status = R_ERROR; String text; }
    private static final class UpdateInfo {
        String version = "", title = "Update Required",
                message = "", updatedAt = "";
    }

    /** Fetch a repo file: Contents API, raw.githubusercontent.com, and live GitHub blob JSON fallback. */
    static Fetch fetchFile(final String apiUrl, final String rawUrl,
                           final String blobUrl, final String requireHwid) {
        final Fetch out = new Fetch();
        boolean haveOk = false;
        String bestText = null;
        boolean sawMissing = false;

        if (apiUrl != null && System.currentTimeMillis() >= apiBlockedUntil) {
            final String apiBust = apiUrl + (apiUrl.indexOf('?') >= 0 ? "&" : "?")
                    + "_cb=" + System.currentTimeMillis();
            final HttpResult r = http(apiBust, "application/vnd.github+json");
            if (r.code == 403 || r.code == 429) {
                apiBlockedUntil = System.currentTimeMillis() + API_BLOCK_MS;
            } else if (r.code == 200) {
                String decoded = decodeContentsApi(r.body);
                if (decoded != null) {
                    if (requireHwid == null || matchHwid(decoded, requireHwid)) {
                        out.status = R_OK;
                        out.text = decoded;
                        return out;
                    }
                    haveOk = true;
                    bestText = decoded;
                }
            } else if (r.code == 404) {
                sawMissing = true;
                if (requireHwid == null) {
                    out.status = R_MISSING;
                    return out;
                }
            }
        }

        final long now = System.currentTimeMillis();
        final String bust = rawUrl + (rawUrl.indexOf('?') >= 0 ? "&" : "?")
                + "t=" + now + "&r=" + System.nanoTime();
        final HttpResult r2 = http(bust, null);
        if (r2.code == 200 && r2.body != null) {
            if (requireHwid == null || matchHwid(r2.body, requireHwid)) {
                out.status = R_OK;
                out.text = r2.body;
                return out;
            }
            haveOk = true;
            bestText = r2.body;
        } else if (r2.code == 404) {
            sawMissing = true;
        }

        // If raw/API returned cached pre-approval text or failed, query GitHub's live blob JSON endpoint
        if (blobUrl != null && (!haveOk || requireHwid != null)) {
            final String blobBust = blobUrl + (blobUrl.indexOf('?') >= 0 ? "&" : "?")
                    + "_cb=" + System.currentTimeMillis();
            final HttpResult r3 = http(blobBust, "application/json");
            if (r3.code == 200 && r3.body != null) {
                final String blobText = decodeBlobJson(r3.body);
                if (blobText != null) {
                    out.status = R_OK;
                    out.text = blobText;
                    return out;
                }
            } else if (r3.code == 404) {
                sawMissing = true;
            }
        }

        if (haveOk) {
            out.status = R_OK;
            out.text = bestText;
            return out;
        }
        if (sawMissing) {
            out.status = R_MISSING;
            return out;
        }
        out.status = R_ERROR;
        return out;
    }

    /** Decode the GitHub web blob JSON payload ({"payload":{"blob":{"rawLines":[...]}}}). */
    private static String decodeBlobJson(final String body) {
        if (body == null) return null;
        final String trimmed = body.trim();
        if (!trimmed.startsWith("{")) return null;
        try {
            final JSONObject rootObj = new JSONObject(trimmed);
            final JSONObject payload = rootObj.optJSONObject("payload");
            final JSONObject blob = payload != null ? payload.optJSONObject("blob") : null;
            if (blob == null) return null;
            final org.json.JSONArray lines = blob.optJSONArray("rawLines");
            if (lines != null) {
                final StringBuilder sb = new StringBuilder();
                for (int i = 0; i < lines.length(); i++) {
                    if (i > 0) sb.append('\n');
                    sb.append(lines.optString(i, ""));
                }
                return sb.toString();
            }
            if (blob.has("rawText") && !blob.isNull("rawText")) {
                return blob.optString("rawText", "");
            }
            return null;
        } catch (Throwable ignored) {
            return null;
        }
    }

    /** Decode the GitHub Contents API envelope ({"content": "<base64>", "encoding": "base64"}). */
    private static String decodeContentsApi(final String body) {
        if (body == null) return null;
        try {
            final JSONObject o = new JSONObject(body);
            final String enc = o.optString("encoding", "");
            final String content = o.optString("content", "");
            if (!"base64".equals(enc) || content.length() == 0) return null;
            final StringBuilder sb = new StringBuilder(content.length());
            for (int i = 0; i < content.length(); i++) {
                final char ch = content.charAt(i);
                if (ch == '\n' || ch == '\r' || ch == ' ' || ch == '\t') continue;
                sb.append(ch);
            }
            final String b64 = sb.toString();
            sb.setLength(0); // clear temp buffer
            final byte[] bin = Base64.decode(b64, Base64.DEFAULT);
            if (bin == null || bin.length == 0) return null;
            final String result = new String(bin, StandardCharsets.UTF_8);
            Arrays.fill(bin, (byte) 0);
            return result;
        } catch (Throwable t) {
            return null;
        }
    }

    private static HttpResult http(final String urlStr, final String acceptHeader) {
        final HttpResult r = new HttpResult();
        HttpURLConnection c = null;
        try {
            final URL u = new URL(urlStr);
            c = (HttpURLConnection) u.openConnection();
            c.setRequestMethod("GET");
            c.setConnectTimeout(10000);
            c.setReadTimeout(15000);
            c.setInstanceFollowRedirects(true);
            c.setUseCaches(false);
            c.setRequestProperty("User-Agent", "InstagramPro/8.4 (Android)");
            c.setRequestProperty("Cache-Control", "no-cache, no-store, max-age=0");
            c.setRequestProperty("Pragma", "no-cache");
            if (acceptHeader != null) c.setRequestProperty("Accept", acceptHeader);
            r.code = c.getResponseCode();
            if (r.code == 200) {
                final InputStream in = c.getInputStream();
                r.body = readStream(in, 4194304);
                try { in.close(); } catch (Throwable ignored) {}
            }
        } catch (Throwable t) {
            r.code = -1;
            r.body = null;
        } finally {
            if (c != null) { try { c.disconnect(); } catch (Throwable ignored) {} }
        }
        return r;
    }

    private static String readStream(final InputStream in, final int cap) throws Exception {
        final ByteArrayOutputStream bos = new ByteArrayOutputStream(4096);
        final byte[] buf = new byte[4096];
        int n, total = 0;
        while ((n = in.read(buf)) > 0) {
            total += n;
            if (total > cap) { Arrays.fill(buf, (byte) 0); bos.reset(); throw new Exception("too large"); }
            bos.write(buf, 0, n);
        }
        final byte[] all = bos.toByteArray();
        final String s = new String(all, StandardCharsets.UTF_8);
        Arrays.fill(buf, (byte) 0);   // clear temp buffers where possible
        Arrays.fill(all, (byte) 0);
        bos.reset();
        return s;
    }

    // ================================================================ check flow

    private static final class CheckTask implements Runnable {
        final boolean withLicense;
        final boolean forceFresh;
        CheckTask(final boolean b, final boolean f) { withLicense = b; forceFresh = f; }
        public void run() {
            int upRes;
            UpdateInfo info = null;
            final Fetch f = fetchFile(forceFresh ? API_UPDATE : null, RAW_UPDATE, null, null);
            if (f.status == R_OK) {
                JSONObject o = null;
                try { o = new JSONObject(f.text); } catch (Throwable ignored) {}
                if (o != null) {
                    if (o.optBoolean("updateEnabled", false)) {
                        final UpdateInfo ui = new UpdateInfo();
                        ui.version = o.optString("version", "");
                        ui.title = o.optString("title", "Update Required");
                        ui.message = o.optString("message",
                                "A new version is available. Please contact the admin to get the latest version.");
                        ui.updatedAt = o.optString("updatedAt", "");
                        info = ui;
                        upRes = UP_ACTIVE;
                    } else {
                        upRes = UP_CLEARED;
                    }
                } else {
                    upRes = UP_UNKNOWN; // malformed json: keep current state
                }
            } else if (f.status == R_MISSING) {
                upRes = UP_CLEARED;    // admin removed Update.json
            } else {
                upRes = UP_UNKNOWN;
            }

            Boolean approved = null;
            boolean fetchOk = false;
            if (withLicense) {
                final Fetch lk = fetchFile(API_USERKEY, RAW_USERKEY, BLOB_USERKEY, hwid);
                if (lk.status == R_OK) {
                    approved = Boolean.valueOf(matchHwid(lk.text, hwid));
                    fetchOk = true;
                } else if (lk.status == R_MISSING) {
                    approved = Boolean.FALSE; // key file removed: nobody is approved
                    fetchOk = true;
                } else {
                    approved = Boolean.FALSE; // offline / error
                    fetchOk = false;
                }
            }
            final int fu = upRes;
            final UpdateInfo fi = info;
            final Boolean fa = approved;
            final boolean ff = fetchOk;
            final Handler h = main;
            if (h != null) {
                h.post(new Runnable() {
                    public void run() {
                        inFlight = false;
                        applyResults(fu, fi, fa, ff);
                    }
                });
            } else {
                inFlight = false;
            }
        }
    }

    private static void runCheck(final boolean withLicense, final boolean forceFresh) {
        if (!attached) return;
        if (activity == null || activity.get() == null) return;
        if (forceFresh) {
            apiBlockedUntil = 0L;
        }
        synchronized (LOCK_OBJ) {
            if (inFlight) return;
            inFlight = true;
        }
        if (withLicense && !verified) licenseState = LS_CHECKING;
        setChecking(withLicense);
        final Thread t = new Thread(new CheckTask(withLicense, forceFresh), "IGP-Gate-Check");
        t.setDaemon(true);
        t.start();
    }

    private static void setChecking(final boolean affectsLicense) {
        final Handler h = main;
        if (h == null) return;
        h.post(new Runnable() {
            public void run() {
                if (!attached || root == null) return;
                if (affectsLicense && !verified) licenseState = LS_CHECKING;
                applyUi();
            }
        });
    }

    private static void applyResults(final int upRes, final UpdateInfo info,
                                     final Boolean approved, final boolean fetchOk) {
        if (!attached) return;
        final Activity a = activity == null ? null : activity.get();
        if (a == null || a.isFinishing()) return;

        if (upRes == UP_ACTIVE) {
            updateActive = true;
            currentUpdate = info;
        } else if (upRes == UP_CLEARED) {
            updateActive = false;
            currentUpdate = null;
        }
        // UP_UNKNOWN: network error -> keep current update state

        if (approved != null) {
            if (approved.booleanValue()) {
                consecutiveDenials = 0;
                lastVerifiedAt = System.currentTimeMillis();
                lastVerifiedHwid = hwid;
                if (!verified) {
                    verified = true;
                    try {
                        Toast.makeText(a, "Access granted - device approved", Toast.LENGTH_LONG).show();
                    } catch (Throwable ignored) {}
                }
            } else if (!fetchOk) {
                // Transient network / rate-limit error: do NOT kick out an already-verified session
                if (!verified) {
                    licenseState = LS_ERROR;
                }
            } else {
                // Server returned Userkey.txt without this HWID
                if (verified) {
                    consecutiveDenials++;
                    if (consecutiveDenials >= 2) {
                        verified = false;
                        lastVerifiedAt = 0L;
                        lastVerifiedHwid = "";
                        licenseState = LS_DENIED;
                    }
                } else {
                    verified = false;
                    licenseState = LS_DENIED;
                }
            }
        }
        lastCheckAt = System.currentTimeMillis();
        applyUi();
    }

    private static final class Periodic implements Runnable {
        int tick = 0;
        public void run() {
            if (!attached) return;
            tick++;
            final boolean full = (tick % LICENSE_EVERY_TICKS == 0);
            runCheck(full, false);
            if (main != null && periodic == this) {
                main.removeCallbacks(this);
                main.postDelayed(this, TICK_MS);
            }
        }
    }

    // ================================================================ ui state

    private static void applyUi() {
        if (!attached || root == null) return;
        final boolean gateVisible = updateActive || !verified;
        root.setVisibility(gateVisible ? View.VISIBLE : View.GONE);
        lockPanel.setVisibility(updateActive ? View.GONE : View.VISIBLE);
        updatePanel.setVisibility(updateActive ? View.VISIBLE : View.GONE);

        if (updateActive) {
            setPill(C_RED, "UPDATE REQUIRED", false);
            final UpdateInfo u = currentUpdate;
            if (u != null) {
                updTitle.setText(u.title == null || u.title.length() == 0 ? "Update Required" : u.title);
                final String v = (u.version == null || u.version.length() == 0)
                        ? "NEW VERSION" : "VERSION " + u.version;
                updVersion.setText(v);
                updMessage.setText(u.message == null || u.message.length() == 0
                        ? "A new version is available. Please contact the admin to get the latest version."
                        : u.message);
                if (u.updatedAt != null && u.updatedAt.length() > 0) {
                    updUpdated.setText("Updated: " + u.updatedAt);
                    updUpdated.setVisibility(View.VISIBLE);
                } else {
                    updUpdated.setVisibility(View.GONE);
                }
            }
            if (verifyBtn != null) {
                verifyBtn.setEnabled(!inFlight);
                verifyBtn.setAlpha(inFlight ? 0.55f : 1f);
            }
            if (checkAgainBtn != null) {
                checkAgainBtn.setEnabled(!inFlight);
                checkAgainBtn.setAlpha(inFlight ? 0.55f : 1f);
            }
        } else if (!verified) {
            if (licenseState == LS_CHECKING) {
                setPill(C_AMBER, "VERIFYING ACCESS", true);
                detail.setText("Contacting GitHub for live verification...");
            } else if (licenseState == LS_ERROR) {
                setPill(C_RED, "CONNECTION FAILED", false);
                detail.setText("Could not reach GitHub. Check your internet connection, then tap VERIFY ACCESS.");
            } else {
                setPill(C_RED, "ACCESS DENIED - HWID NOT APPROVED", false);
                detail.setText("This HWID is not approved yet. Copy it and send it to the admin, then tap VERIFY ACCESS.");
            }
            if (verifyBtn != null) {
                verifyBtn.setEnabled(!inFlight);
                verifyBtn.setAlpha(inFlight ? 0.55f : 1f);
            }
        }
        if (footer != null) {
            if (lastCheckAt > 0L) {
                final String t = new SimpleDateFormat("HH:mm:ss", Locale.US).format(new Date(lastCheckAt));
                footer.setText("Last check: " + t + "  |  Live verification via GitHub");
            } else {
                footer.setText("Verifying live via GitHub...");
            }
        }
    }

    private static void setPill(final int color, final String text, final boolean spin) {
        if (dot == null || statusText == null || spinner == null) return;
        final Object bg = dot.getBackground();
        if (bg instanceof GradientDrawable) {
            ((GradientDrawable) bg).setColor(color);
            dot.invalidate();
        }
        statusText.setText(text);
        spinner.setVisibility(spin ? View.VISIBLE : View.GONE);
        dot.setVisibility(spin ? View.GONE : View.VISIBLE);
    }

    // ================================================================ clicks

    public void onClick(final View v) {
        final Activity a = activity == null ? null : activity.get();
        if (a == null) return;
        if (v == copyBtn) {
            copyHwid(a);
        } else if (v == verifyBtn || v == checkAgainBtn) {
            runCheck(true, true);
        }
    }

    private static void copyHwid(final Activity a) {
        try {
            final ClipboardManager cm =
                    (ClipboardManager) a.getSystemService(Context.CLIPBOARD_SERVICE);
            if (cm != null) {
                cm.setPrimaryClip(ClipData.newPlainText("HWID", hwid));
            }
            Toast.makeText(a, "HWID copied to clipboard", Toast.LENGTH_SHORT).show();
            if (copyBtn != null) {
                copyBtn.setText("HWID COPIED");
                final Button b = copyBtn;
                if (main != null) main.postDelayed(new Runnable() {
                    public void run() { if (b != null) b.setText("COPY HWID"); }
                }, 1400L);
            }
        } catch (Throwable t) {
            Toast.makeText(a, "Copy failed - note it down manually: " + hwid, Toast.LENGTH_LONG).show();
        }
    }

    // ================================================================ ui build

    private static int dp(final Context c, final float v) {
        return (int) (v * c.getResources().getDisplayMetrics().density + 0.5f);
    }

    private static GradientDrawable roundRect(final Context c, final int fill, final int stroke,
                                              final int strokeDp, final float radiusDp) {
        final GradientDrawable g = new GradientDrawable();
        g.setShape(GradientDrawable.RECTANGLE);
        g.setColor(fill);
        g.setCornerRadius(dp(c, radiusDp));
        if (strokeDp > 0 && stroke != 0) g.setStroke(dp(c, strokeDp), stroke);
        return g;
    }

    private static StateListDrawable pressable(final Context c, final int normal, final int pressed,
                                               final int stroke, final float radiusDp) {
        final StateListDrawable s = new StateListDrawable();
        s.addState(new int[]{ android.R.attr.state_pressed },
                roundRect(c, pressed, stroke, stroke > 0 ? 1 : 0, radiusDp));
        s.addState(new int[]{ -android.R.attr.state_enabled },
                roundRect(c, normal, 0xC0243055, 1, radiusDp));
        s.addState(new int[0], roundRect(c, normal, stroke, stroke > 0 ? 1 : 0, radiusDp));
        return s;
    }

    private static TextView text(final Context c, final String s, final float sp, final int color,
                                 final boolean bold, final String family) {
        final TextView t = new TextView(c);
        t.setText(s);
        t.setTextSize(sp);
        t.setTextColor(color);
        if (family != null) {
            t.setTypeface(Typeface.create(family, bold ? Typeface.BOLD : Typeface.NORMAL));
        } else {
            t.setTypeface(bold ? Typeface.DEFAULT_BOLD : Typeface.DEFAULT);
        }
        return t;
    }

    private static View gap(final Context c, final int hDp) {
        final View v = new View(c);
        v.setLayoutParams(new LinearLayout.LayoutParams(1, dp(c, hDp)));
        return v;
    }

    private static Button makeButton(final Context c, final String label, final int bg,
                                     final int bgPressed, final int stroke, final int textColor,
                                     final int hDp, final float sp, final float letterSpacing) {
        final Button b = new Button(c);
        b.setText(label);
        b.setAllCaps(false);
        b.setTextSize(sp);
        b.setTypeface(Typeface.create("sans-serif-medium", Typeface.NORMAL));
        b.setTextColor(textColor);
        b.setLetterSpacing(letterSpacing);
        b.setBackground(pressable(c, bg, bgPressed, stroke, 13f));
        b.setPadding(0, 0, 0, 0);
        b.setMinHeight(0);
        b.setMinimumHeight(0);
        b.setStateListAnimator(null);
        final LinearLayout.LayoutParams lp = new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, dp(c, hDp));
        b.setLayoutParams(lp);
        return b;
    }

    private static void buildUi(final Activity a) {
        final Context c = a;

        root = new FrameLayout(c);
        root.setLayoutParams(new ViewGroup.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.MATCH_PARENT));
        root.setBackgroundColor(C_BG);
        root.setClickable(true);
        root.setFocusable(true);

        final ScrollView scroll = new ScrollView(c);
        scroll.setFillViewport(true);
        scroll.setVerticalScrollBarEnabled(false);
        root.addView(scroll, new FrameLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.MATCH_PARENT));

        final LinearLayout inner = new LinearLayout(c);
        inner.setOrientation(LinearLayout.VERTICAL);
        inner.setGravity(Gravity.CENTER);
        final int padH = dp(c, 16);
        final int padTop = dp(c, 24);
        final int padBottom = dp(c, 32);
        inner.setPadding(padH, padTop, padH, padBottom);
        ViewCompat.setOnApplyWindowInsetsListener(inner, new androidx.core.view.OnApplyWindowInsetsListener() {
            @Override
            public WindowInsetsCompat onApplyWindowInsets(View v, WindowInsetsCompat windowInsets) {
                Insets bars = windowInsets.getInsets(
                        WindowInsetsCompat.Type.systemBars()
                                | WindowInsetsCompat.Type.displayCutout()
                                | WindowInsetsCompat.Type.ime());
                v.setPadding(padH + bars.left, padTop + bars.top, padH + bars.right, padBottom + bars.bottom);
                return windowInsets;
            }
        });
        scroll.addView(inner, new FrameLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT));

        final LinearLayout card = new LinearLayout(c);
        card.setOrientation(LinearLayout.VERTICAL);
        card.setBackground(roundRect(c, C_CARD, C_CARD_ST, 1, 24f));
        card.setPadding(dp(c, 24), dp(c, 24), dp(c, 24), dp(c, 22));
        card.setElevation(dp(c, 6));
        final int maxCardW = dp(c, 560);
        final LinearLayout.LayoutParams clp = new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, LinearLayout.LayoutParams.WRAP_CONTENT);
        card.setLayoutParams(clp);
        inner.addOnLayoutChangeListener(new View.OnLayoutChangeListener() {
            @Override
            public void onLayoutChange(View v, int l, int t, int r, int b, int ol, int ot, int or, int ob) {
                int avail = (r - l) - v.getPaddingLeft() - v.getPaddingRight();
                int targetW = (avail > 0) ? Math.min(avail, maxCardW) : ViewGroup.LayoutParams.MATCH_PARENT;
                ViewGroup.LayoutParams lp = card.getLayoutParams();
                if (lp != null && lp.width != targetW) {
                    lp.width = targetW;
                    card.setLayoutParams(lp);
                }
            }
        });
        inner.addView(card);
        ViewCompat.requestApplyInsets(inner);

        // ---- brand row
        final LinearLayout brand = new LinearLayout(c);
        brand.setOrientation(LinearLayout.HORIZONTAL);
        brand.setGravity(Gravity.CENTER_VERTICAL);
        final ImageView logoImg = new ImageView(c);
        logoImg.setImageResource(R.drawable.ic_igpro_logo_1796907889518);
        logoImg.setScaleType(ImageView.ScaleType.CENTER_CROP);
        logoImg.setContentDescription("Instagram Pro Logo");
        logoImg.setOutlineProvider(new ViewOutlineProvider() {
            @Override
            public void getOutline(View view, Outline outline) {
                outline.setRoundRect(0, 0, view.getWidth(), view.getHeight(), dp(c, 12));
            }
        });
        logoImg.setClipToOutline(true);
        brand.addView(logoImg, new LinearLayout.LayoutParams(dp(c, 44), dp(c, 44)));
        final LinearLayout brandCol = new LinearLayout(c);
        brandCol.setOrientation(LinearLayout.VERTICAL);
        brandCol.setPadding(dp(c, 12), 0, 0, 0);
        final TextView appT = text(c, "Instagram Pro", 18, 0xFFEAF1FF, true, "sans-serif-medium");
        brandCol.addView(appT);
        final TextView appS = text(c, "License Gateway", 12, 0xFF8FA3CC, false, null);
        brandCol.addView(appS);
        brand.addView(brandCol, new LinearLayout.LayoutParams(0, ViewGroup.LayoutParams.WRAP_CONTENT, 1f));
        card.addView(brand);

        card.addView(gap(c, 16));

        // ---- status pill
        final LinearLayout pill = new LinearLayout(c);
        pill.setOrientation(LinearLayout.HORIZONTAL);
        pill.setGravity(Gravity.CENTER_VERTICAL);
        pill.setBackground(roundRect(c, C_PILL_BG, C_INNER_ST, 1, 999f));
        pill.setPadding(dp(c, 12), dp(c, 7), dp(c, 12), dp(c, 7));

        spinner = new ProgressBar(c, null, android.R.attr.progressBarStyleSmall);
        spinner.setLayoutParams(new LinearLayout.LayoutParams(dp(c, 14), dp(c, 14)));
        try { spinner.getIndeterminateDrawable().setTint(C_AMBER); } catch (Throwable ignored) {}
        spinner.setVisibility(View.GONE);
        pill.addView(spinner);

        dot = new View(c);
        final GradientDrawable dotBg = new GradientDrawable();
        dotBg.setShape(GradientDrawable.OVAL);
        dotBg.setColor(C_AMBER);
        dot.setBackground(dotBg);
        final LinearLayout.LayoutParams dl = new LinearLayout.LayoutParams(dp(c, 8), dp(c, 8));
        pill.addView(dot, dl);

        statusText = text(c, "VERIFYING ACCESS", 11.5f, 0xFFC9D7F5, true, "sans-serif-medium");
        statusText.setLetterSpacing(0.06f);
        statusText.setPadding(dp(c, 9), 0, 0, 0);
        pill.addView(statusText);
        card.addView(pill);

        card.addView(gap(c, 18));

        // ================================================= lock panel
        lockPanel = new LinearLayout(c);
        lockPanel.setOrientation(LinearLayout.VERTICAL);
        card.addView(lockPanel, new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT));

        final TextView title = text(c, "Device Verification Required", 21, 0xFFF2F6FF, true, "sans-serif-medium");
        title.setLineSpacing(dp(c, 2), 1f);
        lockPanel.addView(title);
        lockPanel.addView(gap(c, 8));

        final TextView body = text(c,
                "This app runs on approved devices only. Copy your device HWID below and send it to the admin to get access.",
                14, C_TEXT2, false, null);
        body.setLineSpacing(dp(c, 3), 1f);
        lockPanel.addView(body);
        lockPanel.addView(gap(c, 18));

        final LinearLayout hwidCard = new LinearLayout(c);
        hwidCard.setOrientation(LinearLayout.VERTICAL);
        hwidCard.setBackground(roundRect(c, C_INNER, C_INNER_ST, 1, 16f));
        hwidCard.setPadding(dp(c, 16), dp(c, 14), dp(c, 16), dp(c, 14));
        lockPanel.addView(hwidCard, new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT));

        final TextView hwidL = text(c, "YOUR DEVICE HWID", 10.5f, 0xFF7C90BC, true, "sans-serif-medium");
        hwidL.setLetterSpacing(0.12f);
        hwidCard.addView(hwidL);
        hwidCard.addView(gap(c, 7));

        hwidView = new TextView(c);
        hwidView.setText(hwid);
        hwidView.setTextSize(16.5f);
        hwidView.setTextColor(C_HWID_TX);
        hwidView.setTypeface(Typeface.MONOSPACE, Typeface.BOLD);
        hwidView.setLetterSpacing(0.03f);
        hwidCard.addView(hwidView);

        lockPanel.addView(gap(c, 12));

        final LicenseGate listener = new LicenseGate();

        copyBtn = makeButton(c, "COPY HWID", C_BTN_FILL, C_BTN_FILL_P, C_OUTLINE, 0xFFD7E2FA, 46, 12.5f, 0.08f);
        copyBtn.setOnClickListener(listener);
        lockPanel.addView(copyBtn);

        lockPanel.addView(gap(c, 14));

        verifyBtn = makeButton(c, "VERIFY ACCESS", C_ACCENT, C_ACCENT_PR, 0, C_ACCENT_TX, 52, 14f, 0.09f);
        verifyBtn.setOnClickListener(listener);
        lockPanel.addView(verifyBtn);

        lockPanel.addView(gap(c, 16));
        final View div = new View(c);
        div.setBackgroundColor(C_DIVIDER);
        lockPanel.addView(div, new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, Math.max(1, dp(c, 1))));

        lockPanel.addView(gap(c, 12));

        detail = text(c, "Contacting GitHub for live verification...", 12.5f, 0xFF93A7CF, false, null);
        detail.setLineSpacing(dp(c, 2), 1f);
        lockPanel.addView(detail);

        // ================================================= update panel
        updatePanel = new LinearLayout(c);
        updatePanel.setOrientation(LinearLayout.VERTICAL);
        updatePanel.setVisibility(View.GONE);
        card.addView(updatePanel, new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT));

        updTitle = text(c, "Update Required", 21, 0xFFF2F6FF, true, "sans-serif-medium");
        updTitle.setLineSpacing(dp(c, 2), 1f);
        updatePanel.addView(updTitle);
        updatePanel.addView(gap(c, 10));

        updVersion = new TextView(c);
        updVersion.setText("NEW VERSION");
        updVersion.setTextSize(10.5f);
        updVersion.setTextColor(C_CHIP_TX);
        updVersion.setTypeface(Typeface.create("sans-serif-medium", Typeface.NORMAL));
        updVersion.setLetterSpacing(0.1f);
        updVersion.setBackground(roundRect(c, C_CHIP_BG, C_CHIP_ST, 1, 999f));
        updVersion.setPadding(dp(c, 12), dp(c, 6), dp(c, 12), dp(c, 6));
        updatePanel.addView(updVersion, new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.WRAP_CONTENT, ViewGroup.LayoutParams.WRAP_CONTENT));

        updatePanel.addView(gap(c, 14));

        updMessage = text(c, "A new version is available. Please contact the admin to get the latest version.",
                14.5f, 0xFFC4D2EE, false, null);
        updMessage.setLineSpacing(dp(c, 3), 1f);
        updatePanel.addView(updMessage);

        updUpdated = text(c, "", 11, 0xFF7C90BC, false, null);
        updUpdated.setPadding(0, dp(c, 8), 0, 0);
        updatePanel.addView(updUpdated);

        updatePanel.addView(gap(c, 18));

        checkAgainBtn = makeButton(c, "CHECK AGAIN", C_ACCENT, C_ACCENT_PR, 0, C_ACCENT_TX, 52, 14f, 0.08f);
        checkAgainBtn.setOnClickListener(listener);
        updatePanel.addView(checkAgainBtn);

        updatePanel.addView(gap(c, 14));

        final TextView updNote = text(c,
                "This update is mandatory. The app stays locked until the admin removes the update.",
                11.5f, 0xFF8093BC, false, null);
        updNote.setLineSpacing(dp(c, 2), 1f);
        updNote.setTypeface(Typeface.create(Typeface.DEFAULT, Typeface.ITALIC));
        updatePanel.addView(updNote);

        card.addView(gap(c, 16));

        footer = text(c, "Waiting for first check...", 10.5f, C_TEXT3, false, null);
        footer.setGravity(Gravity.CENTER);
        card.addView(footer);

        a.addContentView(root, new ViewGroup.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.MATCH_PARENT));
    }

    // ================================================================ embedded protected assets

    /**
     * Protected asset store: the app's JS payloads live here as encrypted
     * (gzip + xor + base64) strings compiled INTO this dex, so nothing
     * extractable remains in the APK assets folder.
     */
    // @EMBED-BEGIN
    private static final byte[] EK = { (byte) 0x7D, (byte) 0x4E, (byte) 0x91, (byte) 0xC3, (byte) 0xA2, (byte) 0xF8, (byte) 0x0B, (byte) 0x56, (byte) 0xE3, (byte) 0x1D, (byte) 0x7C, (byte) 0x94, (byte) 0xAF, (byte) 0x2B, (byte) 0x60, (byte) 0x18 };

    private static final String[] E_NAMES = {
            "ext/content.js",
            "ext/chrome_shim.js",
            "ext/fp_inject.js",
            "ext/fp_data.js",
            "ext/fp_bridge.js",
    };

    private static final String[][] E_BLOB_CHUNKS = {
            {
            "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",
            },
            {
            "YsWZw6L4C1bhHsmNdEW70IgTzvJzO5ka98c1FI2KChzL4osdF9RKxFBAZDqfCScKHtxSzYszogEjY7jqzpTEf1NqFvT5kdF2a95P82FWrtU64QB4w8wv3Yf++2J4L53j8nFApjZcc5uTlVoYDXSp6vYB56vhax/7YDDNr6cKV7i02AB0K7NotMo39MfuVfTgY8+OnCtjVSziLFEgzBPuET7o1oog2pH0exu9oopDh19jk0hRIp2ogaSAe1i76h7fISOy9FeRj9YpDgyiGSKQUeShN4W9RjKk+ie1fCNN8yubNfoBbQQeZLyAJRw+X6u6AwkwDEQb4r8mbY1fXxzYcPlqVGOddRxnQJb7G5byRL1x4VhWPVwvdM8cmE8Ux7BvFDpSQaOOPNKwLHht8/H117UCT9zOiL9wfVTrywoh8phWjg0rcUaUFQwkHChLjdP3tPkVHOBH9FjbizjO/pvC2HmKcv1eACAKUR5uOXwmHKYE3aCCu3PQLRtmC1OWiuj0wy7hYSF4eyBD5ZNfo1ep2HpIxIhGFHfLvtfClSgBjrUCKbuC2DAD/mgev34MFhJplyABiiI4NbFcMiXl4nlo2ehRAYJYkG3K5wK5B6ThkBY5cyLWRfOZzHmW6UnLH2ByXOEtDq+EiSh9kNN5t5jkEOEwmObEHAom2/szq1401l9jMgbre8A7q/UOxv6XEFmZne5TYqQC19YD+YJbdnp6GMZXlboWzr5N/xPN9CvVw3mkZyxhmToNTofLeHLFIWq3RSmuHXJwEwonH/S3IHq/sz1LRE8bACHdVoH/GsqS9pSTXFMHY7mJH/mf4ehOaWYVt5FcSZyuygRVUf6STrlLkM384cqrOOOS8Dogrr1+5dO9S7xaiEwbFys+tenlyHHtmeUg9iKIZJxVuSsuP1KrCZuaXvcpwVlJHklrTT4Rid9G/A1SattnTgJ4PKiGZXUyUfhTgvDaRkg+fZcFtMcELp8f/KwTSIo31v0OkSwZ",
            "WqRwT3RUptjH6HlUcHyZqYdCW6zbIyIjRIgvMpq77k7kYu+GjZfUc1/hh2RtsBKZoQ3RIvfdokUNjemqluKcpz7dSVS1FHbIr0BWUQqN8Du6gLm2WpOrHMeY02IydDXjfgFs7Qt5EDysCUqjRAVev7FC75LadSxOSoZHTNjGNyJF21ipQ9xB/8n2456ZkDvQwhpH3Y9q4kEkZLOG8R61lJjDGT/v+Z0tWTkezfLpWNU8nLmCzoS6bCp5u8kxi26J9aougKUT3dBeV7DsEqYvz9QcgEcfu0iXTyTbVkE3e7MtfD94+iU29LlS7BLVkYzklvVVfCy9zMDFsijDKdmTzq1Ev8Tm5l/U3DHxKV5xBtQ5tO/mxM+LVf2yiP/Wps7B7ss+AaOK5k4ZE0s8RKuYd/OEiIrDpU+WJfX2yOYpxVdX/fxnUALiYEUIjRChFmSfKBGYlevbxUQP7LbV2nGoXkQiMrNzfeot/ipC+PBX8YiZzCeyBWzYlY7um5sRMfiW/c6XFZUsUc2dbVUXqfsf9647gdujhHsrBa/0qpzlnN13cPOPAPpce/fAxqzZ4NxykteL3DxiqzB4w7reKaSy8IdtuJ9blEMHFPn8PpCTvFOUZqyVhqZvqFaPbAv9oTBpEFITbG5c+YoIuG1thMiyu4wX2yovr6XJjJyhMSmf7lpjpTyp0Q4sEMWynrQWBZHXpTK7DwbULVqms9fXYThiY3x46tbWdF04ZKmW4YpHcvra3wZkqspC0ZOR3umSCQ2DnDn08NAlGRtortLflVLxLvQqLrIGgmNYKi4HKIZsRrgF/dMd0j0rSp5MVIGg4M2dEyw2DEX7JztGaCzr7C+DTE4p/iNCichULJEMh4nOiBUN0p83X7jMDNiwypQnUPZdOQOTpM3TdRNdRWySnGbJvqkGbCbxWIsggFPHEBNct84FjsrrJCg/+4NLoVdbwKXPru8slAYx2ML8FeGKtl+zcuI4Z5I0yiWELIag2uZp",
            "WG5CUrffleUN/1klI6HExGbVVPVAoMr1v8KIUf/VoZRwjZhvChtOJxPCiA72NUGN3Zmp6CqREajCoQxsoSIUzZ3e38uFQwcs9sRLdSZdA0p32NI18qANlsZNfmNI5zjH9AalwxmN+PfqK9oygU3W1J4Gm/hZW3ArKnqYH+0klPLVjqsPPtxC5jb3N4tLY6Yx/lmk5wC5b2C/uxwONPvpKlOAJp2hzMQVIZ89GCMI7Huea60+U9sEm2F6ukr3uOLWS16dXqA0qFkjG9Nv2Q9+seiXbH2+d6ZBvjDwg+NV3G+2ukQJdPEhpjpUoFlyovUEGPMQvhgCb5bsb5RTT6OC3uRAxsgz/XxR82HPnoDXDCXUVt6/64I2IFsRd+7bAgItsyfBqEo4QHK6+fi/1U7cIlj656OPZ6VUctSlqusnOeU7XsXkNiXTOgUm/WA3sqReWocElcXKPFHcodaPkxPGWtGy7z/2n2m/elSlATUqEMrf1sgGI/WzHQNiA/mu258/yW6eD/MdCmeeApEATOL5YmCTkVhC0NwEHTaNhSbhy90kNPfnsvZcznBA+GsnGbfivAc/Lryu+7uYpVcIz1PTW7j8o6eyi+XdeHSthqfWxSZ3V1bCmjNI/e/KtTl07IFfnaVH2xZgcxZaGvnsOlpjyjnKI6NxUZ9zcYzDZT9hRA6DrcPLtrTCqoMGz0FZLfatGuLMxFT7/8O4rpiQMMMUy9hP3eQP47tI8lvdS2ZLM14DnGQ1wCdXdekXsNif1yFWNKnOyyDETsiYosp1OeWoccx4t/AnPv2310n8yxnFLMUFVviwabuNLKsp8Go6DaUit3kipkKYCQkLM12rbYDLre8Pe7RyIWTnXZLI8R7n0Ut2cFwygk1FhHT9EUjjHQ==",
            },
            {
            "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",
            },
            {
            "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",
            },
            {
            "YsWZw6L4C1bhHvEF4kCjKHHIfj63Eq4nQ+VAgpUzxfTNwwRurj4TkNtXH9xDS1v1N9Vu/ZmxNFTa8W7PZQA5997mJ8t04SIKd1FasAS+EEpWbqDfhfhJfQj9H2dZ1ZisH4E67Pq4X/QA0Zouzb6xdApZu8KMXV47EKitDYNbw0fEGjUpAFYu1i+dMG+zty5ow50LBMIo3hDGsKwN7HRiqOpkRLg4slAnxO+pmjoIau/N4jwQx+9M2narHs1qxyGRFUDWi19Iue5k7gfZs1ytA23vgN+55z2XYtXxuj7RFp4S34eZUnplh3LyZ5SQWEAeEEIaRNxOhceWwd0zTNShdGvA0JbQidVfXrnBRLtcMvgHBpmFgnbCLcTcPAgjc7By5D0kBjYKPytyy93W7KMIiwtATeMdiRmQ6DTkulOxO+cs9TF9whhj7kkT/lbwzHmUtOdOFoXXYepxdamK6xOf1xwKrAdyPM8pHB00wCfyuhp9Tg==",
            },
    };
    // @EMBED-END

    private static java.util.HashMap<String, String> embedMap;

    /** Returns the decrypted text of an embedded asset, or null when unknown. */
    public static String getAsset(final String name) {
        if (name == null) return null;
        try {
            ensureEmbedMap();
            return embedMap.get(name);
        } catch (Throwable t) {
            return null;
        }
    }

    /** Returns the decrypted bytes of an embedded asset, or null when unknown. */
    public static byte[] getAssetBytes(final String name) {
        final String s = getAsset(name);
        if (s == null) return null;
        return s.getBytes(StandardCharsets.UTF_8);
    }

    private static void ensureEmbedMap() {
        if (embedMap != null) return;
        synchronized (LOCK_OBJ) {
            if (embedMap != null) return;
            final java.util.HashMap<String, String> m = new java.util.HashMap<String, String>();
            if (E_NAMES != null && E_BLOB_CHUNKS != null) {
                for (int i = 0; i < E_NAMES.length && i < E_BLOB_CHUNKS.length; i++) {
                    try {
                        final StringBuilder sb = new StringBuilder();
                        for (final String chunk : E_BLOB_CHUNKS[i]) {
                            sb.append(chunk);
                        }
                        final byte[] enc = Base64.decode(sb.toString(), Base64.DEFAULT);
                        for (int j = 0; j < enc.length; j++) {
                            enc[j] = (byte) (enc[j] ^ EK[j % EK.length]);
                        }
                        final java.io.ByteArrayInputStream bis = new java.io.ByteArrayInputStream(enc);
                        final java.util.zip.GZIPInputStream gz = new java.util.zip.GZIPInputStream(bis);
                        final ByteArrayOutputStream bos = new ByteArrayOutputStream(8192);
                        final byte[] buf = new byte[8192];
                        int n;
                        while ((n = gz.read(buf)) > 0) bos.write(buf, 0, n);
                        try { gz.close(); } catch (Throwable ignored) {}
                        try { bis.close(); } catch (Throwable ignored) {}
                        m.put(E_NAMES[i], new String(bos.toByteArray(), StandardCharsets.UTF_8));
                        Arrays.fill(enc, (byte) 0);   // clear temp buffers
                        Arrays.fill(buf, (byte) 0);
                        bos.reset();
                    } catch (Throwable ignored) {}
                }
            }
            embedMap = m;
        }
    }
}
