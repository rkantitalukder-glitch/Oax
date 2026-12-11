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
            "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",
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
