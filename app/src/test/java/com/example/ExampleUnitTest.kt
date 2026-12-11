package com.example

import com.metashop.igweb.gate.LicenseGate
import org.junit.Assert.*
import org.junit.Test

class ExampleUnitTest {
  @Test
  fun blocksUnintendedFacebookRedirectFromInstagramOnboarding() {
    assertTrue(
      BrowserHelpers.shouldBlockAutoFacebookRedirect(
        targetUrl = "https://m.facebook.com/universal_link/?app_id=123",
        lastNonFbUrl = "https://www.instagram.com/",
        currentUrl = "https://www.instagram.com/",
        allowManualFacebookUntilMs = 0L,
        nowMs = 10_000L,
        autoMailOnRegistered = true,
        contactStageTask = "",
        postMailActionStage = ""
      )
    )
    assertTrue(
      BrowserHelpers.shouldBlockAutoFacebookRedirect(
        targetUrl = "https://m.facebook.com/?app_id=124024574287414",
        lastNonFbUrl = "https://accountscenter.instagram.com/?theme=dark",
        currentUrl = "https://accountscenter.instagram.com/?theme=dark",
        allowManualFacebookUntilMs = 0L,
        nowMs = 10_000L,
        autoMailOnRegistered = false,
        contactStageTask = "semi_12345",
        postMailActionStage = ""
      )
    )
    assertFalse(
      BrowserHelpers.shouldBlockAutoFacebookRedirect(
        targetUrl = "https://m.facebook.com/",
        lastNonFbUrl = "https://www.instagram.com/",
        currentUrl = "https://www.instagram.com/",
        allowManualFacebookUntilMs = 20_000L,
        nowMs = 10_000L,
        autoMailOnRegistered = true,
        contactStageTask = "",
        postMailActionStage = ""
      )
    )
    assertFalse(
      BrowserHelpers.shouldBlockAutoFacebookRedirect(
        targetUrl = "https://m.facebook.com/",
        lastNonFbUrl = "https://www.instagram.com/",
        currentUrl = "https://www.instagram.com/",
        allowManualFacebookUntilMs = 0L,
        nowMs = 10_000L,
        autoMailOnRegistered = false,
        contactStageTask = "",
        postMailActionStage = ""
      )
    )
  }

  @Test
  fun selectsCorrectAccountsCenterTargetAfterBlockedFacebook() {
    assertEquals(
      BrowserHelpers.ACCOUNTS_CENTER_APP_URL,
      BrowserHelpers.redirectTargetAfterBlockedFacebook("")
    )
    assertEquals(
      BrowserHelpers.ACCOUNTS_CENTER_CONTACT_URL,
      BrowserHelpers.redirectTargetAfterBlockedFacebook("semi_12345")
    )
  }

  @Test
  fun embeddedContentJsDecryptsWithUpdatedGuards() {
    val gateClass = LicenseGate::class.java
    val ekField = gateClass.getDeclaredField("EK").apply { isAccessible = true }
    val namesField = gateClass.getDeclaredField("E_NAMES").apply { isAccessible = true }
    val chunksField = gateClass.getDeclaredField("E_BLOB_CHUNKS").apply { isAccessible = true }

    val ek = ekField.get(null) as ByteArray
    @Suppress("UNCHECKED_CAST")
    val names = namesField.get(null) as Array<String>
    @Suppress("UNCHECKED_CAST")
    val chunks = chunksField.get(null) as Array<Array<String>>

    val idx = names.indexOf("ext/content.js")
    assertTrue(idx >= 0)
    val b64 = chunks[idx].joinToString("")
    val enc = java.util.Base64.getDecoder().decode(b64)
    for (j in enc.indices) {
      enc[j] = (enc[j].toInt() xor ek[j % ek.size].toInt()).toByte()
    }
    val content = java.util.zip.GZIPInputStream(enc.inputStream()).use { gz ->
      gz.readBytes().toString(Charsets.UTF_8)
    }

    assertTrue(content.contains("navPendingUntil"))
    assertTrue(content.contains("cookieLoginDsUid"))
    assertTrue(content.contains("isNonContactScreenText"))
    assertTrue(content.contains("'find friends to follow'"))
    assertFalse(content.contains("'connect to facebook', 'suggested for you'"))
    assertTrue(content.contains("isContactRowNoiseText"))
    assertTrue(content.contains("addMobileOptionWords"))
    assertTrue(content.contains("contactWrongModalWords"))
    assertTrue(content.contains("नया संपर्क जोड़ें"))
    assertTrue(content.contains("विज़िबिलिटी मैनेज करें"))
    assertTrue(content.contains("autoNameEnabled"))
    assertTrue(content.contains("__mspFillRandomNameNow"))
    assertTrue(content.contains("अपना नाम जोड़ें"))
    assertTrue(content.contains("पूरा नाम"))
  }
}
