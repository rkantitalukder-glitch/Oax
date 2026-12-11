package com.metashop.igweb.gate

import org.junit.Assert.assertFalse
import org.junit.Assert.assertTrue
import org.junit.Test

class LicenseGateMatchTest {
    private val sampleHwid = "55D0-AA2D-7DF2-3E2D-2280"

    @Test
    fun matchesStandardAndFormattedEntries() {
        assertTrue(LicenseGate.matchHwid("55D0-AA2D-7DF2-3E2D-2280", sampleHwid))
        assertTrue(LicenseGate.matchHwid("\uFEFF55d0-aa2d-7df2-3e2d-2280\r\n", sampleHwid))
        assertTrue(LicenseGate.matchHwid("User1 | 55D0-AA2D-7DF2-3E2D-2280 | 2026-12-10", sampleHwid))
        assertTrue(LicenseGate.matchHwid("{\"key\":\"55D0AA2D7DF23E2D2280\"}", sampleHwid))
        assertTrue(LicenseGate.matchHwid("55D0 AA2D 7DF2 3E2D 2280", sampleHwid))
    }

    @Test
    fun rejectsRevokedOrPartialMatches() {
        assertFalse(LicenseGate.matchHwid("// 55D0-AA2D-7DF2-3E2D-2280", sampleHwid))
        assertFalse(LicenseGate.matchHwid("revoked: 55D0-AA2D-7DF2-3E2D-2280", sampleHwid))
        assertFalse(LicenseGate.matchHwid("blocked 55D0-AA2D-7DF2-3E2D-2280", sampleHwid))
        assertFalse(LicenseGate.matchHwid("A55D0-AA2D-7DF2-3E2D-2280", sampleHwid))
        assertFalse(LicenseGate.matchHwid("55D0-AA2D-7DF2-3E2D-2281", sampleHwid))
    }
}
