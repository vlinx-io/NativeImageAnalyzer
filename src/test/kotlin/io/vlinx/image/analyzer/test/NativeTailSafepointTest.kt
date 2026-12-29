package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.ir1.analysis.NativeTailSafepoint
import org.junit.jupiter.api.Test
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class NativeTailSafepointTest {
    private val core = "com.oracle.svm.core.thread.Safepoint.enterSlowPathSafepointCheck"
    private val objectStub = "com.oracle.svm.enterprise.core.obfuscated.enterSlowPathSafepointCheckObject"

    @Test fun eitherBranchOfTheTailPollReturnsTheSavedValue() {
        assertTrue(NativeTailSafepoint.canFallThrough("jle", "ret", core))
        assertTrue(NativeTailSafepoint.canFallThrough("jle", "ret", objectStub))
    }

    @Test fun unknownTransfersAndRemainingUserInstructionsMustNotBeIgnored() {
        assertFalse(NativeTailSafepoint.canFallThrough("jle", "mov", core))
        assertFalse(NativeTailSafepoint.canFallThrough("jle", null, core))
        assertFalse(NativeTailSafepoint.canFallThrough("jmp", "ret", core))
        assertFalse(NativeTailSafepoint.canFallThrough("jle", "ret", "application.enterSlowPathSafepointCheckObject"))
        assertFalse(NativeTailSafepoint.canFallThrough("jle", "ret", null))
    }
}
