package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.core.PlatformConstructorFactories
import io.vlinx.image.analyzer.core.ReflectionAnnotationEncoding
import io.vlinx.image.analyzer.core.ReflectionMethodEncoding.Blob
import io.vlinx.image.analyzer.meta.svm.SvmRuntimeStubs
import org.junit.jupiter.api.Test
import kotlin.test.*

class GraalVM25SupportTest {

    @Test
    fun graal25FactoryMethodHolderDigestMatchesBinaryStubs() {
        assertEquals(
            "RootBeanDefinition_WigaYcGWla3X8UYc9tZe17",
            PlatformConstructorFactories.nameG25(
                "org.springframework.beans.factory.support.RootBeanDefinition",
                listOf("java.lang.Class")
            )
        )
        assertEquals(
            "LogAdapter\$JavaUtilLog_wk0mSKPdLW1TNj72mzEli8",
            PlatformConstructorFactories.nameG25(
                "org.apache.commons.logging.LogAdapter\$JavaUtilLog",
                listOf("java.lang.String")
            )
        )
        assertEquals(
            "ntextAnnotationAutowireCandidateResolver_nWJkpc9yab4pe8ErstdVdG",
            PlatformConstructorFactories.nameG25(
                "org.springframework.context.annotation.ContextAnnotationAutowireCandidateResolver",
                emptyList()
            )
        )
        assertTrue(
            PlatformConstructorFactories.matchesName(
                "org.springframework.beans.factory.support.RootBeanDefinition",
                listOf("java.lang.Class"),
                "RootBeanDefinition_WigaYcGWla3X8UYc9tZe17"
            )
        )
        assertTrue(
            PlatformConstructorFactories.ownerMatchesSimple(
                "org.springframework.context.annotation.ContextAnnotationAutowireCandidateResolver",
                "ntextAnnotationAutowireCandidateResolver",
                isG25 = true
            )
        )
    }

    @Test
    fun graal25ShortenClassNameMatchesSubstrateUtilRules() {
        assertEquals(
            "ntextAnnotationAutowireCandidateResolver",
            PlatformConstructorFactories.shortenClassNameG25("ContextAnnotationAutowireCandidateResolver")
        )
        assertEquals(
            "Foo\$\$L12345678",
            PlatformConstructorFactories.shortenClassNameG25("Foo\$\$Lambda/0x1234567890abcdef")
        )
    }

    @Test
    fun svmRuntimeStubsRecognizeBothGraal21AndGraal25() {
        assertTrue(SvmRuntimeStubs.isSlowNewInstance("com.oracle.svm.core.genscavenge.ThreadLocalAllocation.slowPathNewInstance"))
        assertTrue(SvmRuntimeStubs.isSlowNewInstance("com.oracle.svm.core.genscavenge.GenScavengeAllocationSupport.slowNewInstance"))
        assertTrue(SvmRuntimeStubs.isSlowNewArray("com.oracle.svm.core.genscavenge.ThreadLocalAllocation.slowPathNewArray"))
        assertTrue(SvmRuntimeStubs.isSlowNewArray("com.oracle.svm.core.genscavenge.GenScavengeAllocationSupport.slowNewArray"))
        assertTrue(SvmRuntimeStubs.isPreservingSafepoint("com.oracle.svm.core.thread.SafepointSlowpath.enterSlowPathSafepointCheckCalleeSavedCCONV"))
        assertTrue(SvmRuntimeStubs.isAnySafepoint("com.oracle.svm.core.thread.SafepointSlowpath.enterSlowPathSafepointCheckCalleeSavedCCONV"))
        assertTrue(SvmRuntimeStubs.isWriteBarrier("com.oracle.svm.core.genscavenge.graal.BarrierSnippets.postWriteBarrierStub"))
        assertTrue(SvmRuntimeStubs.isWriteBarrier("com.oracle.svm.core.genscavenge.graal.BarrierSnippets.arrayRangePostWriteBarrierStub"))
        assertFalse(SvmRuntimeStubs.isWriteBarrier("java.lang.String.valueOf"))
    }

    @Test
    fun reflectionAnnotationEncodingUsesSeparateOtherStringsTable() {
        val classes = listOf("org.springframework.web.bind.annotation.GetMapping")
        val memberNames = listOf("value")
        val otherStrings = listOf("/quote")
        // 1 annotation (class#0), 1 member (memberName#0), string value (otherStrings#0)
        val payload = byteArrayOf(
            0x00, 0x01,
            0x00, 0x00, 0x00, 0x00,
            0x00, 0x01,
            0x00, 0x00, 0x00, 0x00,
            's'.code.toByte(),
            0x00, 0x00, 0x00, 0x00
        )
        assertEquals(
            listOf("@org.springframework.web.bind.annotation.GetMapping(value = \"/quote\")"),
            ReflectionAnnotationEncoding.annotations(payload, Blob(0, payload.size), classes, memberNames, { 0x2000 }, otherStrings)
        )
    }
}
