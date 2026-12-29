package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.core.*
import org.junit.jupiter.api.Test
import kotlin.test.*

class CallerSensitiveBridgesTest {
    private fun site(address: Long) = CallSite(address, address + 1000, null)
    private fun block(address: Long, sites: List<CallSite>, vararg successors: Long) = SsaBlock(address, emptyList()).apply {
        sites.forEach { stmts.add(Stmt.Call(it.address, it)) }; succ.addAll(successors.toList())
    }
    private fun function(vararg blocks: SsaBlock) = SsaFunction(blocks.first().start,
        blocks.associateBy { it.start }, emptyList(), emptyList())
    private val api = CoreSignature("api.Platform", "select", listOf("java.lang.String"), "java.lang.Object", true, true,
        "(Ljava/lang/String;)Ljava/lang/Object;")

    @Test fun initializationMustPrecedeTheCallEvenWithinOneBlock() {
        val allocation = site(1); val target = site(2)
        val f = function(block(0, listOf(allocation, target)))
        assertTrue(CallerSensitiveBridges.successfulBefore(f, allocation, target))
        assertFalse(CallerSensitiveBridges.successfulBefore(f, target, allocation))
        assertFalse(CallerSensitiveBridges.successfulBefore(f, target, target))
    }

    @Test fun everyNormalPathMustCrossSuccessfulAllocation() {
        val allocation = site(1); val target = site(5)
        val f = function(block(0, listOf(allocation), 2, 3), block(2, emptyList(), 4),
            block(3, emptyList(), 4), block(4, listOf(target)))
        assertTrue(CallerSensitiveBridges.successfulBefore(f, allocation, target))
        val bypass = function(block(9, emptyList(), 0, 4), *f.blocks.values.toTypedArray())
        assertFalse(CallerSensitiveBridges.successfulBefore(bypass, allocation, target))
    }

    @Test fun failedAllocationDoesNotInitializeTheCaller() {
        val allocation = site(1).apply { handlers = setOf(3) }; val target = site(5)
        val f = function(block(0, listOf(allocation), 2, 3), block(2, emptyList(), 4),
            block(3, emptyList(), 4), block(4, listOf(target)))
        assertFalse(CallerSensitiveBridges.successfulBefore(f, allocation, target))
        f.blocks.getValue(3).succ.clear()
        assertTrue(CallerSensitiveBridges.successfulBefore(f, allocation, target))
    }

    @Test fun allocationCannotBeBorrowedFromALaterLoopIteration() {
        val allocation = site(3); val target = site(1)
        val f = function(block(0, listOf(target), 2), block(2, listOf(allocation), 0))
        assertFalse(CallerSensitiveBridges.successfulBefore(f, allocation, target))
    }

    @Test fun erasedOrUnreachableWitnessDoesNotCount() {
        val allocation = site(3); val target = site(1)
        val f = function(block(0, listOf(target)), block(2, listOf(allocation)))
        assertFalse(CallerSensitiveBridges.successfulBefore(f, allocation, target))
        assertFalse(CallerSensitiveBridges.successfulBefore(f, site(3), target))
    }

    @Test fun onlyTheExactMaterializedCallerAllocationCounts() {
        val allocation = site(1); val target = site(2)
        val f = function(block(0, listOf(allocation, target)))
        val call = CorePipeline.ResolvedCall(CoreSignature("app.Caller", "<init>", emptyList(), "app.Caller", true, true),
            emptyList(), allocation, null, "alloc")
        val calls = mapOf(allocation to call)
        assertTrue(CallerSensitiveBridges.initializedBefore(f, target, "app.Caller", calls) { true })
        assertFalse(CallerSensitiveBridges.initializedBefore(f, target, "app.Other", calls) { true })
        assertFalse(CallerSensitiveBridges.initializedBefore(f, target, "app.Caller", calls) { false })
        assertFalse(CallerSensitiveBridges.initializedBefore(f, target, "app.Caller",
            mapOf(allocation to call.copy(delegation = "alloc-merged"))) { true })
    }

    @Test fun declarationsRemainOnTheOriginalCallerAndDoNotOverwriteEachOther() {
        val members = CallerSensitiveBridges.Members()
        assertTrue(members.record("app.First", api))
        assertFalse(members.record("app.First", api))
        assertTrue(members.record("app.Second", api))
        assertEquals(members.forOwner("app.First"), members.forOwner("app.Second"))
        assertTrue(members.forOwner("app.Outer").isEmpty())
        assertContains(members.forOwner("app.First").single(), "return api.Platform.select(arg0);")
        assertNotEquals(CallerSensitiveBridges.name(api), CallerSensitiveBridges.name(api.copy(name = "other")))
        assertFailsWith<CorePipeline.Unsupported> { members.record("app.First", api.copy(returnType = "java.lang.String")) }
    }
}
