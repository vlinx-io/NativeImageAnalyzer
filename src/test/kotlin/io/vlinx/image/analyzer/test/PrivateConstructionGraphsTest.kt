package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.core.*
import io.vlinx.image.analyzer.core.PrivateConstructionGraphs as G
import org.junit.jupiter.api.Test
import kotlin.test.*

class PrivateConstructionGraphsTest {
    private data class Example(val root: CallSite, val child: CallSite, val region: G.Region)
    private fun example(base: Long = 0): Example {
        val root = CallSite(base + 1, 100, null); val child = CallSite(base + 2, 100, null)
        return Example(root, child, G.Region(linkedMapOf(
            root to G.Allocation(root, "A", 16), child to G.Allocation(child, "B", 16)), listOf(
            G.Write(root, 4, 8, G.Value.Bytes(List(8) { 0 })),
            G.Write(root, 4, 4, G.Value.Reference(child)),
            G.Write(child, 8, 4, G.Value.Bytes(listOf(1, 2, 3, 4))))))
    }
    private fun graph(e: Example, region: G.Region = e.region, whole: Boolean = true) = G.graph(region, e.root, whole)
    @Test fun nativeSitesMayDifferButCompleteStateAndIdentityMustMatch() {
        val a = example(); val b = example(20)
        assertTrue(G.equivalent(assertNotNull(graph(a)), assertNotNull(graph(b))))
    }
    @Test fun differentTypesSizesOrArrayKindsReject() {
        val a = example(); val b = example(20)
        for (changed in listOf(b.region.allocations.getValue(b.child).copy(type = "Other"),
            b.region.allocations.getValue(b.child).copy(size = 24))) {
            val r = b.region.copy(allocations = b.region.allocations + (b.child to changed))
            assertFalse(G.equivalent(assertNotNull(graph(a)), assertNotNull(graph(b, r))))
        }
        assertNull(graph(b, b.region.copy(allocations = b.region.allocations +
            (b.child to b.region.allocations.getValue(b.child).copy(emptyArray = true)))))
    }
    @Test fun aDifferentSlotOrNonzeroByteIsNotTheSameConstructor() {
        val a = example(); val b = example(20)
        for (write in listOf(G.Write(b.child, 8, 4, G.Value.Bytes(listOf(1, 2, 3, 5))),
            G.Write(b.child, 9, 4, G.Value.Bytes(listOf(1, 2, 3, 4))))) {
            val r = b.region.copy(writes = b.region.writes.dropLast(1) + write)
            assertFalse(G.equivalent(assertNotNull(graph(a)), assertNotNull(graph(b, r))))
        }
    }
    @Test fun zeroingBeforeReferencesIsAllowedOnlyForTheFinalCompleteReference() {
        val a = example()
        assertNotNull(graph(a))
        assertNull(graph(a, a.region.copy(writes = a.region.writes + G.Write(a.root, 5, 1, G.Value.Bytes(listOf(0))))))
        assertNull(graph(a, a.region.copy(writes = a.region.writes + G.Write(a.root, 6, 4, G.Value.Reference(a.child)))))
    }
    @Test fun unknownStateOrMissingAllocationRejects() {
        val a = example()
        assertNull(graph(a, a.region.copy(writes = a.region.writes + G.Write(a.root, 12, 4, G.Value.Unknown))))
        assertNull(graph(a, a.region.copy(allocations = a.region.allocations - a.child)))
        assertNull(graph(a, a.region.copy(writes = a.region.writes + G.Write(a.root, 12, 4,
            G.Value.Reference(CallSite(99, 100, null))))))
    }
    @Test fun headerWritesOutOfBoundsAndWrongByteCountReject() {
        val a = example()
        for (w in listOf(G.Write(a.root, 0, 4, G.Value.Bytes(List(4) { 0 })),
            G.Write(a.root, 12, 8, G.Value.Bytes(List(8) { 0 })),
            G.Write(a.root, 8, 4, G.Value.Bytes(List(3) { 0 })),
            G.Write(a.root, 8, 8, G.Value.Reference(a.child)))) {
            assertNull(graph(a, a.region.copy(writes = a.region.writes + w)))
        }
    }
    @Test fun canonicalFactoriesCannotHaveUnreachableExtraAllocations() {
        val a = example(); val extra = CallSite(4, 100, null)
        val region = a.region.copy(allocations = a.region.allocations + (extra to G.Allocation(extra, "Parent", 16)))
        assertNull(graph(a, region))
        assertNotNull(graph(a, region, whole = false))
    }
    @Test fun onlyTheRootMayBeLinkedIntoAnotherPrivateObject() {
        val a = example(); val parent = CallSite(4, 100, null)
        val region = a.region.copy(allocations = a.region.allocations + (parent to G.Allocation(parent, "Parent", 16)))
        assertNotNull(graph(a, region.copy(writes = region.writes + G.Write(parent, 4, 4, G.Value.Reference(a.root))), false))
        assertNull(graph(a, region.copy(writes = region.writes + G.Write(parent, 4, 4, G.Value.Reference(a.child))), false))
    }
    @Test fun aliasingAndDistinctIdentitiesArePreserved() {
        val a = example(); val b = example(20)
        val ax = CallSite(3, 100, null); val bx = CallSite(23, 100, null)
        fun expanded(e: Example, extra: CallSite, first: CallSite) = e.region.copy(
            allocations = e.region.allocations + (extra to G.Allocation(extra, "B", 16)),
            writes = e.region.writes + listOf(G.Write(e.root, 8, 4, G.Value.Reference(extra)),
                G.Write(e.root, 12, 4, G.Value.Reference(first))))
        val ga = assertNotNull(graph(a, expanded(a, ax, a.child)))
        assertTrue(G.equivalent(ga, assertNotNull(graph(b, expanded(b, bx, b.child)))))
        assertFalse(G.equivalent(ga, assertNotNull(graph(b, expanded(b, bx, bx)))))
    }
    @Test fun anEmptyArrayHasIdentityAndNoWritableElements() {
        val a = example(); val b = example(20)
        fun empty(e: Example) = e.region.copy(allocations = e.region.allocations +
            (e.child to G.Allocation(e.child, "java.lang.Object[]", 8, true)), writes = e.region.writes.dropLast(1))
        assertTrue(G.equivalent(assertNotNull(graph(a, empty(a))), assertNotNull(graph(b, empty(b)))))
        assertNull(graph(a, empty(a).copy(writes = empty(a).writes + G.Write(a.child, 4, 4, G.Value.Bytes(List(4) { 0 })))))
    }
    @Test fun compressedReferencesRequireTheExactHeapBaseShiftAndStoredWidth() {
        val site = CallSite(1, 100, null)
        val pointer = Expr.CallResult(site, Loc.Reg("rax"), 8)
        fun encoded(shift: Long = 3, base: String = "r14", value: Expr = pointer) = Expr.Trunc(Expr.Binary(BinOp.SHR,
            Expr.Binary(BinOp.SUB, value, Expr.Entry(Loc.Reg(base), 8), 8), Expr.Const(shift, 8), 8), 4)
        assertSame(site, G.reference(encoded(), 4))
        assertNull(G.reference(encoded(2), 4)); assertNull(G.reference(encoded(base = "r15"), 4))
        assertNull(G.reference(encoded(), 8)); assertNull(G.reference(Expr.Trunc(pointer, 4), 4))
        assertNull(G.reference(encoded(value = Expr.Binary(BinOp.ADD, pointer, Expr.Const(8, 8), 8)), 4))
    }
}
