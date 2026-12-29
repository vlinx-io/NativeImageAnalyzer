package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.ir1.analysis.NativeEffectOrder
import org.junit.jupiter.api.Test
import kotlin.test.*

class NativeEffectOrderTest {
    @Test fun operationOrderAndLoopPrefixComeFromEdges() {
        val graph = mapOf(0L to setOf(1L), 1L to setOf(2L,3L), 2L to setOf(4L), 3L to setOf(4L),
            4L to setOf(5L), 5L to setOf(4L))
        assertEquals(NativeEffectOrder.Order(listOf("initialize"),listOf("wait","print")),
            NativeEffectOrder.prove(0,graph,mapOf(1L to "initialize",4L to "wait",5L to "print")){true})
        assertEquals(NativeEffectOrder.Order(listOf("initialize","wait","print"),emptyList()),
            NativeEffectOrder.prove(0,graph+(5L to emptySet()),mapOf(1L to "initialize",4L to "wait",5L to "print")){true})
    }
    @Test fun hiddenEffectsDivergenceAndInvisibleCyclesReject() {
        val graph=mapOf(0L to setOf(1L),1L to setOf(2L,3L),2L to setOf(4L),3L to setOf(4L),4L to emptySet())
        val effects=mapOf(4L to "write")
        assertNull(NativeEffectOrder.prove(0,graph,effects){it!=2L})
        assertNull(NativeEffectOrder.prove(0,graph+(2L to setOf(2L)),effects){true})
        assertNull(NativeEffectOrder.prove(0,graph,effects+(2L to "other write")){true})
        assertNull(NativeEffectOrder.prove(0,graph+(2L to emptySet()),effects){true})
    }
}
