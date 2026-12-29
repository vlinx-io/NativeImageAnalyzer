package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.codegen.LoopContinuationWork
import org.junit.jupiter.api.Test
import kotlin.test.*

class LoopContinuationWorkTest {
    @Test fun trampolineDoesNotHideWorkAfterTheGuard() {
        val graph=mapOf(1 to setOf(2),2 to setOf(3),3 to setOf(0),0 to setOf(1))
        assertTrue(LoopContinuationWork.has(1,setOf(0),{ graph[it].orEmpty() },{ it==3 }))
        assertFalse(LoopContinuationWork.has(1,setOf(0),{ graph[it].orEmpty() },{ it==0 }))
    }
    @Test fun emptyCycleTerminatesAndAlternativeWorkIsIncluded() {
        val graph=mapOf(1 to setOf(2,3),2 to setOf(1),3 to emptySet())
        assertTrue(LoopContinuationWork.has(1,emptySet(),{ graph[it].orEmpty() },{ it==3 }))
        assertFalse(LoopContinuationWork.has(1,emptySet(),{ graph[it].orEmpty() },{ false }))
    }
}
