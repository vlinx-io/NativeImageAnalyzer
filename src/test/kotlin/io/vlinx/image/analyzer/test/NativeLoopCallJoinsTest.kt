package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.ir1.analysis.*
import org.junit.jupiter.api.Test
import kotlin.test.*

class NativeLoopCallJoinsTest {
    private fun graph(change:Map<Int,String> = emptyMap())=NativeValueFlow.create(
        listOf("call 100","mov ecx, eax","jmp 6","call 100","mov ecx, eax","jmp 6","cmp ecx, 7","jne 3","ret").mapIndexed { n,line ->
            val s=change[n]?:line;NativeValueFlow.Instruction(n.toLong(),1,s.substringBefore(' '),s.substringAfter(' ',""))
        })!!
    @Test fun spilledEntryAndBackedgeValuesKeepTheirOwnStoreEdges() {
        val code=listOf("call 100", "mov dword ptr [rsp + 8], eax", "jmp 6", "call 100",
            "mov dword ptr [rsp + 8], eax", "jmp 6", "mov ecx, dword ptr [rsp + 8]", "cmp ecx, 7", "jne 3", "ret")
        val flow=NativeValueFlow.create(code.mapIndexed { n,s ->
            NativeValueFlow.Instruction(n.toLong(),1,s.substringBefore(' '),s.substringAfter(' ',""))
        })!!
        val result=NativeLoopCallJoins(flow){it==0L || it==3L}.value(7,"ecx")
        assertEquals(setOf(1L,4L),result?.definitions?.keys)
    }

    @Test fun entryAndBackEdgeCallsBothBelongToTheMerge() {
        val v=assertNotNull(NativeLoopCallJoins(graph()){true}.value(6,"ecx"))
        assertEquals(setOf(1L,4L),v.definitions.keys)
        assertEquals(setOf(NativeConditionalValues.Value.Call(0),NativeConditionalValues.Value.Call(3)),v.definitions.values.toSet())
    }
    @Test fun unknownCalleeOrNonCallAlternativeReject() {
        assertNull(NativeLoopCallJoins(graph()){it==3L}.value(6,"ecx"))
        assertNull(NativeLoopCallJoins(graph(mapOf(1 to "mov ecx, 0"))){true}.value(6,"ecx"))
        assertNull(NativeLoopCallJoins(graph(mapOf(7 to "jne 8"))){true}.value(6,"ecx"))
    }
}
