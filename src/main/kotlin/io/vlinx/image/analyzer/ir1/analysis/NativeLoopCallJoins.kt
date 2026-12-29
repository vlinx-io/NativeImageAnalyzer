package io.vlinx.image.analyzer.ir1.analysis

/** Merge repeated integer call results at a loop read, retaining every producer
 * on the entry and back edges instead of keeping only the last visited call. */
internal class NativeLoopCallJoins(private val flow: NativeValueFlow, integerCall: (Long) -> Boolean) {
    private val values=NativeConditionalValues(flow,integerCall)
    fun value(before:Long,operand:String):NativeConditionalValues.Value.Join? {
        val value=values.value(before,operand) as? NativeConditionalValues.Value.Join ?: return null
        val calls=linkedSetOf<Long>()
        fun collect(v:NativeConditionalValues.Value):Boolean=when(v) {
            is NativeConditionalValues.Value.Call -> { calls.add(v.address);true }
            is NativeConditionalValues.Value.Join -> v.definitions.values.all(::collect)
            else -> false
        }
        if(!collect(value)||calls.size<2) return null
        val todo=ArrayDeque<Long>();todo.addAll(flow.successors[before].orEmpty());val seen=hashSetOf<Long>()
        while(todo.isNotEmpty()) {
            val at=todo.removeLast()
            if(at==before)return value
            if(seen.add(at))todo.addAll(flow.successors[at].orEmpty())
        }
        return null
    }
}
