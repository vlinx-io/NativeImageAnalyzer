package io.vlinx.image.analyzer.ir1.analysis

import io.vlinx.image.analyzer.binfile.BinaryFile
import io.vlinx.image.analyzer.ir0.analysis.data.instance.StringInstanceInfo

/** Literal references written into a proved reference-array element. A cached
 * Integer is rendered as Java boxing only in its guaranteed identity range. */
internal class NativeReferenceConstant(private val binary: BinaryFile, private val flow: NativeValueFlow) {
    private val integerSlot by lazy { NativeHeapGetter.field(binary, "java.lang.Integer", "intValue", false) }
    fun at(before: Long, operand: String): Any? {
        val literal = NativeValueFlow.number(operand)
        if (literal != null) {
            if (literal !in 1..0xffffffffL) return null
            return binary.getInstanceFromHeap(literal * 8)?.value as? StringInstanceInfo
        }
        val roots = NativeScalarFlow(flow).wordDefinitions(before, operand) ?: return null
        val values = roots.map { root ->
            val i = flow.instructions[root.address] ?: return null
            if (i.op != "mov") return null
            val memory = NativeValueFlow.memory(i.args.last()) ?: return null
            if (memory.base != "r14" || memory.index != null || memory.bytes != 4) return null
            val element = binary.findArrayElementAt(memory.offset) ?: return null
            if (element.className != "[Ljava.lang.Integer;" || element.elementWidth != 4) return null
            val objectOffset = binary.readHeapReference(element.instance.offset, memory.offset - element.instance.offset) ?: return null
            if (binary.heapObjectClassName(objectOffset) != "java.lang.Integer") return null
            val field = integerSlot ?: return null
            if (field.bytes != 4) return null
            binary.readHeapWord(objectOffset, field.offset)?.takeIf { it in -128..127 } ?: return null
        }
        return values.distinct().singleOrNull()
    }
}
