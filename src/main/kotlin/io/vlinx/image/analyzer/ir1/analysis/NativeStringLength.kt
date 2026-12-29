package io.vlinx.image.analyzer.ir1.analysis

/** Compact String.length lowering under the compressed-reference SVM object layout.
 * The caller must establish that owner is a String and keep its fields unchanged.
 */
internal class NativeStringLength(private val flow: NativeValueFlow) {
    data class Result(val owner: NativeValueFlow.Pointer, val address: Long)
    private fun definition(before: Long, register: String) =
        flow.reaching(before, NativeValueFlow.Location.Register(register)).singleOrNull()?.let { flow.instructions[it] }

    fun match(address: Long): Result? {
        val shift = flow.instructions[address] ?: return null
        if (shift.op != "shr" || shift.args.last() != "cl") return null
        val result = NativeValueFlow.register(shift.args.first()) ?: return null
        if (shift.args.first() == result.name) return null // String.length is a 32-bit int.
        val bytes = definition(address, result.name) ?: return null
        if (bytes.op != "mov") return null
        val length = NativeValueFlow.memory(bytes.args.last()) ?: return null
        if (length.base != "r14" || length.index == null || length.scale != 8 || length.offset != 4L || length.bytes != 4) return null
        val value = definition(bytes.address, length.index) ?: return null
        if (value.op != "mov") return null
        val field = NativeValueFlow.memory(value.args.last()) ?: return null
        if (field.index != null || field.offset != 4L || field.bytes != 4) return null
        val owner = flow.pointer(value.address, NativeValueFlow.Location.Register(field.base)) ?: return null
        val coder = definition(address, "rcx") ?: return null
        if (coder.op !in setOf("movsx", "movzx")) return null
        val coderField = NativeValueFlow.memory(coder.args.last()) ?: return null
        // String.value is at +4, hash at +8, and the compact-string coder byte at +12.
        if (coderField.index != null || coderField.offset != 12L || coderField.bytes != 1) return null
        if (flow.pointer(coder.address, NativeValueFlow.Location.Register(coderField.base)) != owner) return null
        return Result(owner, address)
    }
}
