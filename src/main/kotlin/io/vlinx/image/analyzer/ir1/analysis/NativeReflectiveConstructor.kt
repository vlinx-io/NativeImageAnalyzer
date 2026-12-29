package io.vlinx.image.analyzer.ir1.analysis

import io.vlinx.image.analyzer.binfile.BinaryFile

/** Follow the reflection object's native adapter and factory code pointers.
 * Field positions and adapter ABI come from the mapped implementation. */
internal object NativeReflectiveConstructor {
    data class Binding(val adapter: Long, val factory: Long, val arrayRegister: String, val targetRegister: String)
    fun at(binary: BinaryFile, constructor: Long, wrapper: Long): Binding? {
        if (binary.svmMapping().getMethodName(wrapper)?.substringBefore('(') != "java.lang.reflect.Constructor.newInstanceWithCaller") return null
        if (binary.heapObjectClassName(constructor) != "java.lang.reflect.Constructor") return null
        val native = NativeStaticInitialization.graph(binary, wrapper) ?: return null
        val flow = NativeValueFlow.create(native.instructions.values.toList(), entryArguments = true,
            exceptionTargets = native.exceptionTargets, terminatingCalls = native.terminatingCalls,
            preservedCalls = native.preservedCalls) ?: return null
        val owner = NativeValueFlow.Pointer(setOf(NativeValueFlow.Origin.Argument("rdi")), NativeValueFlow.Encoding.ADDRESS)
        fun codePointer(at: Long, operand: String): Long? {
            val roots = NativeScalarFlow(flow).wordDefinitions(at, operand) ?: return null
            return roots.map { root ->
                val load = flow.instructions[root.address] ?: return null
                if (load.op != "mov") return null
                val memory = NativeValueFlow.memory(load.args.last()) ?: return null
                if (memory.base != "r14" || memory.index == null || memory.scale != 8 || memory.bytes != 8 || memory.offset < 0) return null
                val field = NativeFieldRead.scalar(flow, load.address, memory.index, owner) ?: return null
                if (field.bytes != 4) return null
                val accessor = binary.readHeapReference(constructor, field.offset) ?: return null
                if (binary.heapObjectClassName(accessor) != "com.oracle.svm.core.reflect.SubstrateConstructorAccessor") return null
                binary.readHeapCodePointer(accessor, memory.offset) ?: return null
            }.distinct().singleOrNull()
        }
        val indirect = flow.instructions.values.filter { it.op == "call" && NativeValueFlow.register(it.args.first()) != null }
        if (indirect.isEmpty()) return null
        val general = listOf("rdi", "rsi", "rdx", "rcx", "r8", "r9")
        return indirect.map { call ->
            val adapter = codePointer(call.address, call.args.first()) ?: return null
            val targets = general.mapNotNull { register -> codePointer(call.address, register)?.takeIf {
                binary.svmMapping().getMethodInfo(it)?.className == "com.oracle.svm.core.code.FactoryMethodHolder"
            }?.let { register to it } }
            val (register, target) = targets.singleOrNull() ?: return null
            val arrays = general.filter { NativeScalarEntry.register(flow, call.address, it, 8) == "rsi" }
            Binding(adapter, target, arrays.singleOrNull() ?: return null, register)
        }.distinct().singleOrNull()
    }
}
