package io.vlinx.image.analyzer.codegen

/** Exact, straight-line reference wrappers. Calls, branches, stores, exception
 * handlers and argument transformations outside this grammar are not erased.
 * The Caller token is an obligation for the native matcher, never a constant
 * which may simply be dropped from the private callee's argument list. */
internal object PlatformReferenceDelegation {
    sealed interface Value {
        data class Argument(val index: Int) : Value
        data object Null : Value
        data object Caller : Value
    }
    data class Step(val method: PlatformBytecode.Member, val callOffset: Int)
    data class Proof(val arguments: List<Value>, val steps: List<Step>)
    private data class Result(val proof: Proof)
    private val callerIntrinsic = PlatformBytecode.Member(
        "jdk.internal.reflect.Reflection", "getCallerClass", "()Ljava/lang/Class;")

    fun parameters(descriptor: String): List<String>? {
        if (!descriptor.startsWith('(')) return null
        var at = 1
        val result = arrayListOf<String>()
        while (at < descriptor.length && descriptor[at] != ')') {
            val start = at
            while (descriptor.getOrNull(at) == '[') at++
            if (descriptor.getOrNull(at) == 'L') {
                at = descriptor.indexOf(';', at).takeIf { it >= 0 }?.plus(1) ?: return null
            } else if (at > start && descriptor.getOrNull(at)?.let { it in "ZBCSIJFD" } == true) at++
            else return null
            result.add(descriptor.substring(start, at))
        }
        if (descriptor.getOrNull(at) != ')' || descriptor.getOrNull(at + 1) !in setOf('L', '[')) return null
        return result
    }

    fun prove(owner: String, root: PlatformBytecode.Method, terminal: PlatformBytecode.Member,
              methods: List<PlatformBytecode.Method>): Proof? {
        if (root.access and 9 != 9 || terminal.owner != owner) return null
        val inputs = parameters(root.descriptor) ?: return null
        val leafInputs = parameters(terminal.descriptor) ?: return null
        if (root.descriptor.substringAfter(')') != terminal.descriptor.substringAfter(')')) return null
        fun walk(method: PlatformBytecode.Method, values: List<Value>, active: Set<String>): Proof? {
            val key = method.name + method.descriptor
            if (key in active || active.size >= 8 || method.access and 8 == 0 ||
                method.access and (0x20 or 0x100 or 0x400) != 0 || method.hasExceptionHandlers) return null
            if (parameters(method.descriptor)?.size != values.size) return null
            val stack = arrayListOf<Any>()
            for ((index, instruction) in method.instructions.withIndex()) when (instruction.opcode) {
                1 -> stack.add(Value.Null)
                25, in 42..45 -> stack.add(values.getOrNull(instruction.local ?: return null) ?: return null)
                184 -> {
                    val call = instruction.member ?: return null
                    if (call == callerIntrinsic) {
                        // Only the public entry obtains its immediate caller.
                        if (method !== root || active.isNotEmpty()) return null
                        stack.add(Value.Caller)
                        continue
                    }
                    val arity = parameters(call.descriptor)?.size ?: return null
                    if (stack.size < arity) return null
                    val arguments = stack.takeLast(arity).map { it as? Value ?: return null }
                    repeat(arity) { stack.removeAt(stack.lastIndex) }
                    val tail = if (call == terminal) Proof(arguments, emptyList()) else {
                        if (call.owner != owner) return null
                        val adapter = methods.singleOrNull { it.name == call.name && it.descriptor == call.descriptor }
                            ?: return null
                        walk(adapter, arguments, active + key) ?: return null
                    }
                    stack.add(Result(tail.copy(steps = listOf(Step(
                        PlatformBytecode.Member(owner, method.name, method.descriptor), instruction.offset)) + tail.steps)))
                }
                176 -> {
                    if (index != method.instructions.lastIndex || stack.size != 1) return null
                    return (stack.single() as? Result)?.proof
                }
                else -> return null
            }
            return null
        }
        val proof = walk(root, inputs.indices.map { Value.Argument(it) }, emptySet()) ?: return null
        if (proof.arguments.size != leafInputs.size ||
            proof.arguments.filterIsInstance<Value.Argument>().map { it.index }.toSet() != inputs.indices.toSet()) return null
        for ((value, type) in proof.arguments.zip(leafInputs)) when (value) {
            is Value.Argument -> if (inputs[value.index] != type) return null
            Value.Caller -> if (type != "Ljava/lang/Class;") return null
            Value.Null -> {}
        }
        return proof
    }
}
