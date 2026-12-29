package io.vlinx.image.analyzer.core

import io.vlinx.image.analyzer.codegen.PlatformBytecode as B

/** A native constructor witness must also denote a JDK body that only builds
 * private state. In particular, folded static reads are not evidence that the
 * JVM constructor would observe the same mutable/environment-dependent value. */
internal object PlatformConstructionPurity {
    fun prove(owner: String, methods: (String) -> List<B.Method>?): Boolean = prove(owner, methods) { null }

    fun prove(
        owner: String,
        methods: (String) -> List<B.Method>?,
        fields: (String) -> List<B.Field>?
    ): Boolean {
        val active = hashSetOf<String>()
        val complete = hashSetOf<String>()
        fun setter(member: B.Member): Boolean {
            val method = methods(member.owner)?.singleOrNull { it.name == member.name && it.descriptor == member.descriptor }
                ?: return false
            if (method.access and 16 == 0 || method.access and (8 or 32 or 256 or 1024) != 0 || method.hasExceptionHandlers) return false
            val sig = Signatures.fromDescriptor(member.owner, member.name, member.descriptor, false, false)
            if (sig.returnType != "void" || sig.params.size != 1 || sig.params.single() in ProgramFacts.PRIMITIVE) return false
            val code = method.instructions
            if (code.map { it.opcode } != listOf(42, 43, 181, 177)) return false
            val field = code[2].member ?: return false
            return field.owner == member.owner && member.descriptor == "(${field.descriptor})V"
        }
        fun constructor(type: String): Boolean {
            if (type in complete) return true
            if (!active.add(type)) return false
            val method = methods(type)?.singleOrNull { it.name == "<init>" && it.descriptor == "()V" } ?: return false
            if (method.access and (8 or 32 or 256 or 1024) != 0 || method.hasExceptionHandlers ||
                method.instructions.lastOrNull()?.opcode != 177) return false
            for (instruction in method.instructions.dropLast(1)) when (instruction.opcode) {
                42, 89, 187, 189 -> {} // this, dup, new, anewarray; no external references
                181 -> if (instruction.member == null) return false
                183 -> {
                    val target = instruction.member ?: return false
                    if (target.name != "<init>" || target.descriptor != "()V" || !constructor(target.owner)) return false
                }
                178 -> {
                    val field = instruction.member ?: return false
                    val meta = fields(field.owner)?.singleOrNull {
                        it.name == field.name && it.descriptor == field.descriptor
                    } ?: return false
                    if ((meta.access and 0x0018) != 0x0018) return false
                }
                182 -> if (instruction.member?.let(::setter) != true) return false
                else -> if (instruction.intConstant == null && instruction.floatBits == null) return false
            }
            active.remove(type); complete.add(type)
            return true
        }
        return constructor(owner)
    }
}
