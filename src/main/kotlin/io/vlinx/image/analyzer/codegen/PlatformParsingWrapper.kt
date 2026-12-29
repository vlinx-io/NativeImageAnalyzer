package io.vlinx.image.analyzer.codegen

import io.vlinx.image.analyzer.binfile.Method
import io.vlinx.image.analyzer.ir0.insn.CallInsn
import io.vlinx.image.analyzer.ir1.analysis.*

/** Recover an inlined boxed parsing wrapper from its exact platform bytecode and line table. */
internal object PlatformParsingWrapper {
    data class Proof(val callee: String, val wrapper: String, val arguments: Int)
    fun at(method: Method, call: CallInsn): Proof? {
        return at(method, call.addr, call.getMethodName().substringBefore('('))
    }
    fun at(method: Method, address: Long, callee: String): Proof? {
        val owner = callee.substringBeforeLast('.')
        val primitive = when(callee) { "java.lang.Integer.parseInt" -> "I"; "java.lang.Long.parseLong" -> "J"; else -> return null }
        val instruction = method.getAsmInsnByIndex(method.getIndexOfAsmInsn(address)) ?: return null
        val frame = (method.getInlineStackAt(address) ?: method.binaryFile.svmMapping().getInlineStack(address + instruction.size))?.firstOrNull() ?: return null
        if (frame.className != owner || frame.methodName != "valueOf" || frame.sourceLineNumber < 0) return null
        val boxed = "L${owner.replace('.', '/')};"
        val m = PlatformBytecode.methods(owner).filter { it.name == "valueOf" && it.access and 9 == 9 &&
            frame.sourceLineNumber in it.sourceLines && it.descriptor in setOf("(Ljava/lang/String;)$boxed", "(Ljava/lang/String;I)$boxed") }.singleOrNull() ?: return null
        val insns = m.instructions
        if (insns.size != 5 || insns[0].opcode != 42 || insns[2].opcode != 184 || insns[3].opcode != 184 || insns[4].opcode != 176) return null
        if (insns[2].member != PlatformBytecode.Member(owner, callee.substringAfterLast('.'), "(Ljava/lang/String;I)$primitive") ||
            insns[3].member != PlatformBytecode.Member(owner, "valueOf", "($primitive)$boxed")) return null
        val arguments = if (m.descriptor == "(Ljava/lang/String;)$boxed") {
            val radix = insns[1].intConstant ?: return null
            val flow = NativeStaticInitialization.graph(method) ?: return null
            val actual = NativeScalarFlow(flow).value(address, "esi") ?: return null
            if (actual.atom != null || actual.offset != radix) return null
            1
        } else {
            if (insns[1].opcode != 27) return null
            2
        }
        return Proof(callee, "$owner.valueOf", arguments)
    }
}
