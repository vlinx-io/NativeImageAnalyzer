package io.vlinx.image.analyzer.ir1.analysis

/** Whether bits 32..63 are unobserved until a full register overwrite. */
internal object NativeRegisterUpperBits {
    fun unused(flow: NativeValueFlow, start: Long, register: String,
               callInputs: (Long) -> Set<String>?): Boolean {
        return unused(flow, start, register, callInputs) { false }
    }

    fun unused(flow: NativeValueFlow, start: Long, register: String,
               callInputs: (Long) -> Set<String>?, tailReturn: (Long) -> Boolean): Boolean {
        val todo = ArrayDeque<Long>();todo.add(start);val seen=hashSetOf<Long>()
        while(todo.isNotEmpty()) {
            val at=todo.removeLast();if(!seen.add(at))continue
            val i=flow.instructions[at]?:return false
            val effect=InsnWriteEffects.of(i.mnemonic,i.operands,false)?:return false
            // Address-shaped NOP operands do not read the address register.
            if(i.op=="nop") { todo.addAll(flow.successors[at].orEmpty());continue }
            if(i.op=="call") {
                val target=NativeValueFlow.number(i.args[0])?:return false
                val inputs=callInputs(target)?:return false
                if(register in inputs)return false
                // A call not consuming this input may still preserve it. Only
                // an explicit subsequent overwrite can end the lifetime here.
            } else {
                if(i.op=="ret" && register in setOf("rax","xmm0"))return false
                if(i.op.startsWith("j") && NativeValueFlow.number(i.args[0]) !in flow.instructions) {
                    val target=NativeValueFlow.number(i.args[0])?:return false
                    if(register in setOf("rax","xmm0") || !tailReturn(target))return false
                }
                val writes=register in effect.writes
                val dest=i.args.firstOrNull()?.let(NativeValueFlow::register)?.name==register
                val overwrite=i.op in setOf("mov","movabs","movzx","movsx","movsxd","lea")
                for((n,operand) in i.args.withIndex()) {
                    if('[' in operand && Regex("\\b"+Regex.escape(register)+"\\b").containsMatchIn(operand))return false
                    if(NativeValueFlow.register(operand)?.name!=register)continue
                    if(n==0 && dest && writes && overwrite)continue
                    val width=NativeScalarEntry.width(operand)?:return false
                    if(width>4)return false
                }
                if(register in effect.reads && i.args.none { NativeValueFlow.register(it)?.name==register })return false
                val complete = i.op in setOf("mov", "movabs", "movzx", "movsx", "movsxd", "lea", "add", "sub", "and", "or", "xor", "imul", "neg", "inc", "dec")
                if(complete && writes && dest && NativeScalarEntry.width(i.args[0]) in setOf(4,8))continue
            }
            todo.addAll(flow.successors[at].orEmpty())
        }
        return true
    }
}
