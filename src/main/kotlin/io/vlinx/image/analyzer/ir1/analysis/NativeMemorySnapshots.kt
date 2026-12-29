package io.vlinx.image.analyzer.ir1.analysis

import io.vlinx.image.analyzer.binfile.Method
import io.vlinx.image.analyzer.ir1.stmt.UnresolvedStmt

/** Retain a native load's saved value when IR0 has substituted its memory
 * expression into a later store. Re-reading memory after an aliasing store
 * changes swaps and similar updates. Run before register versioning.
 */
internal object NativeMemorySnapshots {
    fun source(flow: NativeValueFlow, at: Long, representedLoads: Set<Long>): String? {
        val store = flow.instructions[at] ?: return null
        if (store.op != "mov" || store.args.size != 2) return null
        val memory = NativeValueFlow.memory(store.args.first()) ?: return null
        if (memory.bytes != 4 || memory.base == "rsp") return null
        val operand = store.args.last()
        if (NativeScalarEntry.width(operand) != 4) return null
        val register = NativeValueFlow.register(operand) ?: return null
        val definitions = flow.reaching(at, register)
        if (definitions.isEmpty() || definitions.any { definition ->
                val load = flow.instructions[definition]
                definition !in representedLoads || load == null || load.op != "mov" ||
                    NativeValueFlow.register(load.args.first()) != register ||
                    NativeScalarEntry.width(load.args.first()) != 4 ||
                    NativeValueFlow.memory(load.args.last())?.let { it.bytes == 4 && it.base != "rsp" } != true
            }) return null
        return register.name
    }

    fun rewrite(method: Method) {
        val flow = NativeStaticInitialization.graph(method) ?: return
        val statements = method.getBlockNodes().flatMap { it.value.getStmts().asSequence().toList() }
        val loadPattern = Regex("^(\\w+) = unresolved@\\[\\[.+]]$")
        val loads = statements.filter { stmt ->
            val register = loadPattern.matchEntire(stmt.brief())?.groupValues?.get(1)
            register != null && NativeValueFlow.register(register) ==
                flow.instructions[stmt.insn.addr]?.args?.firstOrNull()?.let(NativeValueFlow::register)
        }.mapTo(HashSet()) { it.insn.addr }
        for (stmt in statements.filterIsInstance<UnresolvedStmt>()) {
            if (!stmt.brief().startsWith("unresolved@[[") || " = unresolved@[[" !in stmt.brief()) continue
            val register = source(flow, stmt.insn.addr, loads) ?: continue
            stmt.rewriteBrief(stmt.brief().substringBefore(" = ") + " = " + register)
        }
    }
}
