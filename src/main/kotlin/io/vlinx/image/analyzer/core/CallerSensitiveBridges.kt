package io.vlinx.image.analyzer.core

/** Public API calls whose native caller Class must survive user-method inlining.
 * A helper belongs to that exact class. An already emitted allocation must
 * initialize it first; introducing a new class initialization is not permitted. */
internal object CallerSensitiveBridges {
    fun name(api: CoreSignature): String {
        val key = api.owner + "." + api.name + api.descriptor
        val digest = java.security.MessageDigest.getInstance("SHA-256").digest(key.toByteArray(Charsets.UTF_8))
        return "nia\$caller\$" + digest.joinToString("") { "%02x".format(it.toInt() and 255) }
    }

    fun declaration(api: CoreSignature): String {
        check(api.isPublic && api.isStatic && api.returnType != "void" && api.descriptor.isNotEmpty())
        val parameters = api.params.mapIndexed { index, type -> "$type arg$index" }.joinToString()
        val arguments = api.params.indices.joinToString { "arg$it" }
        return "public static ${api.returnType} ${name(api)}($parameters) { return ${api.owner}.${api.name}($arguments); }"
    }

    class Members {
        private val declarations = linkedMapOf<String, MutableMap<String, String>>()
        fun record(owner: String, api: CoreSignature): Boolean {
            val members = declarations.getOrPut(owner) { linkedMapOf() }
            val name = name(api)
            val declaration = declaration(api)
            val previous = members[name]
            if (previous != null && previous != declaration)
                throw CorePipeline.Unsupported("caller bridge declaration collision")
            if (previous != null) return false
            members[name] = declaration
            return true
        }
        fun forOwner(owner: String): List<String> = declarations[owner].orEmpty().toSortedMap().values.toList()
    }

    fun initializedBefore(function: SsaFunction, target: CallSite, owner: String,
                          calls: Map<CallSite, CorePipeline.ResolvedCall>,
                          materialized: (CallSite) -> Boolean): Boolean = calls.values.any { call ->
        call.delegation == "alloc" && call.enumConstant == null && call.sig.owner == owner &&
            materialized(call.site) && successfulBefore(function, call.site, target)
    }

    /** Cut the witness's normal continuation, retaining every exceptional edge.
     * If the target remains reachable, an allocation need not have succeeded.
     * Keeping handlers of later calls too is deliberately conservative. */
    fun successfulBefore(function: SsaFunction, witness: CallSite, target: CallSite): Boolean {
        fun location(site: CallSite): Pair<SsaBlock, Int>? = function.blocks.values.mapNotNull { block ->
            block.stmts.indexOfFirst { it is Stmt.Call && it.site === site }
                .takeIf { it >= 0 }?.let { block to it }
        }.singleOrNull()
        val (before, beforeIndex) = location(witness) ?: return false
        val (after, afterIndex) = location(target) ?: return false
        if (before === after) return beforeIndex < afterIndex
        val todo = ArrayDeque(listOf(function.entry))
        val seen = hashSetOf<Long>()
        while (todo.isNotEmpty()) {
            val address = todo.removeLast()
            if (!seen.add(address)) continue
            if (address == after.start) return false
            val block = function.blocks[address] ?: return false
            if (block === before) {
                todo.addAll(block.stmts.filterIsInstance<Stmt.Call>().flatMap { it.site.handlers })
            } else todo.addAll(block.succ)
        }
        return before.start in seen
    }
}
