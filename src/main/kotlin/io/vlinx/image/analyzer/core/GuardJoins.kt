package io.vlinx.image.analyzer.core

/** Preserve a type test at a join only when every incoming edge proves it for
 * the same value, or for the corresponding input of a phi in that join. */
internal object GuardJoins {
    data class Fact(val value: Expr, val type: String, val equal: Boolean)

    /** A phi input is evaluated after its predecessor's branch. The positive
     * edge bounds that input only, not the other incoming values at the join. */
    fun inputBound(value: Expr, predecessor: Long, successor: Long,
                   edges: Map<Pair<Long, Long>, Fact>, normalize: (Expr) -> Expr): String? {
        val fact = edges[predecessor to successor]?.takeIf { it.equal } ?: return null
        return fact.type.takeIf { normalize(fact.value) == normalize(value) }
    }

    /** A proved reference representation group supplies a safe fallback bound,
     * not the final type after a checked phi edge. Every non-null input must
     * retain either its own positive proof or that fallback. In particular a
     * nonzero image word is not a neutral integer constant here. */
    fun referenceInputBounds(inputs: Map<Long, Expr>, fallback: String,
                             isNull: (Expr) -> Boolean,
                             proof: (Long, Expr) -> String?): Set<String> =
        inputs.mapNotNullTo(linkedSetOf()) { (predecessor, value) ->
            if (isNull(value)) null else proof(predecessor, value) ?: fallback
        }

    /** Every incoming path must bound the same value, or its corresponding phi input. */
    fun positiveBounds(predecessors: Collection<Long>, phis: List<SsaValue>,
                       facts: Map<Long, Map<Expr, Set<String>>>, normalize: (Expr) -> Expr): Map<Expr, Set<String>> {
        if (predecessors.isEmpty() || predecessors.any { it !in facts }) return emptyMap()
        val incoming = predecessors.map { facts.getValue(it) }
        val out = LinkedHashMap<Expr, Set<String>>()
        for (value in incoming.first().keys) {
            if (incoming.all { it[value]?.isNotEmpty() == true }) out[value] = incoming.flatMap { it.getValue(value) }.toSet()
        }
        for (phi in phis) {
            val inputs = phi.phiInputs ?: continue
            val types = predecessors.map { pred -> inputs[pred]?.let(normalize)?.let { facts.getValue(pred)[it] } }
            if (types.all { !it.isNullOrEmpty() }) out[normalize(Expr.Use(phi))] = types.filterNotNull().flatten().toSet()
        }
        return out
    }

    /** Like `positiveBounds`, but preserves union `{null} U types` when some predecessors prove `null`. */
    fun nullablePositiveBounds(
        predecessors: Collection<Long>,
        phis: List<SsaValue>,
        facts: Map<Long, Map<Expr, Set<String>>>,
        isNullEdge: (Long, Expr) -> Boolean,
        isNullConst: (Expr) -> Boolean,
        normalize: (Expr) -> Expr
    ): Map<Expr, Set<String>> {
        if (predecessors.isEmpty() || predecessors.any { it !in facts }) return emptyMap()
        val incoming = predecessors.associateWith { facts.getValue(it) }
        val candidates = incoming.values.flatMapTo(linkedSetOf()) { it.keys }
        val out = LinkedHashMap<Expr, Set<String>>()
        for (value in candidates) {
            val collected = LinkedHashSet<String>()
            var ok = true
            for (pred in predecessors) {
                val types = incoming.getValue(pred)[value]
                if (!types.isNullOrEmpty()) collected.addAll(types)
                else if (!isNullEdge(pred, value)) { ok = false; break }
            }
            if (ok && collected.isNotEmpty()) out[value] = collected
        }
        for (phi in phis) {
            val inputs = phi.phiInputs ?: continue
            val collected = LinkedHashSet<String>()
            var ok = true
            for (pred in predecessors) {
                val input = inputs[pred]
                if (input == null) { ok = false; break }
                val norm = normalize(input)
                val types = incoming.getValue(pred)[norm]
                if (!types.isNullOrEmpty()) collected.addAll(types)
                else if (!isNullConst(input) && !isNullEdge(pred, norm)) { ok = false; break }
            }
            if (ok && collected.isNotEmpty()) out[normalize(Expr.Use(phi))] = collected
        }
        return out
    }

    fun merge(predecessors: Collection<Long>, phis: List<SsaValue>, edges: Map<Long, Fact>,
              normalize: (Expr) -> Expr): Map<Expr, Pair<String, Boolean>> {
        if (predecessors.isEmpty()) return emptyMap()
        val incoming = predecessors.map { pred -> pred to (edges[pred] ?: return emptyMap()) }
        val guard = incoming.map { it.second.type to it.second.equal }.distinct().singleOrNull() ?: return emptyMap()
        val out = LinkedHashMap<Expr, Pair<String, Boolean>>()
        incoming.map { normalize(it.second.value) }.distinct().singleOrNull()?.let { out[it] = guard }
        for (phi in phis) {
            val inputs = phi.phiInputs ?: continue
            if (incoming.all { (pred, fact) -> inputs[pred]?.let(normalize) == normalize(fact.value) })
                out[Expr.Use(phi)] = guard
        }
        return out
    }

    /** A join of positive exact hub tests proves a finite set of possible runtime
     * classes. Every predecessor must prove the corresponding object; an absent
     * or negative test cannot establish such a bound. */
    fun alternatives(predecessors: Collection<Long>, phis: List<SsaValue>, edges: Map<Long, Fact>,
                     normalize: (Expr) -> Expr): Map<Expr, Set<String>> {
        if (predecessors.isEmpty()) return emptyMap()
        val incoming = predecessors.map { pred -> pred to (edges[pred]?.takeIf { it.equal } ?: return emptyMap()) }
        val types = incoming.map { it.second.type }.toSet()
        val out = LinkedHashMap<Expr, Set<String>>()
        incoming.map { normalize(it.second.value) }.distinct().singleOrNull()?.let { out[it] = types }
        for (phi in phis) {
            val inputs = phi.phiInputs ?: continue
            if (incoming.all { (pred, fact) -> inputs[pred]?.let(normalize) == normalize(fact.value) })
                out[Expr.Use(phi)] = types
        }
        return out
    }

}
