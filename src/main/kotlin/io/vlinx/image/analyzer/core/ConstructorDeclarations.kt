package io.vlinx.image.analyzer.core

/** Once a native constructor needs the full pipeline, or that pipeline has
 * recovered its body, a simplified model cannot overwrite the full result. */
internal class ConstructorDeclarations {
    private val full = HashSet<Pair<String, Long>>()
    private val bodies = HashMap<Pair<String, Long>, String>()
    private val parameters = HashMap<Pair<String, Long>, List<String>>()

    fun requireFull(owner: String, target: Long): Boolean {
        val key = owner to target
        if (!full.add(key)) return false
        bodies.remove(key)
        parameters.remove(key)
        return true
    }

    fun get(owner: String, target: Long): String? = bodies[owner to target]

    fun record(owner: String, target: Long, body: String, fromFullPipeline: Boolean, params: List<String> = emptyList()): Boolean {
        val key = owner to target
        if (!fromFullPipeline && key in full) return false
        if (fromFullPipeline) full.add(key)
        val signatureChanged = parameters.put(key, params.toList()) != params
        return bodies.put(key, body) != body || signatureChanged
    }

    fun forOwner(owner: String, access: (List<String>) -> String = { "" }): Set<String> =
        bodies.filterKeys { it.first == owner }.mapTo(linkedSetOf()) { (key, body) ->
            // Resolve access at declaration time, including observations made
            // after this body was recovered. Do not rewrite the constructor body.
            val modifier = access(parameters.getValue(key))
            val head = owner.substringAfterLast('.') + "("
            when {
                modifier.isEmpty() -> body
                body.startsWith(head) -> modifier + body
                else -> {
                    val idx = body.indexOf("\n$head")
                    if (idx >= 0 && body.substring(0, idx).lineSequence().all { it.startsWith("@") }) {
                        body.substring(0, idx + 1) + modifier + body.substring(idx + 1)
                    } else body
                }
            }
        }
}
