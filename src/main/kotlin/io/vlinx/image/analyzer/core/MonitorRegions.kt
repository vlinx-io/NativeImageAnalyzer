package io.vlinx.image.analyzer.core

/** Recover structured monitors from proved native enter/exit pairs. Split at
 * each operation and preserve all phi copies before contracting a lock region.
 * Distinct exits dispatch only after Java has released the monitor. */
internal object MonitorRegions {
    private data class Node(var body: List<JStmt>, var term: Structurer.Term)

    fun structure(entry: Long, nodes: Set<Long>, emitter: Structurer.Emitter,
                  sameObject: (Long, Long) -> Boolean): List<JStmt> {
        fun fail(message: String): Nothing = throw CorePipeline.Unsupported("monitor region: $message")
        val graph = linkedMapOf<Long, Node>()
        var serial = Long.MAX_VALUE
        fun fresh(): Long { while (serial in nodes || serial in graph) serial--; return serial-- }
        fun edge(from: Long, to: Long): Long {
            if (to !in nodes) fail("edge leaves known graph")
            val copy = emitter.edge(from, to)
            if (copy.isEmpty()) return to
            return fresh().also { graph[it] = Node(copy, Structurer.Term.Goto(to)) }
        }
        for (id in nodes) {
            var at = id
            val body = arrayListOf<JStmt>()
            for (statement in emitter.body(id)) {
                if (statement !is JStmt.Monitor) { body.add(statement); continue }
                val operation = fresh(); val after = fresh()
                graph[at] = Node(body.toList(), Structurer.Term.Goto(operation)); body.clear()
                graph[operation] = Node(listOf(statement), Structurer.Term.Goto(after))
                at = after
            }
            val term = when (val t = emitter.terminator(id)) {
                is Structurer.Term.Goto -> Structurer.Term.Goto(edge(id, t.target))
                is Structurer.Term.Cond -> Structurer.Term.Cond(t.cond, edge(id, t.taken), edge(id, t.fallthrough))
                is Structurer.Term.Exit -> t
            }
            graph[at] = Node(body.toList(), term)
        }
        fun successors(node: Node) = when (val t = node.term) {
            is Structurer.Term.Goto -> listOf(t.target)
            is Structurer.Term.Cond -> listOf(t.taken, t.fallthrough)
            is Structurer.Term.Exit -> emptyList()
        }
        fun operation(node: Node) = node.body.singleOrNull() as? JStmt.Monitor
        val states = hashMapOf<Long, List<Long>>()
        val entries = linkedMapOf<Long, Long>()
        val queue = ArrayDeque<Pair<Long, List<Long>>>()
        queue.add(entry to emptyList())
        while (queue.isNotEmpty()) {
            val (at, before) = queue.removeFirst()
            val prior = states[at]
            if (prior != null) {
                if (prior != before) fail("inconsistent lock stack at a control-flow join")
                continue
            }
            val node = graph[at] ?: fail("missing node")
            states[at] = before
            val op = operation(node)
            val after = when {
                op == null -> before
                op.enter -> {
                    if (op.site in before) fail("unbalanced repeated entry")
                    val other = entries.put(op.site, at)
                    if (other != null && other != at) fail("duplicated native entry")
                    before + op.site
                }
                else -> {
                    val acquired = before.lastOrNull() ?: fail("exit without entry")
                    if (!sameObject(acquired, op.site)) fail("exit object is not the acquired object")
                    before.dropLast(1)
                }
            }
            val next = successors(node)
            if (next.isEmpty() && after.isNotEmpty()) fail("method exit retains a monitor")
            next.forEach { queue.add(it to after) }
        }
        graph.keys.retainAll(states.keys)
        val declarations = arrayListOf<JStmt>()
        for ((site, at) in entries.entries.sortedByDescending { states.getValue(it.value).size }) {
            val root = graph.getValue(at)
            val op = operation(root) ?: fail("entry lost during contraction")
            val parent = states.getValue(at)
            val held = graph.keys.filterTo(linkedSetOf()) { site in states.getValue(it) }
            val exits = held.filter { id -> operation(graph.getValue(id))?.let {
                !it.enter && states.getValue(id).lastOrNull() == site
            } == true }
            if (exits.isEmpty()) fail("no proved exit")
            val targets = exits.associateWith { id ->
                (graph.getValue(id).term as? Structurer.Term.Goto)?.target ?: fail("exit is not isolated")
            }
            if (targets.values.any { it in held }) fail("exit remains inside its region")
            val destinations = targets.values.distinct()
            val index = declarations.size
            val selector = "nia\$monitorExit$index"
            val label = "nia\$monitorScope${entries.keys.indexOf(site)}"
            if (destinations.size > 1) declarations.add(JStmt.Declare("int", selector, "0"))
            val start = (root.term as? Structurer.Term.Goto)?.target ?: fail("entry is not isolated")
            if (start !in held) fail("empty or disconnected region")
            val inner = object : Structurer.Emitter {
                override fun body(node: Long): List<JStmt> = if (node in targets) {
                    if (destinations.size > 1) listOf(JStmt.Assign(selector, destinations.indexOf(targets.getValue(node)).toString())) else emptyList()
                } else graph.getValue(node).body
                override fun terminator(node: Long): Structurer.Term = if (node in targets)
                    Structurer.Term.Exit(listOf(JStmt.Break(label))) else graph.getValue(node).term
                override fun edge(from: Long, to: Long) = emptyList<JStmt>()
            }
            val innerSucc = held.associateWith { id ->
                if (id in targets) emptyList() else successors(graph.getValue(id)).also {
                    if (it.any { next -> next !in held }) fail("unproved region boundary")
                }
            }
            val inside = Structurer(start, innerSucc, inner).run()
            held.forEach { graph.remove(it); states.remove(it) }
            root.body = listOf(JStmt.Synchronized(op.reference, listOf(JStmt.Block(label, inside))))
            var dispatch = destinations.last()
            for (i in destinations.lastIndex - 1 downTo 0) {
                val id = fresh()
                graph[id] = Node(emptyList(), Structurer.Term.Cond("$selector == $i", destinations[i], dispatch))
                states[id] = parent
                dispatch = id
            }
            root.term = Structurer.Term.Goto(dispatch)
        }
        val output = object : Structurer.Emitter {
            override fun body(node: Long) = graph.getValue(node).body.also {
                if (it.any { statement -> statement is JStmt.Monitor }) fail("uncontracted operation")
            }
            override fun terminator(node: Long) = graph.getValue(node).term
            override fun edge(from: Long, to: Long) = emptyList<JStmt>()
        }
        return declarations + Structurer(entry, graph.mapValues { successors(it.value) }, output).run()
    }
}
