package io.vlinx.image.analyzer.core

/** Allocate every image array before wiring its elements, preserving sharing and cycles. */
internal class HeapArrayGraph(private val read: (Long) -> Node?) {
    sealed interface Item {
        data class Literal(val text: String) : Item
        data class Reference(val offset: Long) : Item
    }
    data class Node(val element: String, val items: List<Item>)
    private val nodes = LinkedHashMap<Long, Node>()

    fun include(root: Long): Node? {
        nodes[root]?.let { return it }
        val pending = LinkedHashMap<Long, Node>()
        val todo = ArrayDeque(listOf(root))
        while (todo.isNotEmpty()) {
            val offset = todo.removeFirst()
            if (offset in nodes || offset in pending) continue
            if (nodes.size + pending.size >= 4096) return null
            val node = read(offset) ?: return null
            pending[offset] = node
            for (item in node.items) if (item is Item.Reference) todo.add(item.offset)
        }
        nodes.putAll(pending)
        return nodes[root]
    }

    fun elementTypes() = nodes.values.mapTo(linkedSetOf()) { it.element }
    fun name(offset: Long) = "a_${offset.toString(16)}"

    fun declaration(): String = buildString {
        append("public static final class nia\$ArrayHeap {\n")
        for ((offset, node) in nodes) {
            val base = node.element.substringBefore('[')
            val dims = node.element.removePrefix(base)
            append("    public static final ${node.element}[] ${name(offset)} = new $base[${node.items.size}]$dims;\n")
        }
        append("    static {\n")
        for ((offset, node) in nodes) for ((index, item) in node.items.withIndex()) {
            val value = when (item) { is Item.Literal -> item.text; is Item.Reference -> name(item.offset) }
            append("        ${name(offset)}[$index] = $value;\n")
        }
        append("    }\n}")
    }
}
