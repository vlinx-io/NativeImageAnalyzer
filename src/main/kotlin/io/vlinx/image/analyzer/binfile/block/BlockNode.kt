package io.vlinx.image.analyzer.binfile.block

/**
 * @author vlinx <vlinx@vlinx.io>
 * @create 2022-08-25
 * @version 1.0.0
 */

open class BlockNode(val value: Block) {

    var loopHeader = false
    val loopRoutes = LinkedHashMap<BlockNode, ArrayList<BlockNode>>()
    val inputs = LinkedHashSet<BlockNode>()

    override fun toString(): String {
        return this.value.toString()
    }

    open fun getIR1(level: Int, breif: Boolean): String {
        var tab = ""
        for (i in 0 until level) {
            tab += "\t"
        }

        val builder = StringBuilder()
        val blockStr = this.value.getIR1(breif)
        blockStr.lines().forEach { if (it.isNotBlank()) builder.appendLine("$tab$it") }

        return builder.toString()
    }

    open fun getIR0(brief: Boolean, showRemovable: Boolean, level: Int): String {
        var tab = ""
        for (i in 0 until level) {
            tab += "\t"
        }

        val builder = StringBuilder()
        val blockStr = this.value.getIR0(brief, showRemovable)
        blockStr.lines().forEach { if (it.isNotBlank()) builder.appendLine("$tab$it") }

        return builder.toString()
    }

    fun getUpdatedNode(): BlockNode {
        // 如果是while或者if节点，说明已经处理过，则不需要更新，同时也避免while节点被if节点覆盖
        if (this is WhileBlockNode || this is IfBlockNode) {
            return this
        }

        this.value.method.getBlockNode(this.value.addr)?.let { return it }

        return this;
    }
}