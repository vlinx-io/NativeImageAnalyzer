package io.vlinx.image.analyzer.binfile.scope

import io.vlinx.image.analyzer.binfile.block.BlockNode


/**
 * @author vlinx <vlinx@vlinx.io>
 * @create 2023-02-14
 * @version 1.0.0
 */

class Scope {
    val blockNodes = LinkedHashSet<BlockNode>()
    private val parents = LinkedHashSet<Scope>()
    private val children = LinkedHashSet<Scope>()

    val name: String
        get() = "scope_0x${blockNodes.firstOrNull()?.value?.addr?.toString(16)}"

    val addr: Long
        get() = this.blockNodes.first().value.addr

    fun addBlockNode(node: BlockNode) {
        this.blockNodes.add(node)
    }

    fun addChild(scope: Scope) {
        this.children.add(scope)
        scope.addParent(this)
    }

    fun addParent(scope: Scope) {
        this.parents.add(scope)
    }


    override fun toString(): String {
        return name
    }

    fun getChildren(): MutableIterator<Scope> {
        return this.children.iterator()
    }

    override fun hashCode(): Int {
        return toString().hashCode()
    }


}