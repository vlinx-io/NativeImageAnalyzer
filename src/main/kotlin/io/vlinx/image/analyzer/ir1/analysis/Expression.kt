package io.vlinx.image.analyzer.ir1.analysis


/**
 * @author vlinx <vlinx@vlinx.io>
 * @create 2023-02-09
 * @version 1.0.0
 */

class Expression(val items: ArrayList<Any>, val nativeType: String? = null) {

    override fun toString(): String {
        return toString(0)
    }

    private fun toString(depth: Int): String {
        if (depth > 32) return "..."
        val builder = StringBuilder()
        this.items.forEach {
            if (it is Expression) {
                builder.append(it.toString(depth + 1))
            } else {
                builder.append(it)
            }
        }
        return builder.toString()
    }

    fun extracted(): Expression {
        val items = ArrayList<Any>()

        for (item in this.items) {
            if (item is Expression) {
                items.addAll(item.extracted().items)
            } else {
                items.add(item)
            }
        }

        return Expression(items)

    }


}
