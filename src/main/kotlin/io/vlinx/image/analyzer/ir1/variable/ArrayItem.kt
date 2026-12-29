package io.vlinx.image.analyzer.ir1.variable

import io.vlinx.image.analyzer.ir1.analysis.Expression
import io.vlinx.image.analyzer.util.NumberUtils


/**
 * @author vlinx <vlinx@vlinx.io>
 * @create 2023-02-02
 * @version 1.0.0
 */

class ArrayItem(
    override val ivar: ArrayInstance,
    override var index: Expression,
    override var type: String,
    override var name: String = ""
) : IVariableItem {

    override var removable: Boolean = false

    var length = false

    companion object {
        /** 数组元素数据相对对象起始的偏移: hub(4) + length(4) */
        const val ARRAY_BASE_OFFSET = 8
    }

    init {
        // GraalVM native image 压缩指针下的数组布局: hub 4 字节 + length 4 字节,
        // 元素数据从偏移 8 开始。此处原先按 16 计算(HotSpot 未压缩指针时的对象头大小),
        // 导致第 0 个元素算成 -8、length 字段算成 -12, 随后被当作负索引整条丢弃。
        // 下面判定 length 用的 -4 正是按 8 推出来的(4 - 8), 两处假设本就自相矛盾。
        calcIndex(ARRAY_BASE_OFFSET)
        if (NumberUtils.isValidNumber(index) && NumberUtils.toInt(index) == -4) {
            length = true
        }

        // 数组长度字段的类型是 int，与元素类型无关
        this.type = if (length) "int" else ivar.type.removeSuffix("[]")

        // 减掉基址后拿到的还是字节偏移，要按元素宽度折回下标:
        // int[] 的偏移 8/12/16 分别是第 0/1/2 个元素。不折算的话
        // 下标会以字节数的形式出现(如 arr[8] 实为 arr[2])。
        // 符号索引在数据流分析阶段已折算成下标，这里只处理常量。
        if (!length && NumberUtils.isValidNumber(index)) {
            val width = elementWidth(this.type)
            val byteOffset = NumberUtils.toLong(index)
            if (width > 1 && byteOffset > 0 && byteOffset % width == 0L) {
                this.index = Expression(arrayListOf<Any>(byteOffset / width))
            }
        }

        if (NumberUtils.isValidNumber(index) && NumberUtils.toInt(index) < 0 && !length) this.removable = true
    }

    /** 元素宽度(字节)。引用类型在压缩指针下占 4 字节。 */
    private fun elementWidth(elementType: String): Long = when (elementType) {
        "byte", "boolean" -> 1L
        "char", "short" -> 2L
        "int", "float" -> 4L
        "long", "double" -> 8L
        else -> 4L
    }

    override fun toString(): String {

        if (length) {
            return "$ivar.length"
        }

        return "$ivar[$index]"
    }


}