package io.vlinx.image.analyzer.ir1.variable

import io.vlinx.image.analyzer.ir1.analysis.Expression
import io.vlinx.image.analyzer.util.NumberUtils


/**
 * @author vlinx <vlinx@vlinx.io>
 * @create 2023-02-02
 * @version 1.0.0
 */

class Field(
    override val ivar: IVariable,
    override var index: Expression,
    override var type: String,
    override var name: String = ""
) :
    IVariableItem {

    override var removable: Boolean = false

    init {
        // GraalVM native image 压缩指针下普通对象的布局: hub 4 字节, 其后是第一个字段,
        // 即 Constants.FIRST_FIELD_OFFSET。此处原先按 12 计算，导致偏移 4 的第一个字段
        // (如 String.value) 算成 -8，随后被负偏移判定整条丢弃。
        // 偏移 4 是实测确认的: SVMHeapScanner.readStringValue 正是按它读出字符串内容。
        calcIndex(io.vlinx.image.analyzer.constants.Constants.FIRST_FIELD_OFFSET)
        if (!NumberUtils.isValidNumber(index)) this.removable = true
        if (NumberUtils.isValidNumber(index) && NumberUtils.toInt(index) < 0) this.removable = true
    }

    override fun toString(): String {

        if (this.index.items.size > 1) {
            return "$ivar.f_($index)"
        }

        return "$ivar.f_$index"
    }
}