package io.vlinx.image.analyzer.ir1.variable

import io.vlinx.image.analyzer.ir1.analysis.Expression
import io.vlinx.image.analyzer.util.NumberUtils

/**
 * @author vlinx <vlinx@vlinx.io>
 * @create 2023-02-05
 * @version 1.0.0
 */

interface IVariableItem : IVariable {
    val ivar: IVariable
    var index: Expression

    fun calcIndex(offset: Int) {
        for ((index, item) in this.index.items.withIndex()) {
            if (NumberUtils.isValidNumber(item.toString())) {
                this.index.items[index] = item as Long - offset
                break
            }
        }
    }
}