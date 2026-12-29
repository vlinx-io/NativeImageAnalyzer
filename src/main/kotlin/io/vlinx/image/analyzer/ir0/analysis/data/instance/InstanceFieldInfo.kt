package io.vlinx.image.analyzer.ir0.analysis.data.instance

import io.vlinx.image.analyzer.constants.Constants
import io.vlinx.image.analyzer.util.NumberUtils


/**
 * @author:  vlinx (vlinx@vlinx.io)
 * @date:    2024/3/24
 */

open class InstanceFieldInfo(val instance: InstanceInfo, val fieldOffset: Any, className: String) :
    InstanceInfo(0, 0, className) {

    override fun toString(): String {
        stringLengthCall()?.let { return it }
        return "$instance.f[$fieldOffset]"
    }

    /**
     * 把 `String.value.length` 这种两层偏移读取还原成 `str.length()`。
     *
     * GraalVM native image 里 String 没有独立的长度字段，`length()` 编译成两次内存读取：
     * 先读 String 偏移 4 处的 byte[] value 引用，再读该数组偏移 4 处的 length。
     * 这两个偏移都是实测确认的 —— SVMHeapScanner.readStringValue 正是靠它们读出字符串内容。
     *
     * 形状不完全吻合时返回 null，按原样输出偏移，不做猜测。
     *
     * 注意这里只处理 String 长度这一种形状。数组下标的还原留在代码生成阶段完成，
     * 那里能拿到数组变量名；在此处提前改写反而会让后续规则失配、丢掉下标。
     */
    private fun stringLengthCall(): String? {
        if (constantOffset(fieldOffset) != Constants.ARRAY_LENGTH_LENGTH.toLong()) return null

        val valueField = instance as? InstanceFieldInfo ?: return null
        if (constantOffset(valueField.fieldOffset) != Constants.FIRST_FIELD_OFFSET.toLong()) return null

        val owner = valueField.instance
        if (!isStringTyped(owner)) return null

        return "$owner.length()"
    }

    private fun constantOffset(raw: Any): Long? {
        if (raw is Long) return raw
        if (raw is Int) return raw.toLong()
        val text = raw.toString()
        return if (NumberUtils.isValidNumber(text)) NumberUtils.toLong(text) else null
    }

    /** 判断实例的静态类型是否为 java.lang.String，兼容 Lxxx; 描述符写法。 */
    private fun isStringTyped(target: InstanceInfo): Boolean {
        if (target is StringInstanceInfo) return true
        val descriptor = when (target) {
            is ClassInstanceInfo -> target.name
            else -> target.className
        }
        val normalized = descriptor.replace('/', '.').removePrefix("L").removeSuffix(";")
        return normalized == Constants.CLASS_STRING
    }
}
