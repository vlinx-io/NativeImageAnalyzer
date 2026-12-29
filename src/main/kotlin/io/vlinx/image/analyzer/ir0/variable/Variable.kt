package io.vlinx.image.analyzer.ir0.variable

import io.vlinx.image.analyzer.binfile.block.Block
import io.vlinx.image.analyzer.ir0.operand.*
import io.vlinx.image.analyzer.util.LEByteUtils
import io.vlinx.image.analyzer.util.NumberUtils

/**
 * @author vlinx <vlinx@vlinx.io>
 * @create 2022-08-21
 * @version 1.0.0
 */

class Variable(val location: Operand, val block: Block) {

    companion object {
        val VAR_PREFIX = "var"
        val VAR_REGEX = Regex("$VAR_PREFIX@\\[.*?\\]")

        fun getLocation(varStr: String): String {
            return varStr.removePrefix("$VAR_PREFIX@[").removeSuffix("]")
        }
    }

    private var varStr = ""
    private var immediate: Boolean = false

    init {
        initVarStr()
    }

    override fun equals(other: Any?): Boolean {
        if (other !is Variable) {
            return false
        }
        return this.toString() == other.toString()
    }

    // HashMap使用hash值来那寻找对象，要保证不同的对象实例可以作为同一个key,要让hash值相同
    override fun hashCode(): Int {
        return this.toString().hashCode()
    }

    private fun initVarStr() {
        this.varStr = when (location) {

            // 寄存器直接返回寄存器名称，不添加var@前缀
            is RegOperand -> {
                location.topReg
            }

            is PointerOperand -> {

                if (location.addr is ImmOperand) {
                    this.immediate = true
                }

                "$VAR_PREFIX@[$location]"
            }

            is ImmOperand -> {
                this.immediate = true
                location.toString()
            }

            is VarStrOperand -> {
                if (location.block.method.analyzer.dataRegisters.contains(location.toString())) {
                    location.toString()
                } else {
                    val regex = Regex("$VAR_PREFIX@\\[.*?\\]")
                    if (regex.matches(location.toString())) {
                        location.toString()
                    } else {
                        "$VAR_PREFIX@[$location]"
                    }
                }
            }

            else -> throw Exception("Unknown variable from location: $location")
        }

        // 处理var@[var@[tlab_0]]这种情况， TODO 补充下这种情况出现的原因
        // 使用字符串操作代替正则，避免深层嵌套变量名导致正则引擎栈溢出
        if (this.varStr.startsWith("${VAR_PREFIX}@[${VAR_PREFIX}@[") && this.varStr.endsWith("]]")) {
            this.varStr = this.varStr.removePrefix("$VAR_PREFIX@[").removeSuffix("]")
        }

        // 在这里做处理，把location中的-8&都去掉
        this.varStr = this.varStr.replace(" ", "").replace("(-8)", "-8").replace("-8&", "")
    }

    override fun toString(): String {
        return this.varStr
    }

    fun calcImmediate(float: Boolean): Any? {
        if (!this.immediate) {
            return this
        }

        if (this.location is ImmOperand) {
            return this.location.toString()
        }

        if (this.location is PointerOperand && this.location.addr is ImmOperand) {
            val addr = NumberUtils.toLong(this.location.addr.toString())
            val length = this.location.pointerSize()
            val data = this.block.method.binaryFile.readMemory(addr, length)
            if (float) {
                if (length == 8) {
                    return LEByteUtils.toDouble(data)
                } else {
                    return LEByteUtils.toFloat(data)
                }
            } else {
                if (length == 8) {
                    return LEByteUtils.toLong(data)
                } else {
                    return LEByteUtils.toInt(data)
                }
            }
        }

        return this

    }


}