package io.vlinx.image.analyzer.ir0.operand

import io.vlinx.image.analyzer.ir0.analysis.Expression
import io.vlinx.image.analyzer.binfile.block.Block
import io.vlinx.image.analyzer.util.NumberUtils
import javax.swing.text.html.HTML.Attribute.N


/**
 * @author vlinx <vlinx@vlinx.io>
 * @create 2022-08-21
 * @version 1.0.0
 */

/*
    PointerOperand用于从内存中读取或写入实际的值
 */
class PointerOperand(opStr: String, block: Block) : Operand(opStr, block) {

    var ptrType: Type

    /*
    addr的类型:
    1. REG
    2. EXPR
    3. IMM
    */
    var addr: Operand

    enum class Type(val s: String) {
        BYTE("byte"), WORD("word"), DWORD("dword"), QWORD("qword"), XMMWORD("xmmword");

        override fun toString(): String {
            return this.s
        }
    }

    init {
        // 从字符符串中提取指针类型
        ptrType = if (opStr.lowercase().startsWith("byte ptr")) {
            Type.BYTE
        } else if (opStr.lowercase().startsWith("word ptr")) {
            Type.WORD
        } else if (opStr.lowercase().startsWith("dword ptr")) {
            Type.DWORD
        } else if (opStr.lowercase().startsWith("qword ptr")) {
            Type.QWORD
        } else if (opStr.toLowerCase().startsWith("xmmword ptr")) {
            Type.XMMWORD
        } else {
            throw Exception("Illegal pointer $opStr")
        }

        val index = opStr.indexOf('[')

        // 前闭后开，取出[addr]中的addr
        val addrStr = opStr.substring(index + 1, opStr.length - 1)
        this.addr = block.parseOperand(addrStr)

        if (addr !is RegOperand && addr !is ExprOperand && addr !is ImmOperand) {
            throw Exception("Invalid addr operand of pointer: $addr")
        }

        convertAddr()

    }

    private fun convertAddr() {

        if (addr is RegOperand) {
            return
        }

        // 只有ExprOperand需要convertAddr
        val expr = addr as ExprOperand

        if (NumberUtils.isValidNumber(expr)) {
            this.addr = ImmOperand(expr.value.toString(), block)
        }

        if (expr.toString().contains(block.method.analyzer.tlabRegister)) {
            this.addr = TLabOperand(expr.toString(), block)
        } else if (expr.toString().contains(block.method.analyzer.stackRegister)) {
            this.addr = StackOperand(expr.toString(), block)
        }
    }

    fun pointerSize(): Int {
        when (this.ptrType) {
            Type.XMMWORD -> {
                return 16
            }

            Type.QWORD -> {
                return 8
            }

            Type.DWORD -> {
                return 4
            }

            Type.WORD -> {
                return 2
            }

            Type.BYTE -> {
                return 1
            }
        }

    }

    override fun toString(): String {
        return this.addr.toString()
    }
}