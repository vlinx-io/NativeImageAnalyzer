package io.vlinx.image.analyzer.ir0.analysis

import com.googlecode.aviator.AviatorEvaluator
import io.vlinx.image.analyzer.binfile.block.Block
import io.vlinx.image.analyzer.parser.statement.StatementLexer
import io.vlinx.image.analyzer.util.NumberUtils
import io.vlinx.logging.Logger
import org.antlr.v4.runtime.CharStreams
import org.antlr.v4.runtime.CommonTokenStream
import org.antlr.v4.runtime.Token
import java.lang.StringBuilder


/**
 * @author vlinx <vlinx@vlinx.io>
 * @create 2022-09-17
 * @version 1.0.0
 */

class Expression {

    var str = ""

    constructor(str: String) {
        this.str = str
        parse()
    }

    constructor(_left: Any?, symbol: String, _right: Any?) {
        val left = if (Expression(_left.toString()).parse().size > 2) {
            "($_left)"
        } else {
            _left
        }

        val right = if (Expression(_right.toString()).parse().size > 2) {
            "($_right)"
        } else {
            _right
        }

        this.str = "$left $symbol $right"
    }


    private fun parse(): List<Token> {
        val lexer =
            StatementLexer(CharStreams.fromString(str))
        lexer.removeErrorListeners()
        val stream = CommonTokenStream(lexer)
        stream.fill()
        return stream.tokens
    }

    override fun toString(): String {
        return this.str
    }

    /* calc只能在ExprOperand与StackOperand中调用,
       对于ExprOperand与StackOperand，需要展开的有且只有寄存器
       对于寄存器赋值，只有三种情况
       1.mov reg reg
       2.mov reg imm
       3.mov reg [mem]
       上面三种情况赋值时均已展开实际值，所以在Expression中进行计算，获得的寄存器值即为实际值
    */
    fun calc(block: Block, float: Boolean): Any? {

        val tokens = parse()

        val analyzer = block.method.analyzer
        // 这个params与AviatorEvaluator配合使用
        val params = HashMap<String, Any?>()

        // 只有明确遇到寄存器的时候，才可以展开，其他元素不可以展开
        var calcIp = false
        var calcHeap = false
        tokens.forEach { token ->
            if (token.type == StatementLexer.REGISTER) {
                if (token.text == analyzer.ipRegister) {
                    // 遇到IP，直接赋值
                    params[analyzer.ipRegister] = block.ip
                    calcIp = true
                } else if (token.text == analyzer.biasRegister) {
                    calcHeap = true
                }
            }
        }

        if (calcHeap) {
            val exprBuilder = StringBuilder()
            for (token in tokens) {
                if (token.type == StatementLexer.REGISTER) {
                    if (token.text == analyzer.biasRegister) {
                        params[token.text] = 0
                    } else if (analyzer.dataRegisters.contains(token.text)) {
                        params[token.text] = block.getVariableImmValue(token.text, false)
                    }
                    exprBuilder.append(token.text)
                }
            }
            val result = AviatorEvaluator.compile(this.str).execute(params).toString()
            if (NumberUtils.isValidNumber(result)) {
                val offset = NumberUtils.toLong(result)
                return block.method.binaryFile.getInstanceFromHeap(offset)
            } else {
                Logger.ERROR("Can't calc heap offset with expression: $str")
            }
        }

        // 如果可计算，直接返回计算值，在需要计算RIP相对偏移的时候才可以计算
        if (calcIp) {
            try {
                return Expression(AviatorEvaluator.compile(this.str).execute(params).toString())
            } catch (t: Throwable) {
                // ignore
            }
        }

        val strBuilder = StringBuilder()
        for (token in tokens) {
            if (token.type == StatementLexer.MUL || token.type == StatementLexer.AND || token.type == StatementLexer.OR || token.type == StatementLexer.SHL || token.type == StatementLexer.SHR || token.type == StatementLexer.GT || token.type == StatementLexer.GTE || token.type == StatementLexer.EQUAL || token.type == StatementLexer.NOT_EQUAL) {
                strBuilder.append(" ${token.text} ")
            } else if (token.type != StatementLexer.EOF) {
                strBuilder.append(token.text)
            }
        }

        return Expression(strBuilder.toString())
    }

    /** 词法器关掉了错误监听，不认识的字符(如三元运算符的 ? 和 :)会被静默丢掉。 */
    private fun lossy(tokens: List<Token>): Boolean {
        val lexed = tokens.filter { it.type != StatementLexer.EOF }.joinToString("") { it.text }.filterNot(Char::isWhitespace)
        return lexed != str.filterNot(Char::isWhitespace)
    }

    fun extractRegValue(block: Block): Expression {

        val tokens = parse()

        val analyzer = block.method.analyzer
        val params = HashMap<String, Any?>()

        for (token in tokens) {
            if (token.type == StatementLexer.REGISTER && analyzer.dataRegisters.contains(token.text)) {
                var value = block.getVariableValue(block.createVariable(block.parseOperand(token.text)))
                params[token.text] = value
            }
        }

        // 分词有损时不能按词法单元拼回去，改在原文上按单词边界替换寄存器名。
        if (lossy(tokens)) {
            var text = str
            for ((register, value) in params) {
                if (value == null) continue
                text = text.replace(Regex("(?<![A-Za-z0-9_])" + Regex.escape(register) + "(?![A-Za-z0-9_])"), Regex.escapeReplacement(value.toString()))
            }
            return Expression(text)
        }

        val strBuilder = StringBuilder()

        for (token in tokens) {
            if (token.type == StatementLexer.REGISTER) {
                if (params[token.text] != null) {
                    strBuilder.append(params[token.text])
                    continue
                }
            }

            // TODO more checks
            if (token.type == StatementLexer.MUL || token.type == StatementLexer.AND || token.type == StatementLexer.OR || token.type == StatementLexer.SHL || token.type == StatementLexer.SHR || token.type == StatementLexer.GT || token.type == StatementLexer.GTE || token.type == StatementLexer.EQUAL || token.type == StatementLexer.NOT_EQUAL) {
                strBuilder.append(" ${token.text} ")
            } else if (token.type != StatementLexer.EOF) {
                strBuilder.append(token.text)
            }
        }

        return Expression(strBuilder.toString())
    }

    fun extractRegImmValue(block: Block): Expression {

        val tokens = parse()

        val analyzer = block.method.analyzer
        val params = HashMap<String, Any?>()

        for (token in tokens) {
            if (token.type == StatementLexer.REGISTER && analyzer.dataRegisters.contains(token.text)) {
                var value = block.getVariableImmValue(block.createVariable(block.parseOperand(token.text)), false)
                params[token.text] = value
            }
        }

        val strBuilder = StringBuilder()

        for (token in tokens) {
            if (token.type == StatementLexer.REGISTER) {
                if (params[token.text] != null) {
                    strBuilder.append(params[token.text])
                    continue
                }
            }

            // TODO more checks
            if (token.type == StatementLexer.MUL || token.type == StatementLexer.AND || token.type == StatementLexer.OR || token.type == StatementLexer.SHL || token.type == StatementLexer.SHR || token.type == StatementLexer.GT || token.type == StatementLexer.GTE || token.type == StatementLexer.EQUAL || token.type == StatementLexer.NOT_EQUAL) {
                strBuilder.append(" ${token.text} ")
            } else if (token.type != StatementLexer.EOF) {
                strBuilder.append(token.text)
            }
        }

        return Expression(strBuilder.toString())
    }


}