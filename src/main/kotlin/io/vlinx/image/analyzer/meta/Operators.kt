package io.vlinx.image.analyzer.meta


/**
 * @author vlinx <vlinx@vlinx.io>
 * @create 2023-02-08
 * @version 1.0.0
 */

enum class Operators(val value: String) {

    ADD("+"),
    SUB("-"),
    MUL("*"),
    DIV("/"),
    AND("&"),
    OR("|"),
    NOT("!"),
    XOR("^"),
    SHL("<<"),
    SHR(">>"),
    LBRA("("),
    RBRA(")"),


    GT(">"),
    LT("<"),
    GTE(">="),
    LTE("<="),
    EQUAL("=="),
    NOT_EQUAL("!="),

    REMOVED("removed");

    override fun toString(): String {
        return this.value
    }
}