package io.vlinx.image.analyzer.meta

import io.vlinx.image.analyzer.util.ClassNameUtils


/**
 * @author vlinx <vlinx@vlinx.io>
 * @create 2023-02-09
 * @version 1.0.0
 */

// TODO 统一一个类型
enum class PrimitiveTypes(val value: String) {
    BYTE("byte"),
    BOOLEAN("boolean"),
    CHAR("char"),
    SHORT("short"),
    INT("int"),
    LONG("long"),
    FLOAT("float"),
    DOUBLE("double"),
    REFERENCE("reference"), ;

    override fun toString(): String {
        return this.value
    }

    fun boxType(): String {
        return when (this) {
            BYTE -> "java.lang.Byte"
            BOOLEAN -> "java.lang.Boolean"
            CHAR -> "java.lang.Character"
            SHORT -> "java.lang.Short"
            INT -> "java.lang.Integer"
            LONG -> "java.lang.Long"
            FLOAT -> "java.lang.Float"
            DOUBLE -> "java.lang.Double"
            REFERENCE -> "java.lang.ref.Reference"
        }
    }
}

enum class DescriptorTypes(val value: String) {
    BYTE("B"),
    BOOLEAN("Z"),
    CHAR("C"),
    SHORT("S"),
    INT("I"),
    LONG("J"),
    FLOAT("F"),
    DOUBLE("D");

    override fun toString(): String {
        return this.value
    }

    fun primitiveType(): PrimitiveTypes {
        return ClassNameUtils.getPrimitiveType(super.toString().lowercase())
    }
}









