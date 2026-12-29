package io.vlinx.image.analyzer.util

import io.vlinx.image.analyzer.meta.DescriptorTypes
import io.vlinx.image.analyzer.meta.PrimitiveTypes


/**
 * @author vlinx <vlinx@vlinx.io>
 * @create 2023-02-02
 * @version 1.0.0
 */

object ClassNameUtils {

    fun descriptorToType(descriptor: String): String {
        var type = descriptor
        var arrCount = 0
        while (type.startsWith("[")) {
            arrCount++
            type = type.removePrefix("[")
        }

        type = type.removePrefix("L").removeSuffix(";").replace("/", ".")

        when (type) {
            DescriptorTypes.BYTE.toString() -> {
                type =
                    type.replace(DescriptorTypes.BYTE.toString(), DescriptorTypes.BYTE.primitiveType().toString())
            }

            DescriptorTypes.BOOLEAN.toString() -> {
                type =
                    type.replace(DescriptorTypes.BOOLEAN.toString(), DescriptorTypes.BOOLEAN.primitiveType().toString())

            }

            DescriptorTypes.CHAR.toString() -> {
                type =
                    type.replace(DescriptorTypes.CHAR.toString(), DescriptorTypes.CHAR.primitiveType().toString())
            }

            DescriptorTypes.SHORT.toString() -> {
                type =
                    type.replace(DescriptorTypes.SHORT.toString(), DescriptorTypes.SHORT.primitiveType().toString())
            }

            DescriptorTypes.INT.toString() -> {
                type =
                    type.replace(DescriptorTypes.INT.toString(), DescriptorTypes.INT.primitiveType().toString())
            }

            DescriptorTypes.LONG.toString() -> {
                type =
                    type.replace(DescriptorTypes.LONG.toString(), DescriptorTypes.LONG.primitiveType().toString())
            }

            DescriptorTypes.FLOAT.toString() -> {
                type =
                    type.replace(DescriptorTypes.FLOAT.toString(), DescriptorTypes.FLOAT.primitiveType().toString())
            }

            DescriptorTypes.DOUBLE.toString() -> {
                type =
                    type.replace(DescriptorTypes.DOUBLE.toString(), DescriptorTypes.DOUBLE.primitiveType().toString())
            }
        }

        repeat(arrCount) {
            type += "[]"
        }


        return type
    }

    fun getPrimitiveType(type: String): PrimitiveTypes {

        if (type == PrimitiveTypes.BYTE.toString() || type == PrimitiveTypes.BYTE.boxType()) {
            return PrimitiveTypes.BYTE
        }

        if (type == PrimitiveTypes.BOOLEAN.toString() || type == PrimitiveTypes.BOOLEAN.boxType()) {
            return PrimitiveTypes.BOOLEAN
        }

        if (type == PrimitiveTypes.CHAR.toString() || type == PrimitiveTypes.CHAR.boxType()) {
            return PrimitiveTypes.CHAR
        }

        if (type == PrimitiveTypes.SHORT.toString() || type == PrimitiveTypes.SHORT.boxType()) {
            return PrimitiveTypes.SHORT
        }

        if (type == PrimitiveTypes.INT.toString() || type == PrimitiveTypes.INT.boxType()) {
            return PrimitiveTypes.INT
        }

        if (type == PrimitiveTypes.LONG.toString() || type == PrimitiveTypes.LONG.boxType()) {
            return PrimitiveTypes.LONG
        }
        if (type == PrimitiveTypes.FLOAT.toString() || type == PrimitiveTypes.FLOAT.boxType()) {
            return PrimitiveTypes.FLOAT
        }

        if (type == PrimitiveTypes.DOUBLE.toString() || type == PrimitiveTypes.DOUBLE.boxType()) {
            return PrimitiveTypes.DOUBLE
        }

        return PrimitiveTypes.REFERENCE

    }

}