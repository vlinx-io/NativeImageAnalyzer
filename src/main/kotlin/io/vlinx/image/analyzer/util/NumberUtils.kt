package io.vlinx.image.analyzer.util

import org.apache.commons.codec.binary.Hex
import java.lang.NullPointerException
import java.nio.ByteOrder

object NumberUtils {

    fun isValidLong(obj: Any?): Boolean {
        obj ?: return false

        return try {
            toLong(obj)
            true
        } catch (t: Throwable) {
            return false
        }
    }

    fun isValidNumber(obj: Any?): Boolean {

        obj ?: return false

        return try {
            toLong(obj)
            true
        } catch (t: Throwable) {
            try {
                toDouble(obj)
                true
            } catch (t: Throwable) {
                false
            }
        }
    }

    fun toNumber(obj: Any): Any {
        return try {
            toLong(obj)
        } catch (t: Throwable) {
            toDouble(obj)
        }
    }

    fun toLong(obj: Any): Long {
        return try {
            java.lang.Long.decode(obj.toString())
        } catch (t: Throwable) {
            // long才有这种0x模式
            try {
                val hexStr = obj.toString().removePrefix("0x").trim()
                val data = Hex.decodeHex(hexStr)
                ByteUtils.toLong(data, ByteOrder.BIG_ENDIAN)
            } catch (t: Throwable) {
                throw t
            }
        }
    }

    fun toInt(obj: Any): Int {
        return toLong(obj).toInt()
    }

    fun toDouble(obj: Any): Double {
        return java.lang.Double.parseDouble(obj.toString())
    }

    fun toFloat(obj: Any): Float {
        return toDouble(obj).toFloat()
    }

    fun equalsInt(obj1: Any, obj2: Any): Boolean {
        if (NumberUtils.isValidNumber(obj1.toString()) && NumberUtils.isValidNumber(obj2.toString())) {
            return NumberUtils.toInt(obj1.toString()) == NumberUtils.toInt(obj2.toString())
        }

        return false
    }
}
