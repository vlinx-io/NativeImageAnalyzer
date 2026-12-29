package io.vlinx.image.analyzer.util

object ConditionUtils {

    fun oppositeSymbol(symbol: String): String {
        when (symbol) {
            "==" -> {
                return "!="
            }

            "!=" -> {
                return "=="
            }

            ">" -> {
                return "<="
            }

            ">=" -> {
                return "<"
            }

            "<" -> {
                return ">="
            }

            "<=" -> {
                return ">"
            }
        }

        return ""
    }

}