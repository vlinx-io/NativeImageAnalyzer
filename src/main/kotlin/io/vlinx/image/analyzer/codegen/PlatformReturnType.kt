package io.vlinx.image.analyzer.codegen

/** Return contracts for an exact platform class/method symbol, without loading application code. */
internal object PlatformReturnType {
    fun of(qualifiedMethod: String): String? {
        val symbol = qualifiedMethod.substringBefore('(')
        val owner = symbol.substringBeforeLast('.', "")
        val name = symbol.substringAfterLast('.')
        if (owner.isEmpty() || name.isEmpty()) return null
        return try {
            val type = Class.forName(owner, false, null)
            val returns = type.declaredMethods.asSequence()
                .filter { it.name == name && !it.isBridge && !it.isSynthetic }
                .map { it.returnType }.distinct().toList()
            // Without a descriptor, overloads must agree on the result type.
            val result = returns.singleOrNull() ?: return null
            when {
                result.isPrimitive -> result.name
                result == String::class.java -> "String"
                else -> null
            }
        } catch (_: ClassNotFoundException) {
            null
        } catch (_: LinkageError) {
            null
        } catch (_: SecurityException) {
            null
        }
    }
}
