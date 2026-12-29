package io.vlinx.image.analyzer.core

import io.vlinx.image.analyzer.binfile.BinaryFile

/**
 * Derives concrete parameter types for `--runtime-classpath` functional-interface
 * arguments (`ThrowingFunction`, `ThrowingBiFunction`, `ThrowingConsumer`, etc.)
 * from generic bytecode `Signature` attributes and verified native call arguments.
 */
internal object RuntimeSamSignatures {

    fun recordFromCalls(
        binary: BinaryFile,
        resolvedCalls: Collection<CorePipeline.ResolvedCall>,
        heapObjectClass: (Expr) -> String?
    ) {
        val hubs = Hubs.of(binary)
        val facts = ProgramFacts.of(binary)
        for (call in resolvedCalls) {
            val sig = call.sig
            if (!RuntimeDependencies.contains(binary, sig.owner)) continue
            val method = RuntimeDependencies.methods(binary, sig.owner).orEmpty()
                .firstOrNull { it.name == sig.name && it.descriptor == sig.descriptor }
                ?: continue
            val genSig = method.genericSignature ?: continue
            val genericParams = parseMethodParams(genSig) ?: continue
            val argOffset = if (sig.isStatic) 0 else 1
            for ((pIdx, paramSig) in genericParams.withIndex()) {
                val argExpr = call.args.getOrNull(argOffset + pIdx) ?: continue
                val cls = heapObjectClass(argExpr) ?: continue
                if (!LambdaNames.isLambda(cls)) continue
                val parsed = parseClassTypeSignature(paramSig) ?: continue
                val (iface, typeArgs) = parsed
                if (typeArgs.isEmpty() || !RuntimeDependencies.contains(binary, iface) || hubs.isInterface(iface) != true) continue
                if (iface !in hubs.interfacesOf(cls)) continue
                val (samName, samParamTypes) = resolveSamParams(binary, iface, typeArgs) ?: continue
                facts.recordSamArgTypes(cls, samName, samParamTypes)
            }
        }
    }

    private fun resolveSamParams(
        binary: BinaryFile,
        iface: String,
        typeArgs: List<String>
    ): Pair<String, List<String>>? {
        val classSig = RuntimeDependencies.classSignature(binary, iface) ?: return null
        val formalNames = parseFormalTypeParamNames(classSig)
        if (formalNames.size != typeArgs.size) return null
        val typeMap = HashMap<String, String>()
        formalNames.zip(typeArgs).forEach { (name, sigArg) ->
            descriptorFromSignature(sigArg)?.let { typeMap[name] = it }
        }
        val methods = RuntimeDependencies.methods(binary, iface).orEmpty()
        val abstractSam = methods.filter {
            (it.access and 0x0400) != 0 && (it.access and 0x0008) == 0 && !isObjectMethod(it.name, it.descriptor)
        }.singleOrNull() ?: return null
        val samSig = abstractSam.genericSignature
        val paramSigs = if (samSig != null) parseMethodParams(samSig) else null
        val rawParams = RuntimeDependencyFields.parseMethodDescriptor(abstractSam.descriptor)?.first ?: return null
        if (paramSigs == null || paramSigs.size != rawParams.size) return null
        val resolved = paramSigs.zip(rawParams).map { (gs, raw) ->
            substituteTypeSig(gs, typeMap) ?: raw
        }
        if (resolved.all { it == "java.lang.Object" }) return null
        return abstractSam.name to resolved
    }

    private fun isObjectMethod(name: String, descriptor: String): Boolean = when (name) {
        "equals" -> descriptor == "(Ljava/lang/Object;)Z"
        "hashCode" -> descriptor == "()I"
        "toString" -> descriptor == "()Ljava/lang/String;"
        else -> false
    }

    private fun parseFormalTypeParamNames(sig: String): List<String> {
        if (!sig.startsWith("<")) return emptyList()
        var i = 1
        var depth = 1
        val out = ArrayList<String>()
        while (i < sig.length && depth > 0) {
            if (depth == 1) {
                val colon = sig.indexOf(':', i)
                if (colon <= i) break
                out.add(sig.substring(i, colon))
                i = colon + 1
                // Skip bounds until next formal param identifier (`Name:`) at depth 1 or closing `>`
                while (i < sig.length && depth > 0) {
                    val ch = sig[i]
                    when {
                        ch == '<' -> { depth++; i++ }
                        ch == '>' -> { depth--; i++ }
                        ch == ';' && depth == 1 -> {
                            // End of class/type-var bound: if next char isn't ':' bound, next formal param starts here
                            i++
                            if (i < sig.length && sig[i] == '>') {
                                depth--; i++; break
                            }
                            if (i < sig.length && sig[i] != ':') break
                        }
                        else -> i++
                    }
                }
            } else {
                when (sig[i]) {
                    '<' -> depth++
                    '>' -> depth--
                }
                i++
            }
        }
        return out
    }

    private fun parseMethodParams(sig: String): List<String>? {
        var i = 0
        if (sig.startsWith("<")) {
            var depth = 0
            while (i < sig.length) {
                if (sig[i] == '<') depth++
                else if (sig[i] == '>') {
                    depth--
                    if (depth == 0) { i++; break }
                }
                i++
            }
        }
        if (i >= sig.length || sig[i] != '(') return null
        i++
        val params = ArrayList<String>()
        while (i < sig.length && sig[i] != ')') {
            val start = i
            i = skipTypeSignature(sig, i) ?: return null
            params.add(sig.substring(start, i))
        }
        return if (i < sig.length && sig[i] == ')') params else null
    }

    private fun skipTypeSignature(sig: String, start: Int): Int? {
        var i = start
        while (i < sig.length && sig[i] == '[') i++
        if (i >= sig.length) return null
        return when (sig[i]) {
            'Z', 'B', 'C', 'S', 'I', 'J', 'F', 'D' -> i + 1
            'T' -> {
                val end = sig.indexOf(';', i + 1)
                if (end < 0) null else end + 1
            }
            'L' -> {
                var depth = 0
                i++
                while (i < sig.length) {
                    when (sig[i]) {
                        '<' -> depth++
                        '>' -> depth--
                        ';' -> if (depth == 0) return i + 1
                    }
                    i++
                }
                null
            }
            else -> null
        }
    }

    private fun parseClassTypeSignature(sig: String): Pair<String, List<String>>? {
        if (!sig.startsWith("L") || !sig.endsWith(";")) return null
        val lt = sig.indexOf('<')
        if (lt < 0) return sig.substring(1, sig.length - 1).replace('/', '.') to emptyList()
        val rawName = sig.substring(1, lt).replace('/', '.')
        val args = ArrayList<String>()
        var i = lt + 1
        while (i < sig.length && sig[i] != '>') {
            val arg = when (sig[i]) {
                '*' -> { i++; "*" }
                '+', '-' -> {
                    val s = i + 1
                    i = skipTypeSignature(sig, s) ?: return null
                    sig.substring(s, i)
                }
                else -> {
                    val s = i
                    i = skipTypeSignature(sig, s) ?: return null
                    sig.substring(s, i)
                }
            }
            args.add(arg)
        }
        return rawName to args
    }

    private fun substituteTypeSig(sig: String, typeMap: Map<String, String>): String? {
        if (sig.startsWith("T") && sig.endsWith(";")) {
            return typeMap[sig.substring(1, sig.length - 1)]
        }
        return descriptorFromSignature(sig)
    }

    private fun descriptorFromSignature(sig: String): String? {
        var dims = 0
        var s = sig
        while (s.startsWith("[")) {
            dims++
            s = s.substring(1)
        }
        val base = when {
            s == "Z" -> "boolean"
            s == "B" -> "byte"
            s == "C" -> "char"
            s == "S" -> "short"
            s == "I" -> "int"
            s == "J" -> "long"
            s == "F" -> "float"
            s == "D" -> "double"
            s.startsWith("L") && s.endsWith(";") -> {
                val lt = s.indexOf('<')
                val inner = if (lt >= 0) s.substring(1, lt) else s.substring(1, s.length - 1)
                inner.replace('/', '.').replace('$', '$')
            }
            else -> return null
        }
        return base + "[]".repeat(dims)
    }
}
