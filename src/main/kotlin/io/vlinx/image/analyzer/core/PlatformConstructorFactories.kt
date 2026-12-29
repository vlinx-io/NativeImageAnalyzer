package io.vlinx.image.analyzer.core

import io.vlinx.image.analyzer.binfile.BinaryFile
import io.vlinx.image.analyzer.codegen.PlatformMethodLines
import io.vlinx.image.analyzer.ir1.analysis.NativeAllocationTypes
import io.vlinx.image.analyzer.ir1.analysis.NativeStaticInitialization

/** SVM uniqueStubName encodes the complete constructor signature as a digest.
 * This is declaration metadata, not a guess from unused argument registers.
 * Source ABI:
 * - GraalVM 21: `FactoryMethodSupport.lookup -> SubstrateUtil.uniqueStubName -> SHA-1 (40 hex)`
 *   format: `<simple>_constructor_<sha1-40hex>`
 * - GraalVM 25: `FactoryMethodSupport.lookup -> SubstrateUtil.uniqueStubName -> Digest.digest`
 *   (MurmurHash3_x64_128 seed 0 encoded as 22 Base62 chars `0-9A-Za-z`)
 *   format: `<shortenClassName(simple)>_<murmur3-22base62>`
 */
internal object PlatformConstructorFactories {
    private val G21_STUB_REGEX = Regex("(.+)_constructor_([0-9a-f]{40})")
    private val G25_STUB_REGEX = Regex("(.+)_([0-9A-Za-z]{22})")
    private val BASE62_DIGITS = "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz"

    fun noArgumentName(owner: String): String? = name(owner, emptyList())

    fun noArgumentNameG25(owner: String): String? = nameG25(owner, emptyList())

    fun noArgumentNameFor(binary: BinaryFile, owner: String): String? = nameFor(binary, owner, emptyList())

    private fun buildIdentity(owner: String, parameters: List<String>): String? {
        if (owner.isEmpty() || owner.any { it in "/;[]" }) return null
        val encoded = parameters.map { parameter ->
            var base = parameter
            var dimensions = 0
            while (base.endsWith("[]")) { base = base.dropLast(2); dimensions++ }
            if (base.isEmpty() || base == "void" || base.any { it in "/;[]" || it.isWhitespace() }) return null
            val primitive = mapOf("boolean" to "Z", "byte" to "B", "char" to "C", "short" to "S",
                "int" to "I", "long" to "J", "float" to "F", "double" to "D")[base]
            if (dimensions == 0) base else "[".repeat(dimensions) + (primitive ?: "L$base;")
        }
        return "$owner.<init>(" + encoded.joinToString("") { "$it," } + ")"
    }

    /** Java parameter spellings are converted to Class.getName(), including
     * array descriptors with dotted reference components, as JVMCI does. */
    fun name(owner: String, parameters: List<String>): String? {
        val identity = buildIdentity(owner, parameters) ?: return null
        val digest = java.security.MessageDigest.getInstance("SHA-1").digest(identity.toByteArray(Charsets.UTF_8))
            .joinToString("") { "%02x".format(it.toInt() and 255) }
        return owner.substringAfterLast('.') + "_constructor_" + digest
    }

    /** Exact port of GraalVM 25 `SubstrateUtil.shortenClassName(stripPackage(name))`. */
    fun shortenClassNameG25(simple: String): String {
        var result = simple.replace("/", "")
        val lambdaSub = "\$\$Lambda"
        val lambdaStart = result.indexOf(lambdaSub)
        if (lambdaStart != -1) {
            val addrPrefix = "0x"
            val afterLambda = lambdaStart + lambdaSub.length
            val prefixStart = if (result.startsWith(addrPrefix, afterLambda)) afterLambda + addrPrefix.length else afterLambda
            val keepHashLen = 8
            if (result.length > prefixStart + keepHashLen) {
                result = result.substring(0, lambdaStart) + "\$\$L" + result.substring(prefixStart, prefixStart + keepHashLen)
            }
        }
        if (result.length > 40) {
            result = result.substring(result.length - 40)
        }
        return result
    }

    /** Exact port of GraalVM 25 `jdk.graal.compiler.util.Digest.digest(String)` (MurmurHash3_x64_128 + Base62). */
    fun digestG25(value: String): String {
        val bytes = value.toByteArray(Charsets.UTF_8)
        val len = bytes.size
        val nblocks = len / 16
        var h1 = 0L
        var h2 = 0L
        val c1 = -8663945395140668459L
        val c2 = 5545529020109919103L
        fun leLong(off: Int): Long =
            (bytes[off].toLong() and 0xffL) or
                ((bytes[off + 1].toLong() and 0xffL) shl 8) or
                ((bytes[off + 2].toLong() and 0xffL) shl 16) or
                ((bytes[off + 3].toLong() and 0xffL) shl 24) or
                ((bytes[off + 4].toLong() and 0xffL) shl 32) or
                ((bytes[off + 5].toLong() and 0xffL) shl 40) or
                ((bytes[off + 6].toLong() and 0xffL) shl 48) or
                ((bytes[off + 7].toLong() and 0xffL) shl 56)
        for (i in 0 until nblocks) {
            var k1 = leLong(i * 16)
            var k2 = leLong(i * 16 + 8)
            k1 *= c1
            k1 = java.lang.Long.rotateLeft(k1, 31)
            k1 *= c2
            h1 = h1 xor k1
            h1 = java.lang.Long.rotateLeft(h1, 27) + h2
            h1 = h1 * 5L + 1390208809L
            k2 *= c2
            k2 = java.lang.Long.rotateLeft(k2, 33)
            k2 *= c1
            h2 = h2 xor k2
            h2 = java.lang.Long.rotateLeft(h2, 31) + h1
            h2 = h2 * 5L + 944331445L
        }
        val tail = nblocks * 16
        val rem = len and 15
        var k1 = 0L
        var k2 = 0L
        if (rem > 8) {
            for (i in rem - 1 downTo 8) {
                k2 = k2 xor ((bytes[tail + i].toLong() and 0xffL) shl ((i - 8) * 8))
            }
            k2 *= c2
            k2 = java.lang.Long.rotateLeft(k2, 33)
            k2 *= c1
            h2 = h2 xor k2
        }
        if (rem > 0) {
            val top = minOf(rem - 1, 7)
            for (i in top downTo 0) {
                k1 = k1 xor ((bytes[tail + i].toLong() and 0xffL) shl (i * 8))
            }
            k1 *= c1
            k1 = java.lang.Long.rotateLeft(k1, 31)
            k1 *= c2
            h1 = h1 xor k1
        }
        h1 = h1 xor len.toLong()
        h2 = h2 xor len.toLong()
        h1 += h2
        h2 += h1
        fun fmix64(x: Long): Long {
            var k = x
            k = k xor (k ushr 33)
            k *= -49064778989728563L
            k = k xor (k ushr 33)
            k *= -4265267296055464877L
            k = k xor (k ushr 33)
            return k
        }
        h1 = fmix64(h1)
        h2 = fmix64(h2)
        h1 += h2
        h2 += h1
        val out = CharArray(22)
        fun encodeBase62(v: Long, offset: Int) {
            var remV = v
            for (i in 0 until 11) {
                val digit = java.lang.Long.remainderUnsigned(remV, 62L).toInt()
                out[offset + i] = BASE62_DIGITS[digit]
                remV = java.lang.Long.divideUnsigned(remV, 62L)
            }
        }
        encodeBase62(h1, 0)
        encodeBase62(h2, 11)
        return String(out)
    }

    /** GraalVM 25 constructor stub name: `<shortenClassName(simple)>_<murmur3-base62>`. */
    fun nameG25(owner: String, parameters: List<String>): String? {
        val identity = buildIdentity(owner, parameters) ?: return null
        val simple = shortenClassNameG25(owner.substringAfterLast('.'))
        return "${simple}_${digestG25(identity)}"
    }

    /** Selects the binary's SVM constructor stub format (G25 MurmurHash3+Base62 vs G21 SHA-1). */
    fun nameFor(binary: BinaryFile, owner: String, parameters: List<String>): String? =
        if (binary.svmMapping().getFields()?.hasMethodTable == true) nameG25(owner, parameters)
        else name(owner, parameters)

    fun matchesName(owner: String, parameters: List<String>, stub: String): Boolean =
        name(owner, parameters) == stub || nameG25(owner, parameters) == stub

    fun matchesNoArgName(owner: String, stub: String): Boolean =
        matchesName(owner, emptyList(), stub)

    /** Extracts `(shortSimpleName, isG25)` from a `FactoryMethodHolder` / `FactoryThrowMethodHolder` method name. */
    fun extractSimpleClassName(stub: String): Pair<String, Boolean>? {
        G21_STUB_REGEX.matchEntire(stub)?.let { return it.groupValues[1] to false }
        G25_STUB_REGEX.matchEntire(stub)?.let { return it.groupValues[1] to true }
        return null
    }

    fun ownerMatchesSimple(owner: String, simple: String, isG25: Boolean): Boolean {
        val unqualified = owner.substringAfterLast('.')
        if (unqualified == simple || unqualified.substringAfterLast('$') == simple) return true
        return isG25 && shortenClassNameG25(unqualified) == simple
    }

    fun matchesPrefix(owner: String, stub: String): Boolean {
        val (simple, isG25) = extractSimpleClassName(stub) ?: return false
        return ownerMatchesSimple(owner, simple, isG25)
    }

    fun select(owner: String, stub: String, shapes: List<PlatformMethodLines.Shape>): PlatformMethodLines.Shape? =
        // Parameterized constructors additionally need argument-flow proof;
        // optimized-away native inputs must not be invented from this name.
        shapes.filter { it.name == "<init>" && !it.isStatic && it.descriptor == "()V" && matchesNoArgName(owner, stub) }.singleOrNull()

    private val cache = java.util.WeakHashMap<BinaryFile, MutableMap<Long, CoreSignature?>>()
    fun signature(binary: BinaryFile, target: Long, stub: String): CoreSignature? = synchronized(cache) {
        val records = cache.getOrPut(binary) { hashMapOf() }
        if (records.containsKey(target)) return records[target]
        val result = discover(binary, target, stub)
        records[target] = result
        result
    }

    private fun discover(binary: BinaryFile, target: Long, stub: String): CoreSignature? {
        val method = binary.svmMapping().getMethodInfo(target) ?: return null
        if (method.className != "com.oracle.svm.core.code.FactoryMethodHolder" || method.methodName != stub ||
            extractSimpleClassName(stub) == null) return null
        val home = PlatformJdk.homeFor(binary) ?: return null
        val flow = NativeStaticInitialization.graph(binary, target) ?: return null
        // Bind the declaring type independently, including every normal exit
        // and fast/slow allocation path; the short class name alone is unsafe.
        val owner = NativeAllocationTypes.forFlow(binary, flow).returnedType() ?: return null
        if (!Hubs.of(binary).isPlatformClass(owner)) return null
        val shapes = PlatformMethodLines.methodsFromJdk(owner, home) ?: return null
        val shape = select(owner, stub, shapes) ?: return null
        return Signatures.fromDescriptor(owner, "<init>", shape.descriptor, true, shape.isPublic).copy(returnType = owner)
    }
}
