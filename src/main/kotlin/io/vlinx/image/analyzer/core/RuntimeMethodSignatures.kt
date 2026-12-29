package io.vlinx.image.analyzer.core

import io.vlinx.image.analyzer.codegen.PlatformBytecode

/** Linking a native call to an explicit external implementation is different
 * from emitting both sides of a reconstructed static ABI. In particular, a
 * devirtualized native target need not occur in a vtable but remains an instance
 * method in the supplied JVM library. Require independent native line evidence
 * and ABI compatibility; neither its name nor an observed first argument proves
 * whether that argument is a receiver. */
internal object RuntimeMethodSignatures {
    /** The complete factory digest identifies the declaration even when the
     * constructor has no surviving inline frame. It does not prove arguments:
     * the caller must independently verify native ABI. Both FactoryMethodHolder
     * and FactoryThrowMethodHolder bind the full declaring name and parameter
     * list into this SHA-1 digest via FactoryMethodSupport. */
    fun factory(owner: String, stub: String, holder: String, methods: List<PlatformBytecode.Method>,
                allowNonPublic: Boolean = false, allowThrowHolder: Boolean = false,
                compatible: (CoreSignature) -> Boolean): CoreSignature? {
        val validHolder = holder == "com.oracle.svm.core.code.FactoryMethodHolder" ||
            (allowThrowHolder && holder == "com.oracle.svm.core.code.FactoryThrowMethodHolder")
        if (!validHolder) return null
        return methods.filter { it.name == "<init>" && it.access and 8 == 0 && (allowNonPublic || it.access and 1 != 0) &&
            it.access and 0x400 == 0 && it.descriptor.endsWith(")V") }.map {
            Signatures.fromDescriptor(owner, "<init>", it.descriptor, true, it.access and 1 != 0).copy(returnType = owner)
        }.filter { PlatformConstructorFactories.matchesName(owner, it.params, stub) && compatible(it) }.singleOrNull()
    }

    fun constructor(owner: String, methods: List<PlatformBytecode.Method>, nativeLines: Set<Int>,
                    factory: Boolean, minLines: Int = 2, allowNonPublic: Boolean = false,
                    compatible: (CoreSignature) -> Boolean): CoreSignature? {
        if (nativeLines.size < minLines || nativeLines.any { it <= 0 }) return null
        val matches = methods.filter { it.name == "<init>" && it.access and 8 == 0 && (allowNonPublic || it.access and 1 != 0) &&
            it.access and 0x400 == 0 && it.descriptor.endsWith(")V") && it.sourceLines.containsAll(nativeLines) }.map {
            val signature = Signatures.fromDescriptor(owner, "<init>", it.descriptor, factory, it.access and 1 != 0)
            if (factory) signature.copy(returnType = owner) else signature
        }.filter(compatible)
        return matches.filter { it.isPublic }.singleOrNull() ?: if (allowNonPublic) matches.singleOrNull() else null
    }

    fun select(owner: String, name: String, methods: List<PlatformBytecode.Method>,
               nativeLines: Set<Int>, minLines: Int = 2, allowNonPublic: Boolean = false,
               compatible: (CoreSignature) -> Boolean): CoreSignature? {
        if (name.startsWith("<") || nativeLines.size < minLines || nativeLines.any { it <= 0 }) return null
        val rawMatches = methods.filter { it.name == name && it.access and 0x400 == 0 &&
            (allowNonPublic || it.access and 1 != 0) && it.sourceLines.containsAll(nativeLines) }
        val nonBridge = rawMatches.filter { (it.access and 0x1040) == 0 }.ifEmpty { rawMatches }
        val matches = nonBridge.map {
            Signatures.fromDescriptor(owner, name, it.descriptor, it.access and 8 != 0, it.access and 1 != 0)
        }.filter(compatible)
        val direct = matches.filter { it.isPublic }.singleOrNull() ?: if (allowNonPublic) matches.singleOrNull() else null
        if (direct != null) return direct
        // Multiple covariant bridge methods on the same synthetic source line (e.g. `RedirectAttributesModelMap.addAttribute`
        // bridging `ModelMap`, `RedirectAttributes`, and `Model` all with `(String, Object)`):
        // when all matching signatures share the exact same `(isStatic, params)`, resolve to the unique non-bridge
        // declaration with those exact parameters in the verified JAR bytecode.
        val sharedKey = matches.map { it.isStatic to it.params }.distinct().singleOrNull() ?: return null
        val realMatches = methods.filter {
            it.name == name && (it.access and 0x1440) == 0 && (allowNonPublic || (it.access and 1) != 0)
        }.map {
            Signatures.fromDescriptor(owner, name, it.descriptor, it.access and 8 != 0, it.access and 1 != 0)
        }.filter { (it.isStatic to it.params) == sharedKey && compatible(it) }
        return realMatches.filter { it.isPublic }.singleOrNull() ?: if (allowNonPublic) realMatches.singleOrNull() else null
    }
}
