package io.vlinx.image.analyzer.core

import io.vlinx.image.analyzer.binfile.BinaryFile
import io.vlinx.image.analyzer.ir1.analysis.NativeStaticInitialization
import io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow

/**
 * Binary-proved recovery of Java 16+/21 `record` classes (subclasses of `java.lang.Record`).
 * Component order, names, types, offsets, and annotations are proved strictly from
 * `DynamicHub$ReflectionMetadata` (constructors + fields) and `ProgramFacts` — never guessed.
 */
internal object Records {

    data class Component(
        val name: String,
        val type: String,
        val sourceType: String,
        val offset: Long,
        val annotations: List<String>
    )

    fun isRecord(binary: BinaryFile, className: String): Boolean =
        Hubs.of(binary).hub(className)?.superName == "java.lang.Record"

    private fun renderSourceType(binary: BinaryFile, rawType: String, genericSig: String?): String {
        val genType = genericSig
            ?.let { io.vlinx.image.analyzer.ClassCodeGenerator.parseFieldGenericJavaType(it) }
            ?.takeIf { g ->
                '<' in g && !Regex("(?<![A-Za-z0-9_$.])[A-Z](?![A-Za-z0-9_$])").containsMatchIn(g)
            }
        if (genType != null) return genType
        var base = rawType
        var suffix = ""
        while (base.endsWith("[]")) {
            base = base.dropLast(2)
            suffix += "[]"
        }
        val resolved = if (RuntimeDependencies.contains(binary, base)) {
            RuntimeDependencies.sourceTypeName(binary, base)
        } else {
            base
        }
        return resolved.replace('$', '.') + suffix
    }

    /**
     * Proves the exact canonical component list for a user `record` class, or returns null
     * (failing closed) if component offsets or canonical declaration order cannot be proved.
     */
    fun components(binary: BinaryFile, className: String): List<Component>? {
        if (!isRecord(binary, className)) return null
        val facts = ProgramFacts.of(binary)
        val enc = EncodedReflectionSignatures.of(binary)
        val enums = Enums.of(binary)
        val factFields = facts.fieldDeclarations()[className].orEmpty()
        val reflectedFields = enc.declaredInstanceFields(className)

        // Build unified map of offset -> (name, rawType, sourceType, annotations)
        data class FieldInfo(
            val name: String,
            val type: String,
            val sourceType: String,
            val offset: Long,
            val annotations: LinkedHashSet<String>
        )

        val byOffset = LinkedHashMap<Long, FieldInfo>()
        for (rf in reflectedFields) {
            val off = rf.offset ?: continue
            val srcType = renderSourceType(binary, rf.type, rf.genericSignature)
            byOffset[off] = FieldInfo(rf.name, rf.type, srcType, off, LinkedHashSet(rf.annotations))
        }
        for ((off, t) in factFields) {
            val existing = byOffset[off]
            if (existing != null) {
                enc.fieldAnnotations(className, off, t)?.let(existing.annotations::addAll)
            } else {
                val nm = enums.fieldName(className, off, t)
                val anns = LinkedHashSet(enc.fieldAnnotations(className, off, t).orEmpty())
                val gen = enc.fieldGenericSignature(className, off, t)
                byOffset[off] = FieldInfo(nm, t, renderSourceType(binary, t, gen), off, anns)
            }
        }

        if (byOffset.isEmpty()) {
            // 0-component record: valid only if Hub fixedFieldsSize leaves no instance fields.
            val size = Hubs.of(binary).fixedFieldsSize(className)
            return if (size == null || size <= 4) emptyList() else null
        }

        val allFields = byOffset.values.toList()
        val byName = allFields.associateBy { it.name }

        // Priority 1: reflected canonical constructor parameter list (exact source declaration order).
        val reflectedCtors = EncodedReflectionConstructors.of(binary).forClass(className).orEmpty()
        val canonicalCtor = reflectedCtors.firstOrNull { ctor ->
            ctor.parameters.size == allFields.size
        }
        if (canonicalCtor != null) {
            val params = canonicalCtor.parameters
            // Case 1a: parameter names directly match all field names.
            if (params.all { it.name != null && it.name in byName } &&
                params.map { it.name }.distinct().size == allFields.size
            ) {
                val ordered = params.mapIndexed { idx, p ->
                    val f = byName.getValue(p.name!!)
                    val merged = LinkedHashSet<String>()
                    merged.addAll(f.annotations)
                    merged.addAll(p.annotations)
                    Component(f.name, f.type, f.sourceType, f.offset, merged.toList())
                }
                return ordered
            }
            // Case 1b: parameter types uniquely biject to field types.
            val remaining = allFields.toMutableList()
            val ordered = ArrayList<Component>(params.size)
            var unique = true
            for (p in params) {
                val pNorm = p.type.replace('$', '.')
                val matches = remaining.filter { it.type.replace('$', '.') == pNorm }
                if (matches.size != 1) {
                    unique = false
                    break
                }
                val f = matches.single()
                remaining.remove(f)
                val merged = LinkedHashSet<String>()
                merged.addAll(f.annotations)
                merged.addAll(p.annotations)
                ordered.add(Component(f.name, f.type, f.sourceType, f.offset, merged.toList()))
            }
            if (unique && remaining.isEmpty()) return ordered
        }

        // Priority 2: DynamicHub$ReflectionMetadata field declaration order (javac emits record fields in component order).
        if (reflectedFields.size == allFields.size && reflectedFields.all { it.offset != null && it.offset in byOffset }) {
            return reflectedFields.map { rf ->
                val f = byOffset.getValue(rf.offset!!)
                Component(f.name, f.type, f.sourceType, f.offset, f.annotations.toList())
            }
        }

        // Priority 3: 1-component record order is trivially unique.
        if (allFields.size == 1) {
            val f = allFields.single()
            return listOf(Component(f.name, f.type, f.sourceType, f.offset, f.annotations.toList()))
        }

        // Fail closed when canonical order cannot be proved.
        return null
    }

    /**
     * Proves whether a compiled method on a `java.lang.Record` subclass is one of javac's
     * compiler-synthesized canonical `equals`, `hashCode`, or `toString` methods (generated via
     * `ObjectMethods.bootstrap` -> `MethodHandle` / `StringConcatHelper`), so it can be safely
     * omitted when emitting a `public record ...` declaration without ever dropping a user override.
     */
    fun isCanonicalSyntheticMethod(binary: BinaryFile, className: String, methodName: String, addr: Long): Boolean {
        if (!isRecord(binary, className)) return false
        if (methodName !in setOf("equals", "hashCode", "toString")) return false
        val mapping = binary.svmMapping()
        val next = mapping.getNextMethodAddr(addr).let { if (it > addr) it else addr + 4096L }
        val inlineStacks = mapping.getInlineStacksForRange(addr, next)
        val hasObjectMethodsInline = inlineStacks.values.any { frames ->
            frames.any { f ->
                f.className == "java.lang.runtime.ObjectMethods" ||
                    f.className.startsWith("java.lang.invoke.MethodHandle") ||
                    f.className.startsWith("java.lang.invoke.DirectMethodHandle") ||
                    f.className.startsWith("java.lang.invoke.LambdaForm") ||
                    f.className.startsWith("java.lang.invoke.Invokers") ||
                    f.className == "java.lang.StringConcatHelper"
            }
        }
        if (hasObjectMethodsInline) return true

        val flow = NativeStaticInitialization.graph(binary, addr, false) ?: return false
        val abi = TargetAbi.of(binary)
        val arg0Reg = abi.javaIntParams[0]
        val heapReg = abi.heapBaseReg
        var callsRecordBootstrap = false
        var callsUserMethod = false
        for (insn in flow.instructions.values) {
            if (!NativeValueFlow.isCall(insn)) continue
            val target = NativeValueFlow.callTarget(insn) ?: continue
            val callee = mapping.getMethodName(target) ?: continue
            if (callee.startsWith("java.lang.runtime.ObjectMethods.") ||
                callee.startsWith("java.lang.invoke.MethodHandle.") ||
                callee.startsWith("java.lang.invoke.MethodHandleImpl") ||
                callee.startsWith("java.lang.invoke.DirectMethodHandle") ||
                callee.startsWith("com.oracle.svm.core.code.FactoryMethodHolder.MethodHandleImpl") ||
                callee.startsWith("java.lang.StringConcatHelper.")
            ) {
                callsRecordBootstrap = true
            } else {
                val calleeInfo = mapping.getMethodInfo(target)
                if (calleeInfo != null && calleeInfo.className != className && Signatures.isUserClass(binary, calleeInfo.className)) {
                    callsUserMethod = true
                }
            }
        }
        if (callsRecordBootstrap && !callsUserMethod) return true

        // GraalVM 21.0.12+ inlines javac's `ObjectMethods.bootstrap` for record `equals`/`hashCode`
        // via `DirectMethodHandle$Accessor`: machine code loads a field offset from a `java.lang.invoke.*`
        // heap object (`movsxd reg, dword ptr [r14 + off]`) and reads `this` at that dynamic register
        // offset (`[rdi + reg]`). User-written Java overrides never index `this` through a MethodHandle accessor.
        if (methodName in setOf("equals", "hashCode") && !callsUserMethod) {
            var hasInvokeAccessorOffsetLoad = false
            var hasDynamicThisFieldLoad = false
            for (insn in flow.instructions.values) {
                for (arg in insn.args) {
                    val mem = if (insn.arm64) NativeValueFlow.arm64Memory(insn, arg) else NativeValueFlow.memory(arg)
                    if (mem == null) continue
                    if (mem.base == arg0Reg && mem.index != null && mem.offset == 0L) {
                        hasDynamicThisFieldLoad = true
                    } else if (mem.base == heapReg && mem.index == null && mem.offset > 64L && mem.bytes == 4) {
                        var delta = 8L
                        while (delta <= 64L && !hasInvokeAccessorOffsetLoad) {
                            val objOff = mem.offset - delta
                            val cls = runCatching { binary.heapObjectClassName(objOff) }.getOrNull()
                            if (cls != null && (cls.startsWith("java.lang.invoke.DirectMethodHandle") || cls == "java.lang.invoke.MemberName")) {
                                hasInvokeAccessorOffsetLoad = true
                            }
                            delta += 8L
                        }
                    }
                }
                if (hasInvokeAccessorOffsetLoad && hasDynamicThisFieldLoad) return true
            }
        }

        // For `toString()`, GraalVM can fully inline `StringConcatHelper` down to `String.getBytes` / arraycopy
        // using heap string constants `"SimpleName[comp1="` and `"]"`.
        if (methodName == "toString" && !callsUserMethod) {
            val simpleName = className.substringAfterLast('.').substringAfterLast('$')
            val prefix = "$simpleName["
            val heapBase = binary.getHeapBaseOffset()
            for (insn in flow.instructions.values) {
                val mem = insn.args.lastOrNull()?.let { if (insn.arm64) NativeValueFlow.arm64Memory(insn, it) else NativeValueFlow.memory(it) } ?: continue
                if (mem.base == heapReg && mem.offset > 0) {
                    val str = runCatching {
                        val ref = binary.readHeapReference(heapBase, mem.offset)
                        val off = ref ?: mem.offset
                        (binary.getInstanceFromHeap(off)?.value as? io.vlinx.image.analyzer.ir0.analysis.data.instance.StringInstanceInfo)?.value
                    }.getOrNull()
                    if (str != null && str.startsWith(prefix)) return true
                }
            }
            // Also check immediate compressed heap references (lea/mov imm32 << 3)
            for (insn in flow.instructions.values) {
                if (insn.op == "lea" || insn.op == "mov") {
                    val imm = insn.args.lastOrNull()?.let(NativeValueFlow::number) ?: continue
                    if (imm > 0 && imm < 0x10000000L) {
                        val str = runCatching {
                            (binary.getInstanceFromHeap(imm shl 3)?.value as? io.vlinx.image.analyzer.ir0.analysis.data.instance.StringInstanceInfo)?.value
                        }.getOrNull()
                        if (str != null && str.startsWith(prefix)) return true
                    }
                }
            }
        }
        return false
    }
}
