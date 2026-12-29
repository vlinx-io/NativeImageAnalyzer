package io.vlinx.image.analyzer.core

import io.vlinx.image.analyzer.binfile.BinaryFile
import io.vlinx.image.analyzer.codegen.PlatformBytecode
import io.vlinx.image.analyzer.codegen.PlatformMethodLines
import io.vlinx.image.analyzer.ir1.analysis.NativeStaticInitialization
import io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow
import io.vlinx.logging.Logger
import java.util.WeakHashMap

/**
 * Proves field offsets and public accessor/setter/builder contracts on
 * `--runtime-classpath` dependency classes strictly from native image code
 * paired with exact JAR bytecode. Ambiguous or conflicting layouts fail closed.
 */
internal class RuntimeDependencyFields private constructor(
    private val binary: BinaryFile,
    private val hubs: Hubs,
    private val depClasses: Set<String>,
    private val methodsByClass: Map<String, List<io.vlinx.image.analyzer.meta.svm.SVMMethodMapping.MethodInfo>>,
    private val factoryMethodsByShortName: Map<String, List<io.vlinx.image.analyzer.meta.svm.SVMMethodMapping.MethodInfo>>
) {
    private val collected = HashMap<Pair<String, Long>, MutableSet<FieldLayout>>()
    private val collectedFields = HashSet<Pair<String, String>>()
    private val byField = HashMap<Pair<String, String>, Set<Long>>()
    private val byOffset = HashMap<Pair<String, Long>, FieldLayout>()
    private val constructorLayouts = HashMap<String, ConstructorLayout>()
    private val pureSettersBySig = HashMap<Triple<String, String, String>, Pair<Long, Int>>()
    private val provedClasses = HashSet<String>()
    private val provingClasses = HashSet<String>()
    private var resolvableTypeProved = false
    data class FieldLayout(
        val owner: String,
        val name: String,
        val descriptor: String,
        val width: Int
    )

    data class AccessorCall(
        val owner: String,
        val methodName: String,
        val descriptor: String,
        val paramTypes: List<String>,
        val returnType: String,
        val field: FieldLayout
    )

    data class CheckedAwareSetter(
        val owner: String,
        val methodName: String,
        val descriptor: String,
        val paramType: String,
        val mainOffset: Long,
        val awareType: String,
        val backSetterOwner: String,
        val backSetterName: String,
        val backSetterDescriptor: String,
        val backOffset: Long
    )

    data class ConstructorLayout(
        val owner: String,
        val descriptor: String,
        val instanceSize: Long,
        val paramOffsets: Map<Int, Long>,
        val paramFields: Map<Int, FieldLayout>,
        val superConstantOffsets: Set<Long>,
        val superLogInterface: String? = null
    )

    sealed interface DefaultFieldVal {
        data class Primitive(val width: Int, val bits: Long) : DefaultFieldVal
        data class StaticSingletonType(val fieldType: String) : DefaultFieldVal
        data class EmptyAlloc(val cls: String) : DefaultFieldVal
        data class LogOfSelf(val iface: String) : DefaultFieldVal
        data class StringLit(val text: String) : DefaultFieldVal
        data class ArrayAlloc(val elemType: String, val length: Int, val stringElems: List<String>? = null) : DefaultFieldVal
        data class FactoryValue(
            val owner: String,
            val name: String,
            val descriptor: String,
            val returnType: String,
            val longArg: Long? = null,
            val intArg: Int? = null,
            val stringArg: String? = null
        ) : DefaultFieldVal
        data object ClassLoaderOfSelf : DefaultFieldVal
        data class SelfLambda(val owner: String) : DefaultFieldVal
    }

    data class InlinedCtorDefaults(
        val classes: Set<String>,
        val constants: Set<Pair<Int, Long>>,
        val booleanConstPairValues: Set<Long>,
        val singletonTypes: Set<String>,
        val emptyAllocTypes: Set<String>,
        val constFieldNames: Map<Pair<Int, Long>, Set<String>> = emptyMap(),
        val logInterfaces: Set<String> = emptySet(),
        val logFieldNames: Set<String> = emptySet(),
        val explicitZeroFieldNames: Set<String> = emptySet(),
        val stringLiterals: Set<String> = emptySet(),
        val stringLiteralFieldNames: Map<String, Set<String>> = emptyMap(),
        val arrayAllocs: Set<DefaultFieldVal.ArrayAlloc> = emptySet(),
        val factoryValues: Set<DefaultFieldVal.FactoryValue> = emptySet(),
        val hasClassLoaderOfSelf: Boolean = false,
        val classLoaderFieldNames: Set<String> = emptySet(),
        val selfLambdaOwners: Set<String> = emptySet()
    )

    data class LazyInitGetter(
        val owner: String,
        val methodName: String,
        val descriptor: String,
        val fieldType: String,
        val offset: Long,
        val field: FieldLayout
    )

    data class ImmutableBuilder(
        val owner: String,
        val methodName: String,
        val descriptor: String,
        val paramTypes: List<String>,
        val hasNotNullGuard: Boolean,
        val constructor: ConstructorLayout,
        val sources: List<BuilderArg>,
        val isStatic: Boolean = false
    )

    sealed class BuilderArg {
        data class Param(val index: Int) : BuilderArg()
        data class SelfField(val offset: Long?, val field: FieldLayout) : BuilderArg()
        data class BoolConst(val value: Boolean) : BuilderArg()
        data class NestedAlloc(val cls: String, val constructor: ConstructorLayout, val sources: List<BuilderArg>) : BuilderArg()
        object Null : BuilderArg()
    }

    private fun ensureProved(className: String) {
        if (depClasses.isEmpty()) return
        TargetAbi.withAbi(TargetAbi.of(binary)) { ensureProvedInternal(className) }
    }

    private fun ensureProvedInternal(className: String) {
        synchronized(this) {
            if (className in provedClasses || className in provingClasses) return
            val chain = ArrayList<String>()
            var cur: String? = className
            var hops = 0
            while (cur != null && cur != "java.lang.Object" && hops++ < 32) {
                chain.add(cur)
                cur = superClassOf(cur)
            }
            val group = LinkedHashSet<String>()
            for (c in chain) {
                if (c in depClasses && c !in provedClasses && c !in provingClasses) group.add(c)
            }
            val topClass = chain.lastOrNull()
            if (topClass != null) {
                val isIface = hubs.isInterface(topClass) == true
                if (!isIface) {
                    for (sub in hubs.subtypes(topClass)) {
                        if (sub.name in depClasses && sub.name !in provedClasses && sub.name !in provingClasses) {
                            group.add(sub.name)
                        }
                    }
                } else if (topClass in depClasses) {
                    val subs = hubs.subtypes(topClass)
                    if (subs.size <= 64) {
                        for (sub in subs) {
                            if (sub.name in depClasses && sub.name !in provedClasses && sub.name !in provingClasses) {
                                group.add(sub.name)
                            }
                        }
                    }
                }
            }
            if (group.isEmpty()) {
                provedClasses.add(className)
                return
            }
            provingClasses.addAll(group)
            try {
                proveGroup(group)
            } finally {
                provingClasses.removeAll(group)
                provedClasses.addAll(group)
                provedClasses.add(className)
            }
        }
    }

    private fun proveGroup(group: Set<String>) {
        val touchedOwners = LinkedHashSet<String>(group)

        fun record(offset: Long, field: FieldLayout) {
            if (offset < 4L || offset > 65536L) return
            collected.getOrPut(field.owner to offset) { LinkedHashSet() }.add(field)
            collectedFields.add(field.owner to field.name)
            touchedOwners.add(field.owner)
        }

        val deferredForwarding = ArrayList<Triple<String, PlatformBytecode.Method, Long>>()
        val deferredTailCopy = ArrayList<Triple<String, PlatformBytecode.Method, Long>>()
        val deferredEqualsTail = ArrayList<Triple<String, PlatformBytecode.Method, Long>>()
        val deferredMultiForwarding = ArrayList<Triple<String, PlatformBytecode.Method, Long>>()
        val deferredStaticFactories = ArrayList<Triple<String, PlatformBytecode.Method, Long>>()
        val deferredInitAnchors = ArrayList<Triple<String, PlatformBytecode.Method, Long>>()

        for (cls in group) {
            val bcMethods = RuntimeDependencies.methods(binary, cls)
            if (bcMethods != null) {
                for (info in methodsByClass[cls].orEmpty()) {
                    val simpleName = info.methodName
                    if (simpleName != "<init>" && simpleName != "<clinit>") {
                        val matchingGetters = bcMethods.mapNotNull { m ->
                            if (m.name != simpleName) null else pureGetterMember(cls, m)?.let { m to it }
                        }
                        if (matchingGetters.size == 1) {
                            proveStandaloneGetter(binary, info.address, matchingGetters.single().second)?.let { off ->
                                val mem = matchingGetters.single().second
                                storageWidth(mem.descriptor)?.let { w -> record(off, FieldLayout(mem.owner, mem.name, mem.descriptor, w)) }
                            }
                        }
                        val matchingSetters = bcMethods.mapNotNull { m ->
                            if (m.name != simpleName) null else pureSetterMember(cls, m)?.let { m to it }
                        }
                        val singleSetter = when (matchingSetters.size) {
                            0 -> null
                            1 -> matchingSetters.single()
                            else -> Signatures.at(binary, info.address)?.descriptor?.let { desc ->
                                matchingSetters.singleOrNull { it.first.descriptor == desc }
                            }
                        }
                        if (singleSetter != null) {
                            val (sm, mem) = singleSetter
                            proveStandaloneSetter(binary, info.address, mem)?.let { off ->
                                storageWidth(mem.descriptor)?.let { w ->
                                    record(off, FieldLayout(mem.owner, mem.name, mem.descriptor, w))
                                    pureSettersBySig[Triple(cls, sm.name, sm.descriptor)] = off to w
                                }
                            }
                        }
                        val matchingClearers = bcMethods.mapNotNull { m ->
                            if (m.name != simpleName) null else pureZeroClearingMutatorMember(cls, m)?.let { m to it }
                        }
                        val singleClearer = when {
                            matchingClearers.size != 1 -> null
                            bcMethods.count { it.name == simpleName } == 1 -> matchingClearers.single()
                            Signatures.at(binary, info.address)?.descriptor == "()V" -> matchingClearers.single()
                            else -> null
                        }
                        if (singleClearer != null) {
                            val (_, mem) = singleClearer
                            proveStandaloneZeroClearingMutator(binary, info.address, mem)?.let { off ->
                                storageWidth(mem.descriptor)?.let { w ->
                                    record(off, FieldLayout(mem.owner, mem.name, mem.descriptor, w))
                                }
                            }
                        }
                        val overloads = bcMethods.filter { it.name == simpleName }
                        if (overloads.size == 1) {
                            deferredForwarding.add(Triple(cls, overloads.single(), info.address))
                        }
                        val needsMultiProof = overloads.any { m ->
                            m.instructions.any { it.opcode == 180 } ||
                                ((m.access and 0x0008) != 0 && parseMethodDescriptor(m.descriptor)?.second == cls)
                        }
                        val matchedBc = when {
                            overloads.isEmpty() || !needsMultiProof -> null
                            overloads.size == 1 -> overloads.single()
                            else -> Signatures.at(binary, info.address)?.let { s ->
                                overloads.singleOrNull { it.descriptor == s.descriptor }
                                    ?: overloads.singleOrNull { parseMethodDescriptor(it.descriptor)?.first == s.params }
                            } ?: overloads.filter { (it.access and 0x1040) == 0 && it.instructions.any { ins -> ins.opcode == 180 } }.singleOrNull()
                        }?.let { m ->
                            if ((m.access and 0x1040) != 0 && m.instructions.none { it.opcode == 180 }) {
                                val targetDesc = m.instructions
                                    .filter { it.opcode in setOf(182, 183) && it.member?.owner == cls && it.member.name == m.name }
                                    .mapNotNull { it.member?.descriptor }
                                    .distinct()
                                    .singleOrNull()
                                if (targetDesc != null) overloads.singleOrNull { it.descriptor == targetDesc && (it.access and 0x1040) == 0 } ?: m else m
                            } else m
                        }
                        if (matchedBc != null) {
                            if (matchedBc.instructions.any { it.opcode == 180 }) {
                                deferredMultiForwarding.add(Triple(cls, matchedBc, info.address))
                            }
                            if ((matchedBc.access and 0x0008) != 0 &&
                                parseMethodDescriptor(matchedBc.descriptor)?.second == cls) {
                                deferredStaticFactories.add(Triple(cls, matchedBc, info.address))
                            }
                        }
                        if (simpleName == "equals") {
                            bcMethods.singleOrNull { it.name == "equals" && it.descriptor == "(Ljava/lang/Object;)Z" }?.let { eqM ->
                                deferredEqualsTail.add(Triple(cls, eqM, info.address))
                            }
                        }
                    }
                    if (simpleName == "<init>") {
                        for (m in bcMethods.filter { it.name == "<init>" }) {
                            deferredInitAnchors.add(Triple(cls, m, info.address))
                            if (m.descriptor == "(Lorg/springframework/beans/factory/config/BeanDefinition;)V" ||
                                isCopyInitCandidate(m)
                            ) {
                                deferredTailCopy.add(Triple(cls, m, info.address))
                            }
                            if (m.descriptor == "()V") {
                                proveInitSingletonAfterAnchor(binary, cls, m, info.address)?.forEach { (off, mem) ->
                                    storageWidth(mem.descriptor)?.let { w -> record(off, FieldLayout(mem.owner, mem.name, mem.descriptor, w)) }
                                }
                            } else {
                                proveDirectInitPutfields(binary, cls, m, info.address)?.let { layout ->
                                    constructorLayouts.putIfAbsent("$cls.${m.descriptor}", layout)
                                    for ((pIdx, pf) in layout.paramFields) {
                                        layout.paramOffsets[pIdx]?.let { off -> record(off, pf) }
                                    }
                                }
                            }
                        }
                    }
                }
                val shortName = cls.substringAfterLast('.')
                val shortG25 = PlatformConstructorFactories.shortenClassNameG25(shortName)
                val factoryMethods = (factoryMethodsByShortName[shortName].orEmpty() +
                    (if (shortG25 != shortName) factoryMethodsByShortName[shortG25].orEmpty() else emptyList()))
                    .distinctBy { it.address }
                if (factoryMethods.isNotEmpty()) {
                    val shapes = bcMethods.map { m ->
                        PlatformMethodLines.Shape(
                            m.name,
                            m.descriptor,
                            (m.access and 0x0008) != 0,
                            m.sourceLines,
                            (m.access and 0x0001) != 0,
                            null,
                            (m.access and 0x0400) != 0
                        )
                    }
                    for (info in factoryMethods) {
                        val bcCtor = bcMethods.singleOrNull {
                            it.name == "<init>" &&
                                PlatformConstructorFactories.matchesName(
                                    cls,
                                    Signatures.fromDescriptor(cls, "<init>", it.descriptor, false, true).params,
                                    info.methodName
                                )
                        } ?: PlatformConstructorFactories.select(cls, info.methodName, shapes)?.let { sel ->
                            bcMethods.singleOrNull { it.name == "<init>" && it.descriptor == sel.descriptor }
                        } ?: bcMethods.singleOrNull { it.name == "<init>" }
                        ?: continue
                        proveFactoryConstructor(binary, cls, bcCtor, info.address)?.let { layout ->
                            constructorLayouts["$cls.${bcCtor.descriptor}"] = layout
                            for ((pIdx, pf) in layout.paramFields) {
                                layout.paramOffsets[pIdx]?.let { off -> record(off, pf) }
                            }
                        }
                    }
                }
            }
        }

        for ((cls, m, addr) in deferredForwarding) {
            proveForwardingRead(binary, cls, m, addr, pureSettersBySig, ::record, ::ensureProved)?.let { (off, mem) ->
                storageWidth(mem.descriptor)?.let { w -> record(off, FieldLayout(mem.owner, mem.name, mem.descriptor, w)) }
            }
            proveFirstThisFieldBeforeCall(binary, cls, m, addr)?.let { (off, mem) ->
                storageWidth(mem.descriptor)?.let { w -> record(off, FieldLayout(mem.owner, mem.name, mem.descriptor, w)) }
            }
        }
        val needsReceiverCallProof by lazy {
            group.filterTo(HashSet()) { c ->
                if (constructorLayouts.values.any { it.owner == c }) return@filterTo false
                val ms = RuntimeDependencies.methods(binary, c).orEmpty()
                ms.any { ctor ->
                    if (ctor.name != "<init>") return@any false
                    val (params, _) = parseMethodDescriptor(ctor.descriptor) ?: return@any false
                    if (params.size < 2) return@any false
                    val pf = traceCtorPutfields(binary, c, ctor) ?: return@any false
                    if (pf.size != params.size) return@any false
                    val unproved = pf.values.filter { (it.owner to it.name) !in collectedFields }
                    unproved.size >= 2 && unproved.groupBy { it.descriptor }.values.any { it.size >= 2 }
                }
            }
        }
        for ((cls, m, addr) in deferredMultiForwarding) {
            proveForwardingCallReads(binary, m, addr, ::record)
            if (cls in needsReceiverCallProof) {
                proveReceiverMethodCallReads(binary, cls, m, addr, hubs, collectedFields, ::record)
                proveSingleThisGetfieldMethod(binary, cls, m, addr, hubs, ::record)
                proveDominatedTwoFieldReads(binary, cls, m, addr, hubs, ::record)
            }
            proveChainedNullCheckGetters(binary, m, addr)?.forEach { (off, mem) ->
                storageWidth(mem.descriptor)?.let { w -> record(off, FieldLayout(mem.owner, mem.name, mem.descriptor, w)) }
            }
            provePeerFieldReads(binary, cls, m, addr, hubs)?.let { (off, mem) ->
                storageWidth(mem.descriptor)?.let { w -> record(off, FieldLayout(mem.owner, mem.name, mem.descriptor, w)) }
            }
            proveStringBuilderToStringFields(binary, cls, m, addr, hubs)?.forEach { (off, mem) ->
                storageWidth(mem.descriptor)?.let { w -> record(off, FieldLayout(mem.owner, mem.name, mem.descriptor, w)) }
            }
            proveFluentBuilderBuildReads(binary, cls, m, addr, hubs, ::record)
        }
        for ((cls, m, addr) in deferredStaticFactories) {
            proveStaticFactoryLayouts(binary, cls, m, addr, constructorLayouts, ::record)
        }
        for (cls in group) {
            proveInlinedStaticFactoryCallers(binary, cls, methodsByClass, hubs, collectedFields, ::record)
        }
        for ((cls, m, addr) in deferredTailCopy) {
            proveTailCopySequence(binary, cls, m, addr)?.forEach { (off, mem) ->
                storageWidth(mem.descriptor)?.let { w -> record(off, FieldLayout(mem.owner, mem.name, mem.descriptor, w)) }
            }
            provePreAnchorCopySequence(binary, cls, m, addr)?.forEach { (off, mem) ->
                storageWidth(mem.descriptor)?.let { w -> record(off, FieldLayout(mem.owner, mem.name, mem.descriptor, w)) }
            }
            proveDirectTailCopySequence(binary, cls, m, addr)?.forEach { (off, mem) ->
                storageWidth(mem.descriptor)?.let { w -> record(off, FieldLayout(mem.owner, mem.name, mem.descriptor, w)) }
            }
        }
        for ((cls, m, addr) in deferredEqualsTail) {
            proveEqualsTailSequence(binary, cls, m, addr)?.forEach { (off, mem) ->
                storageWidth(mem.descriptor)?.let { w -> record(off, FieldLayout(mem.owner, mem.name, mem.descriptor, w)) }
            }
            proveEqualsComparisonRuns(binary, cls, m, addr, hubs)?.forEach { (off, mem) ->
                storageWidth(mem.descriptor)?.let { w -> record(off, FieldLayout(mem.owner, mem.name, mem.descriptor, w)) }
            }
            proveEqualsArraysEqualsFields(binary, cls, m, addr, hubs)?.forEach { (off, mem) ->
                storageWidth(mem.descriptor)?.let { w -> record(off, FieldLayout(mem.owner, mem.name, mem.descriptor, w)) }
            }
            proveEqualsNullSafeEqualsFields(binary, cls, m, addr, hubs)?.forEach { (off, mem) ->
                storageWidth(mem.descriptor)?.let { w -> record(off, FieldLayout(mem.owner, mem.name, mem.descriptor, w)) }
            }
        }
        val prelimFieldOffsets = HashMap<Pair<String, String>, Long>()
        for ((k, set) in collected) {
            val single = set.singleOrNull() ?: continue
            val key = single.owner to single.name
            val prev = prelimFieldOffsets[key]
            if (prev == null) prelimFieldOffsets[key] = k.second else if (prev != k.second) prelimFieldOffsets[key] = -1L
        }
        val uniquePrelimOffsets = prelimFieldOffsets.filterValues { it > 0L }
        for ((cls, m, addr) in deferredInitAnchors) {
            proveLinearInitBetweenAnchors(binary, cls, m, addr, uniquePrelimOffsets, hubs)?.forEach { (off, mem) ->
                storageWidth(mem.descriptor)?.let { w -> record(off, FieldLayout(mem.owner, mem.name, mem.descriptor, w)) }
            }
        }
        for ((cls, m, addr) in deferredForwarding) {
            if (cls in needsReceiverCallProof) {
                proveDelegatedObjectConstructionCopies(binary, cls, m, addr, uniquePrelimOffsets, hubs, ::record, ::ensureProved) { owner, name ->
                    uniquePrelimOffsets[owner to name] ?: byField[owner to name]?.singleOrNull()
                }
            }
        }
        if (!resolvableTypeProved && "org.springframework.core.ResolvableType" in group) {
            resolvableTypeProved = true
            PlatformStaticFactories.resolvableTypeLayout(binary)?.let { rt ->
                record(rt.resolvedOff, FieldLayout("org.springframework.core.ResolvableType", "resolved", "Ljava/lang/Class;", 4))
                record(rt.typeOff, FieldLayout("org.springframework.core.ResolvableType", "type", "Ljava/lang/reflect/Type;", 4))
            }
        }
        for (cls in group) {
            val size = hubs.instanceSize(cls) ?: continue
            if (size < 8 || size > 16) continue
            val chain = hubs.superChain(cls).takeWhile { it != "java.lang.Object" }
            val allInstanceFields = ArrayList<Pair<String, PlatformBytecode.Field>>()
            var complete = true
            for (c in chain) {
                val fs = RuntimeDependencies.fields(binary, c) ?: jdkFieldsFor(binary, c)
                if (fs == null) { complete = false; break }
                for (f in fs) if ((f.access and 0x0008) == 0) allInstanceFields.add(c to f)
            }
            if (!complete || allInstanceFields.size != 1) continue
            val (declCls, sole) = allInstanceFields.single()
            val w = storageWidth(sole.descriptor) ?: continue
            if (w in setOf(1, 2, 4) && size == 8) {
                record(4L, FieldLayout(declCls, sole.name, sole.descriptor, w))
            } else if (w == 4 && size <= 16 &&
                (sole.descriptor.startsWith("L") || sole.descriptor.startsWith("[")) &&
                chain.size == 1 && hubs.hub(cls)?.superName == "java.lang.Object" &&
                (declCls to sole.name) !in collectedFields
            ) {
                record(4L, FieldLayout(declCls, sole.name, sole.descriptor, 4))
            } else if (w == 8 && size == 16) {
                record(8L, FieldLayout(declCls, sole.name, sole.descriptor, 8))
            }
        }
        val prelimOffsetsByField = HashMap<Pair<String, String>, MutableSet<Long>>()
        for ((k, set) in collected) {
            val single = set.singleOrNull() ?: continue
            prelimOffsetsByField.getOrPut(single.owner to single.name) { LinkedHashSet() }.add(k.second)
        }
        for (cls in group) {
            val fixed = hubs.fixedFieldsSize(cls)?.toLong() ?: continue
            if (fixed !in 8L..256L) continue
            val chain = hubs.superChain(cls).takeWhile { it != "java.lang.Object" }
            val allFields = ArrayList<Pair<String, PlatformBytecode.Field>>()
            var complete = true
            for (c in chain) {
                val fs = RuntimeDependencies.fields(binary, c) ?: jdkFieldsFor(binary, c)
                if (fs == null) { complete = false; break }
                for (f in fs) if ((f.access and 0x0008) == 0) allFields.add(c to f)
            }
            if (!complete || allFields.size < 2) continue
            val occupied = HashSet<Long>()
            val unproved = ArrayList<Triple<String, PlatformBytecode.Field, Int>>()
            var ambiguous = false
            for ((dc, f) in allFields) {
                val w = storageWidth(f.descriptor)
                if (w == null) { ambiguous = true; break }
                val offs = prelimOffsetsByField[dc to f.name].orEmpty()
                if (offs.size > 1) { ambiguous = true; break }
                if (offs.size == 1) {
                    val o = offs.single()
                    for (b in o until (o + w)) occupied.add(b)
                } else {
                    unproved.add(Triple(dc, f, w))
                }
            }
            if (ambiguous || unproved.size != 1) continue
            val (dc, sole, w) = unproved.single()
            val align = w.toLong()
            val freeSlots = (4L..(fixed - w) step align).filter { off ->
                (off until (off + w)).none { it in occupied }
            }
            val resolvedSlot: Long? = when {
                freeSlots.size == 1 -> freeSlots.single()
                freeSlots.size > 1 -> {
                    // When trailing alignment/identityHashCode leaves extra free slots, prove the sole
                    // unproved field from compiled instance methods of `cls` whose bytecode reads `this.sole`
                    // and whose native SSA loads strictly one offset in `freeSlots` off `this`.
                    val freeSet = freeSlots.toSet()
                    val bcMethods = RuntimeDependencies.methods(binary, cls).orEmpty()
                    val observed = LinkedHashSet<Long>()
                    var sawReader = false
                    for (info in methodsByClass[cls].orEmpty()) {
                        val bc = bcMethods.singleOrNull { it.name == info.methodName } ?: continue
                        if ((bc.access and 0x0408) != 0) continue
                        val readsSole = bc.instructions.any { ins0 ->
                            ins0.opcode == 180 && ins0.member?.owner == dc &&
                                ins0.member.name == sole.name && ins0.member.descriptor == sole.descriptor
                        }
                        if (!readsSole) continue
                        val flow = NativeStaticInitialization.graph(binary, info.address, true) ?: continue
                        val ssa = try { SsaBuilder(flow) { binary.svmMapping().getMethodName(it) }.build() } catch (_: Throwable) { continue }
                        val roots = ExpressionRoots()
                        sawReader = true
                        for (blk in ssa.blocks.values) {
                            for (st in blk.stmts) {
                                val expr = (st as? Stmt.Assign)?.value?.def ?: continue
                                val ld = peelLoad(expr, w, roots) ?: continue
                                val (base, off) = addConst(ld.address, roots)
                                if (off in freeSet && sameEntryRdi(base, roots)) observed.add(off)
                            }
                        }
                    }
                    if (sawReader && observed.size == 1) observed.single() else null
                }
                else -> null
            }
            if (resolvedSlot != null) {
                record(resolvedSlot, FieldLayout(dc, sole.name, sole.descriptor, w))
                prelimOffsetsByField.getOrPut(dc to sole.name) { LinkedHashSet() }.add(resolvedSlot)
            }
        }

        // Reconcile clean layouts for all touched owners, dropping any ambiguous fields.
        byOffset.entries.removeIf { it.key.first in touchedOwners }
        byField.entries.removeIf { it.key.first in touchedOwners }
        val cleanByOffset = HashMap<Pair<String, Long>, FieldLayout>()
        val byFieldOffsets = HashMap<Pair<String, String>, MutableSet<Long>>()
        for ((k, set) in collected) {
            if (k.first !in touchedOwners) continue
            val single = set.singleOrNull() ?: continue
            cleanByOffset[k] = single
            byFieldOffsets.getOrPut(single.owner to single.name) { LinkedHashSet() }.add(k.second)
        }
        val ambiguousFields = byFieldOffsets.filter { it.value.size != 1 }.keys
        if (ambiguousFields.isNotEmpty()) {
            Logger.DEBUG("RuntimeDependencyFields dropped ambiguous fields: $ambiguousFields")
            cleanByOffset.entries.removeIf { (it.value.owner to it.value.name) in ambiguousFields }
        }
        byOffset.putAll(cleanByOffset)
        for ((fk, offs) in byFieldOffsets) {
            if (fk !in ambiguousFields) byField[fk] = offs
        }
        deriveConstructorLayoutsFromFields(binary, group, byField, byOffset, constructorLayouts)
    }

    fun fieldAt(receiverType: String, offset: Long, width: Int): FieldLayout? {
        ensureProved(receiverType)
        var cur: String? = receiverType
        var hops = 0
        while (cur != null && hops++ < 32) {
            val found = byOffset[cur to offset]
            if (found != null) return found.takeIf { it.width == width }
            cur = superClassOf(cur)
        }
        return null
    }

    /**
     * When [receiverType] is an interface/abstract runtime class with no direct layout at [offset],
     * check if all concrete subtypes defining any field overlapping `[offset, offset+width)` agree on one
     * unique declaring [FieldLayout].
     */
    fun uniqueSubtypeField(receiverType: String, offset: Long, width: Int, hubs: Hubs): FieldLayout? {
        fieldAt(receiverType, offset, width)?.let { return it }
        if (hubs.isInterface(receiverType) != true && hubs.isAbstract(receiverType) != true) return null
        val found = LinkedHashSet<FieldLayout>()
        val subs = hubs.subtypes(receiverType)
        for (sub in subs) {
            if (sub.name == receiverType) continue
            val direct = fieldAt(sub.name, offset, width)
            if (direct != null) found.add(direct)
            var cur: String? = sub.name
            var hops = 0
            while (cur != null && hops++ < 32) {
                for (o in (offset - 7)..(offset + width - 1)) {
                    val f = byOffset[cur to o] ?: continue
                    if (o < offset + width && offset < o + f.width) {
                        if (o != offset || f.width != width) return null
                        found.add(f)
                    }
                }
                cur = superClassOf(cur)
            }
        }
        return found.singleOrNull()
    }

    fun uniqueSubtypePureGetter(receiverType: String, offset: Long, width: Int, hubs: Hubs): Pair<String, AccessorCall>? {
        val f = uniqueSubtypeField(receiverType, offset, width, hubs) ?: return null
        val g = pureGetter(f.owner, offset, width) ?: return null
        return f.owner to g
    }

    fun interfaceDeclaresMethod(iface: String, name: String, descriptor: String): Boolean {
        val home = PlatformJdk.homeFor(binary)
        val seen = HashSet<String>()
        val queue = ArrayDeque<String>()
        queue.add(iface)
        while (queue.isNotEmpty()) {
            val cur = queue.removeFirst()
            if (!seen.add(cur)) continue
            val methods = RuntimeDependencies.methods(binary, cur) ?: jdkMethodsFor(binary, cur)
            if (methods != null && methods.any { m ->
                    m.name == name && m.descriptor == descriptor &&
                        (m.access and 0x0001) != 0 && (m.access and 0x0008) == 0
                }
            ) {
                return true
            }
            hubs.hub(cur)?.interfaces?.forEach { if (it !in seen) queue.add(it) }
            RuntimeDependencies.interfaces(binary, cur).forEach { if (it !in seen) queue.add(it) }
            if (home != null) {
                PlatformBytecode.classInfoFromJdk(cur, home)?.interfaces?.forEach { if (it !in seen) queue.add(it) }
            }
        }
        return false
    }

    /**
     * Closed-world single-implementer interface pure getter:
     * when [iface] is an interface in the image with a unique concrete implementer [impl],
     * prove [impl]'s pure getter at `(offset, width)` and verify via verified JAR/JDK bytecode
     * that [iface] (or a superinterface of [iface]) declares a public non-static method with
     * exact `(methodName, descriptor)`. Fails closed otherwise.
     */
    fun uniqueInterfacePureGetter(iface: String, offset: Long, width: Int): AccessorCall? {
        if (hubs.isInterface(iface) != true) return null
        val concreteImpls = ArrayList<String>()
        for (sub in hubs.subtypes(iface)) {
            if (sub.name == iface) continue
            if (hubs.isInterface(sub.name) == true || hubs.isAbstract(sub.name) == true) continue
            if (hubs.instanceSize(sub.name) == null) return null
            concreteImpls.add(sub.name)
        }
        val impl = concreteImpls.singleOrNull() ?: return null
        ensureProved(impl)
        val direct = pureGetter(impl, offset, width)
        if (direct != null && interfaceDeclaresMethod(iface, direct.methodName, direct.descriptor)) {
            return direct.copy(owner = iface)
        }
        val field = fieldAt(impl, offset, width) ?: return null
        val matching = ArrayList<AccessorCall>()
        for (cls in classChain(impl)) {
            val methods = RuntimeDependencies.methods(binary, cls) ?: continue
            for (m in methods) {
                if ((m.access and 0x0001) == 0) continue
                val mem = pureGetterMember(cls, m) ?: continue
                if (mem.owner == field.owner && mem.name == field.name && mem.descriptor == field.descriptor &&
                    interfaceDeclaresMethod(iface, m.name, m.descriptor)
                ) {
                    val (_, methodRet) = parseMethodDescriptor(m.descriptor) ?: continue
                    matching.add(AccessorCall(iface, m.name, m.descriptor, emptyList(), methodRet, field))
                }
            }
        }
        return matching.distinctBy { "${it.methodName}${it.descriptor}" }.singleOrNull()
    }

    fun offsetOf(declaringClass: String, fieldName: String): Long? {
        ensureProved(declaringClass)
        return byField[declaringClass to fieldName]?.singleOrNull()
    }

    fun constructorLayout(owner: String, descriptor: String): ConstructorLayout? {
        ensureProved(owner)
        return constructorLayouts["$owner.$descriptor"]
    }

    fun constructorLayoutsFor(owner: String): List<ConstructorLayout> {
        ensureProved(owner)
        return constructorLayouts.values.filter { it.owner == owner }
    }

    fun ctorParamField(owner: String, descriptor: String, paramIndex: Int): FieldLayout? {
        val ctor = RuntimeDependencies.methods(binary, owner).orEmpty()
            .firstOrNull { it.name == "<init>" && it.descriptor == descriptor } ?: return null
        val mem = traceCtorPutfields(binary, owner, ctor)?.get(paramIndex) ?: return null
        val w = storageWidth(mem.descriptor) ?: return null
        return FieldLayout(mem.owner, mem.name, mem.descriptor, w)
    }

    fun superClassOf(className: String): String? =
        Hubs.of(binary).hub(className)?.superName ?: RuntimeDependencies.superClass(binary, className)

    fun isSubclassOrSame(sub: String, ancestor: String): Boolean {
        if (sub == ancestor) return true
        var cur: String? = sub
        var hops = 0
        while (cur != null && hops++ < 32) {
            if (cur == ancestor) return true
            cur = superClassOf(cur)
        }
        return false
    }

    fun isAssignable(source: String, target: String): Boolean =
        Companion.isAssignable(binary, source, target)

    /** Public non-static pure getter matching `(receiverType, offset, width)`. */
    fun pureGetter(receiverType: String, offset: Long, width: Int): AccessorCall? {
        val field = fieldAt(receiverType, offset, width) ?: return null
        val chain = classChain(receiverType)
        val candidates = ArrayList<AccessorCall>()
        for (cls in chain) {
            val methods = RuntimeDependencies.methods(binary, cls) ?: continue
            for (m in methods) {
                if ((m.access and 0x0001) == 0) continue // public
                val mem = pureGetterMember(cls, m) ?: continue
                if (mem.owner == field.owner && mem.name == field.name && mem.descriptor == field.descriptor) {
                    val (_, methodRet) = parseMethodDescriptor(m.descriptor) ?: continue
                    candidates.add(AccessorCall(cls, m.name, m.descriptor, emptyList(), methodRet, field))
                }
            }
        }
        if (candidates.isEmpty()) return null
        val fieldJavaType = descriptorType(field.descriptor) ?: return null
        // Prefer exact declared field return type if overloads/narrow-vs-wide covariant getters exist
        // (e.g. GenericApplicationContext.getDefaultListableBeanFactory() over AbstractApplicationContext.getBeanFactory()).
        val exact = candidates.filter { it.returnType == fieldJavaType }
            .distinctBy { "${it.methodName}${it.descriptor}" }
        if (exact.size == 1) return exact.single()
        val unique = if (exact.isNotEmpty()) exact else candidates.distinctBy { "${it.methodName}${it.descriptor}" }
        if (unique.size == 1) return unique.single()
        // When multiple public 0-arg pure getters have identical bytecode reading the exact same field
        // with the same return type (e.g. SimpleGrantedAuthority.getAuthority() and toString()),
        // prefer an interface-overriding getter from hubs.interfacesOf(receiverType), or non-toString.
        val ifaceSigs = hubs.interfacesOf(receiverType).flatMapTo(HashSet()) { iface ->
            (RuntimeDependencies.methods(binary, iface) ?: jdkMethodsFor(binary, iface)).orEmpty()
                .map { "${it.name}${it.descriptor}" }
        }
        val ifaceOverrides = unique.filter { "${it.methodName}${it.descriptor}" in ifaceSigs }
        if (ifaceOverrides.size == 1) return ifaceOverrides.single()
        return unique.filter { !(it.methodName == "toString" && it.descriptor == "()Ljava/lang/String;") }.singleOrNull()
    }

    /**
     * Public 0-arg wrapper getter whose bytecode is strictly
     * `aload_0; getfield F; invokestatic wrapperOwner.wrapperName; areturn`
     * (e.g. `Chunk.getContent()` wrapping `Collections.unmodifiableList(this.content)`).
     */
    fun unmodifiableWrapperGetter(
        receiverType: String,
        offset: Long,
        width: Int,
        wrapperOwner: String,
        wrapperName: String,
        hubs: Hubs,
        inlineStack: List<Pair<String, String>> = emptyList()
    ): AccessorCall? {
        val provedField = fieldAt(receiverType, offset, width)
            ?: uniqueSubtypeField(receiverType, offset, width, hubs)
        val ownerTypes = if (provedField != null) {
            (classChain(receiverType) + classChain(provedField.owner)).distinct()
        } else {
            val base = LinkedHashSet<String>()
            base.addAll(classChain(receiverType))
            if (hubs.isInterface(receiverType) == true || hubs.isAbstract(receiverType) == true) {
                hubs.subtypes(receiverType).singleOrNull { RuntimeDependencies.contains(binary, it.name) }
                    ?.let { base.addAll(classChain(it.name)) }
            }
            base.toList()
        }
        val expectedParamType = when (wrapperName) {
            "unmodifiableList" -> "java.util.List"
            "unmodifiableSet" -> "java.util.Set"
            "unmodifiableCollection" -> "java.util.Collection"
            "unmodifiableMap" -> "java.util.Map"
            else -> null
        }
        val uniqueTypeField: FieldLayout? = if (provedField == null && expectedParamType != null) {
            val matching = ownerTypes.flatMap { c ->
                RuntimeDependencies.fields(binary, c).orEmpty()
                    .filter { (it.access and 0x0008) == 0 && storageWidth(it.descriptor) == width }
                    .mapNotNull { f ->
                        val ft = descriptorType(f.descriptor) ?: return@mapNotNull null
                        if (isAssignable(ft, expectedParamType) || isAssignable(expectedParamType, ft)) {
                            FieldLayout(c, f.name, f.descriptor, width)
                        } else null
                    }
            }
            matching.singleOrNull()
        } else null
        val targetField = provedField ?: uniqueTypeField
        val candidates = ArrayList<AccessorCall>()
        for (cls in ownerTypes) {
            val methods = RuntimeDependencies.methods(binary, cls) ?: continue
            for (m in methods) {
                if ((m.access and 0x0001) == 0 || (m.access and 0x0408) != 0 || m.hasExceptionHandlers) continue
                val (ps, ret) = parseMethodDescriptor(m.descriptor) ?: continue
                if (ps.isNotEmpty() || ret == "void") continue
                val ins = m.instructions
                if (ins.size != 4) continue
                if (ins[0].opcode != 42 || ins[1].opcode != 180 || ins[2].opcode != 184 || ins[3].opcode != 176) continue
                val fMem = ins[1].member ?: continue
                val wMem = ins[2].member ?: continue
                if (wMem.owner != wrapperOwner || wMem.name != wrapperName) continue
                val fw = storageWidth(fMem.descriptor) ?: continue
                if (fw != width) continue
                val matchesField = if (targetField != null) {
                    fMem.owner == targetField.owner && fMem.name == targetField.name && fMem.descriptor == targetField.descriptor
                } else {
                    inlineStack.any { (fc, fm) -> fm == m.name && (fc == cls || fc in ownerTypes) }
                }
                if (!matchesField) continue
                val callOwner = if (RuntimeDependencies.methods(binary, receiverType).orEmpty()
                        .any { it.name == m.name && it.descriptor == m.descriptor } ||
                    hubs.superChain(receiverType).any { sc ->
                        RuntimeDependencies.methods(binary, sc).orEmpty().any { it.name == m.name && it.descriptor == m.descriptor }
                    }
                ) receiverType else cls
                candidates.add(AccessorCall(callOwner, m.name, m.descriptor, emptyList(), ret, FieldLayout(fMem.owner, fMem.name, fMem.descriptor, fw)))
            }
        }
        return candidates.distinctBy { "${it.methodName}${it.descriptor}" }.singleOrNull()
    }

    /**
     * Public 0-arg delegating field method whose bytecode is strictly
     * `aload_0; getfield F; invokevirtual/invokeinterface calleeName(calleeParams)->calleeRet; *return`
     * (e.g. `Chunk.iterator()` delegating to `this.content.iterator()`).
     */
    fun delegatingFieldCall(
        receiverType: String,
        offset: Long,
        width: Int,
        calleeOwner: String,
        calleeName: String,
        calleeParams: List<String>,
        calleeRet: String,
        hubs: Hubs,
        inlineStack: List<Pair<String, String>> = emptyList()
    ): AccessorCall? {
        val provedField = fieldAt(receiverType, offset, width)
            ?: uniqueSubtypeField(receiverType, offset, width, hubs)
        val ownerTypes = if (provedField != null) {
            (classChain(receiverType) + classChain(provedField.owner)).distinct()
        } else {
            val base = LinkedHashSet<String>()
            base.addAll(classChain(receiverType))
            if (hubs.isInterface(receiverType) == true || hubs.isAbstract(receiverType) == true) {
                hubs.subtypes(receiverType).singleOrNull { RuntimeDependencies.contains(binary, it.name) }
                    ?.let { base.addAll(classChain(it.name)) }
            }
            base.toList()
        }
        val uniqueTypeField: FieldLayout? = if (provedField == null && calleeOwner != "java.lang.Object") {
            val matching = ownerTypes.flatMap { c ->
                RuntimeDependencies.fields(binary, c).orEmpty()
                    .filter { (it.access and 0x0008) == 0 && storageWidth(it.descriptor) == width }
                    .mapNotNull { f ->
                        val ft = descriptorType(f.descriptor) ?: return@mapNotNull null
                        if (isAssignable(ft, calleeOwner) || isAssignable(calleeOwner, ft)) {
                            FieldLayout(c, f.name, f.descriptor, width)
                        } else null
                    }
            }
            matching.singleOrNull()
        } else null
        val targetField = provedField ?: uniqueTypeField
        val candidates = ArrayList<AccessorCall>()
        for (cls in ownerTypes) {
            val methods = RuntimeDependencies.methods(binary, cls) ?: continue
            for (m in methods) {
                if ((m.access and 0x0001) == 0 || (m.access and 0x0408) != 0 || m.hasExceptionHandlers) continue
                val (ps, ret) = parseMethodDescriptor(m.descriptor) ?: continue
                if (ps.isNotEmpty()) continue
                val ins = m.instructions
                if (ins.size != 4) continue
                if (ins[0].opcode != 42 || ins[1].opcode != 180 ||
                    (ins[2].opcode != 182 && ins[2].opcode != 185) || ins[3].opcode !in 172..177
                ) continue
                val fMem = ins[1].member ?: continue
                val cMem = ins[2].member ?: continue
                if (cMem.name != calleeName) continue
                val (cParams, cRet) = parseMethodDescriptor(cMem.descriptor) ?: continue
                if (cParams != calleeParams || (calleeRet != "java.lang.Object" && cRet != calleeRet && !isAssignable(cRet, calleeRet) && !isAssignable(calleeRet, cRet))) continue
                val fw = storageWidth(fMem.descriptor) ?: continue
                if (fw != width) continue
                val fieldJavaType = descriptorType(fMem.descriptor) ?: continue
                if (!(cMem.owner == calleeOwner || isAssignable(calleeOwner, cMem.owner) || isAssignable(cMem.owner, calleeOwner))) continue
                if (!(isAssignable(fieldJavaType, cMem.owner) || isAssignable(cMem.owner, fieldJavaType))) continue
                val matchesField = if (targetField != null) {
                    fMem.owner == targetField.owner && fMem.name == targetField.name && fMem.descriptor == targetField.descriptor
                } else {
                    inlineStack.any { (fc, fm) -> fm == m.name && (fc == cls || fc in ownerTypes) }
                }
                if (!matchesField) continue
                val callOwner = if (RuntimeDependencies.methods(binary, receiverType).orEmpty()
                        .any { it.name == m.name && it.descriptor == m.descriptor } ||
                    hubs.superChain(receiverType).any { sc ->
                        RuntimeDependencies.methods(binary, sc).orEmpty().any { it.name == m.name && it.descriptor == m.descriptor }
                    }
                ) receiverType else cls
                candidates.add(AccessorCall(callOwner, m.name, m.descriptor, emptyList(), ret, FieldLayout(fMem.owner, fMem.name, fMem.descriptor, fw)))
            }
        }
        return candidates.distinctBy { "${it.methodName}${it.descriptor}" }.singleOrNull()
    }

    /** Accessible non-static pure setter matching `(receiverType, offset, width)` and assignable `valueType`. */
    fun pureSetter(receiverType: String, offset: Long, width: Int, valueType: String?, callerOwner: String? = null): AccessorCall? {
        val field = fieldAt(receiverType, offset, width) ?: return null
        val chain = classChain(receiverType)
        val candidates = ArrayList<AccessorCall>()
        for (cls in chain) {
            val methods = RuntimeDependencies.methods(binary, cls) ?: continue
            for (m in methods) {
                val accessible = (m.access and 0x0001) != 0 ||
                    (callerOwner != null && RuntimeDependencies.isMethodAccessible(binary, callerOwner, cls, m.name, m.descriptor))
                if (!accessible) continue
                val mem = pureSetterMember(cls, m) ?: fluentCheckedSetterMember(cls, m) ?: continue
                if (mem.owner == field.owner && mem.name == field.name && mem.descriptor == field.descriptor) {
                    val paramType = parseMethodDescriptor(m.descriptor)?.first?.singleOrNull() ?: continue
                    val fieldJavaType = descriptorType(field.descriptor)
                    val isBoxedBoolSetter = fieldJavaType == "java.lang.Boolean" && paramType == "boolean"
                    if (valueType != null && !isAssignable(valueType, paramType) && !(isBoxedBoolSetter && valueType == "java.lang.Boolean")) continue
                    candidates.add(AccessorCall(cls, m.name, m.descriptor, listOf(paramType), "void", field))
                }
            }
        }
        return candidates.distinctBy { "${it.methodName}${it.descriptor}" }.singleOrNull()
    }

    /** Public no-arg lazy-initializing field getters (`if (this.f == null) this.f = new T(); return this.f;`). */
    fun lazyInitGetters(receiverType: String): List<LazyInitGetter> {
        val out = ArrayList<LazyInitGetter>()
        for (cls in classChain(receiverType)) {
            val methods = RuntimeDependencies.methods(binary, cls) ?: continue
            for (m in methods) {
                val parsed = parseLazyInitGetter(m) ?: continue
                val fieldMem = parsed.first
                val fieldType = parsed.second
                val off = offsetOf(fieldMem.owner, fieldMem.name) ?: continue
                val layout = fieldAt(fieldMem.owner, off, 4) ?: continue
                out.add(LazyInitGetter(cls, m.name, m.descriptor, fieldType, off, layout))
            }
        }
        return out.distinctBy { "${it.methodName}${it.descriptor}" }
    }

    private fun parseLazyInitGetter(m: PlatformBytecode.Method): Pair<PlatformBytecode.Member, String>? {
        if ((m.access and 0x0001) == 0 || (m.access and 0x0428) != 0 || m.hasExceptionHandlers) return null
        val (params, ret) = parseMethodDescriptor(m.descriptor) ?: return null
        if (params.isNotEmpty() || ret == "void" || isPrimitive(ret)) return null
        val ins = m.instructions
        if (ins.size < 10 || ins.size > 16) return null
        if (ins.any { it.opcode == 182 || it.opcode == 184 || it.opcode == 185 || it.opcode == 186 }) return null
        if (ins[0].opcode != 42 || ins[0].local != 0 || ins[1].opcode != 180) return null
        val mem = ins[1].member ?: return null
        val fType = descriptorType(mem.descriptor) ?: return null
        if (fType != ret) return null
        val puts = ins.filter { it.opcode == 181 }.mapNotNull { it.member }
        if (puts.singleOrNull() != mem) return null
        val inits = ins.filter { it.opcode == 183 }.mapNotNull { it.member }
        val ctor = inits.singleOrNull() ?: return null
        if (ctor.name != "<init>" || ctor.descriptor != "()V" || ctor.owner != fType) return null
        val hasPublicCtor = RuntimeDependencies.methods(binary, fType).orEmpty()
            .any { it.name == "<init>" && it.descriptor == "()V" && (it.access and 0x0001) != 0 }
        if (!hasPublicCtor) return null
        // Verify shape: Pattern A (`astore_1; aload_1; ifnonnull`) or Pattern B (`ifnonnull; aload_0; new; dup; invokespecial; putfield; aload_0; getfield; areturn`).
        val tail = ins.last()
        if (tail.opcode != 176) return null
        val hasIfNonNull = ins.any { it.opcode == 199 }
        val hasNew = ins.any { it.opcode == 187 }
        if (!hasIfNonNull || !hasNew) return null
        return mem to fType
    }

    /** Public setter like `setAutowireCandidateResolver`: Assert.notNull + instanceof Aware -> setter(this) + putfield. */
    fun checkedAwareSetters(receiverType: String): List<CheckedAwareSetter> {
        val out = ArrayList<CheckedAwareSetter>()
        for (cls in classChain(receiverType)) {
            val methods = RuntimeDependencies.methods(binary, cls) ?: continue
            for (m in methods) {
                val parsed = parseCheckedAwareSetter(cls, m) ?: continue
                val mainOff = offsetOf(parsed.mainField.owner, parsed.mainField.name) ?: continue
                val backOff = offsetOf(parsed.backField.owner, parsed.backField.name) ?: continue
                if (parsed.mainField.width != 4 || parsed.backField.width != 4) continue
                out.add(CheckedAwareSetter(
                    owner = cls,
                    methodName = m.name,
                    descriptor = m.descriptor,
                    paramType = parsed.paramType,
                    mainOffset = mainOff,
                    awareType = parsed.awareType,
                    backSetterOwner = parsed.backSetterOwner,
                    backSetterName = parsed.backSetterName,
                    backSetterDescriptor = parsed.backSetterDescriptor,
                    backOffset = backOff
                ))
            }
        }
        return out
    }

    private data class ParsedCheckedSetter(
        val paramType: String,
        val mainField: FieldLayout,
        val awareType: String,
        val backSetterOwner: String,
        val backSetterName: String,
        val backSetterDescriptor: String,
        val backField: FieldLayout
    )

    private fun parseCheckedAwareSetter(owner: String, m: PlatformBytecode.Method): ParsedCheckedSetter? {
        if ((m.access and 0x0001) == 0 || (m.access and 0x0428) != 0 || m.hasExceptionHandlers) return null
        val (params, ret) = parseMethodDescriptor(m.descriptor) ?: return null
        if (params.size != 1 || ret != "void") return null
        val paramType = params.single()
        if (isPrimitive(paramType)) return null
        val ins = m.instructions
        if (ins.size !in 10..20) return null
        // Expect optional Assert.notNull(aload_1, ldc), instanceof Aware, invokeinterface aware.setBack(aload_0), putfield main
        var idx = 0
        if (!isLoadLocal1(ins[idx])) return null
        idx++
        if (idx + 2 < ins.size && (ins[idx].opcode == 18 || ins[idx].opcode == 19) &&
            ins[idx + 1].opcode == 184 && ins[idx + 1].member?.name == "notNull") {
            idx += 2
            if (!isLoadLocal1(ins.getOrNull(idx))) return null
            idx++
        }
        if (idx + 7 >= ins.size) return null
        if (ins[idx].opcode != 193) return null // instanceof (PlatformBytecode omits class operand)
        idx++
        if (ins[idx].opcode != 153) return null // ifeq
        idx++
        if (!isLoadLocal1(ins[idx])) return null
        idx++
        if (ins[idx].opcode == 192) idx++ // optional checkcast
        if (ins[idx].opcode !in setOf(58, 75, 76, 77, 78)) return null // astore_2
        val localSlot = when (ins[idx].opcode) { 75 -> 0; 76 -> 1; 77 -> 2; 78 -> 3; else -> ins[idx].local ?: return null }
        idx++
        if (!isLoadLocal(ins.getOrNull(idx), localSlot)) return null
        idx++
        if (ins.getOrNull(idx)?.opcode != 42) return null // aload_0
        idx++
        val backCall = ins.getOrNull(idx) ?: return null
        if (backCall.opcode != 185 && backCall.opcode != 182) return null
        val backMem = backCall.member ?: return null
        val awareType = backMem.owner
        idx++
        // Find concrete pure setter for backMem in any known RuntimeDependencies class
        val backSetterInfo = findUniqueImplementorPureSetter(paramType, backMem) ?: return null
        if (ins.getOrNull(idx)?.opcode != 42 || !isLoadLocal1(ins.getOrNull(idx + 1))) return null
        val put = ins.getOrNull(idx + 2) ?: return null
        if (put.opcode != 181 || ins.getOrNull(idx + 3)?.opcode != 177 || idx + 4 != ins.size) return null
        val mainMem = put.member ?: return null
        val wMain = storageWidth(mainMem.descriptor) ?: return null
        val wBack = storageWidth(backSetterInfo.second.descriptor) ?: return null
        return ParsedCheckedSetter(
            paramType = paramType,
            mainField = FieldLayout(mainMem.owner, mainMem.name, mainMem.descriptor, wMain),
            awareType = awareType,
            backSetterOwner = backSetterInfo.first,
            backSetterName = backMem.name,
            backSetterDescriptor = backMem.descriptor,
            backField = backSetterInfo.second.let { FieldLayout(it.owner, it.name, it.descriptor, wBack) }
        )
    }

    private fun findUniqueImplementorPureSetter(
        paramType: String,
        ifaceMethod: PlatformBytecode.Member
    ): Pair<String, PlatformBytecode.Member>? {
        val candidates = ArrayList<Pair<String, PlatformBytecode.Member>>()
        val depClasses = Hubs.of(binary).allHubs().map { it.name }.filterTo(LinkedHashSet()) { RuntimeDependencies.contains(binary, it) }
        for (cls in depClasses) {
            if (!isAssignable(cls, paramType) || !isAssignable(cls, ifaceMethod.owner)) continue
            val methods = RuntimeDependencies.methods(binary, cls) ?: continue
            for (m in methods) {
                if (m.name != ifaceMethod.name || m.descriptor != ifaceMethod.descriptor) continue
                val mem = pureSetterMember(cls, m) ?: fluentCheckedSetterMember(cls, m) ?: continue
                candidates.add(cls to mem)
            }
        }
        return candidates.distinctBy { "${it.second.owner}.${it.second.name}" }.singleOrNull()
    }

    /** Public immutable constructor-builder methods on `--runtime-classpath` class `C` (e.g. `withGenerator`). */
    fun immutableBuilders(owner: String): List<ImmutableBuilder> {
        val methods = RuntimeDependencies.methods(binary, owner) ?: return emptyList()
        val out = ArrayList<ImmutableBuilder>()
        for (m in methods) {
            parseImmutableBuilder(owner, m)?.let(out::add)
        }
        return out
    }

    /** Proves from bytecode whether `cls.<init>desc` forwards all params to `expectedSuper.<init>expectedSuperDesc` plus pure default initializers. */
    fun isPureDelegatingConstructor(cls: String, desc: String, expectedSuper: String, expectedSuperDesc: String): Boolean {
        val m = RuntimeDependencies.methods(binary, cls).orEmpty()
            .firstOrNull { it.name == "<init>" && it.descriptor == desc } ?: return false
        val summary = parseCtorBytecode(binary, cls, m) ?: return false
        return summary.pure && summary.superOwner == expectedSuper && summary.superDesc == expectedSuperDesc &&
            summary.nullBridgedArgs == 0 && summary.forwardedArgs == parseMethodDescriptor(desc)?.first?.size
    }

    /** Proves whether `parent.<init>()V` simply passes [expectedNullCount] nulls to `parent.<init>targetDesc`. */
    fun canBridgeNullArgsToNoArgCtor(parent: String, targetDesc: String, expectedNullCount: Int): Boolean {
        val m = RuntimeDependencies.methods(binary, parent).orEmpty()
            .firstOrNull { it.name == "<init>" && it.descriptor == "()V" } ?: return false
        val summary = parseCtorBytecode(binary, parent, m) ?: return false
        return summary.pure && summary.superOwner == parent && summary.superDesc == targetDesc &&
            summary.nullBridgedArgs == expectedNullCount && summary.defaults.isEmpty()
    }

    /** Aggregates bytecode-proved constant/empty-alloc field initializers across inlined `<init>()V` classes. */
    fun inlinedCtorDefaults(classes: List<String>): InlinedCtorDefaults {
        val acc = CtorDefaultsAccumulator()
        for (cls in classes) {
            val methods = RuntimeDependencies.methods(binary, cls) ?: jdkMethodsFor(binary, cls) ?: continue
            val m = methods.firstOrNull { it.name == "<init>" && it.descriptor == "()V" } ?: continue
            val summary = parseCtorBytecode(binary, cls, m, followThisDelegation = true) ?: continue
            if (!summary.pure) continue
            acc.record(cls, summary.defaults)
        }
        return acc.build()
    }

    /** Aggregates bytecode-proved non-parameter field defaults along `(cls, descriptor)` and its `super.<init>` chain. */
    fun inlinedCtorDefaultsFor(cls: String, descriptor: String): InlinedCtorDefaults {
        val acc = CtorDefaultsAccumulator()
        var curCls: String? = cls
        var curDesc = descriptor
        var hops = 0
        while (curCls != null && curCls != "java.lang.Object" && hops++ < 16) {
            val methods = RuntimeDependencies.methods(binary, curCls) ?: jdkMethodsFor(binary, curCls) ?: break
            val ctor = methods.firstOrNull { it.name == "<init>" && it.descriptor == curDesc } ?: break
            val summary = parseCtorBytecode(binary, curCls, ctor, followThisDelegation = true, bindUnknownParams = true) ?: break
            if (!summary.pure) break
            acc.record(curCls, summary.defaults)
            for ((mem, _) in summary.defaults) {
                if (mem.owner != "java.lang.Object" && isSubclassOrSame(cls, mem.owner)) acc.seen.add(mem.owner)
            }
            val nextCls = summary.superOwner
            val nextDesc = summary.superDesc
            if (nextCls == curCls && nextDesc == curDesc) break
            curCls = nextCls
            curDesc = nextDesc
        }
        return acc.build()
    }

    private class CtorDefaultsAccumulator {
        val seen = LinkedHashSet<String>()
        private val constants = LinkedHashSet<Pair<Int, Long>>()
        private val boolPairs = LinkedHashSet<Long>()
        private val singletons = LinkedHashSet<String>()
        private val emptyAllocs = LinkedHashSet<String>()
        private val constFieldNames = HashMap<Pair<Int, Long>, MutableSet<String>>()
        private val logIfaces = LinkedHashSet<String>()
        private val logFieldNames = LinkedHashSet<String>()
        private val explicitZeroFieldNames = LinkedHashSet<String>()
        private val stringLiterals = LinkedHashSet<String>()
        private val stringLiteralFieldNames = HashMap<String, MutableSet<String>>()
        private val arrayAllocs = LinkedHashSet<DefaultFieldVal.ArrayAlloc>()
        private val factoryValues = LinkedHashSet<DefaultFieldVal.FactoryValue>()
        private var hasClassLoaderOfSelf = false
        private val classLoaderFieldNames = LinkedHashSet<String>()
        private val selfLambdaOwners = LinkedHashSet<String>()

        fun record(cls: String, defaults: List<Pair<PlatformBytecode.Member, DefaultFieldVal>>) {
            seen.add(cls)
            val classBools = ArrayList<Long>()
            for ((mem, v) in defaults) {
                when (v) {
                    is DefaultFieldVal.Primitive -> {
                        if (mem.descriptor == "Z") classBools.add(v.bits and 1L)
                        if (v.bits != 0L) {
                            constants.add(v.width to v.bits)
                            constFieldNames.getOrPut(v.width to v.bits) { LinkedHashSet() }.add(mem.name)
                        } else {
                            explicitZeroFieldNames.add(mem.name)
                        }
                    }
                    is DefaultFieldVal.StaticSingletonType -> singletons.add(v.fieldType)
                    is DefaultFieldVal.EmptyAlloc -> emptyAllocs.add(v.cls)
                    is DefaultFieldVal.LogOfSelf -> {
                        logIfaces.add(v.iface)
                        logFieldNames.add(mem.name)
                    }
                    is DefaultFieldVal.StringLit -> {
                        stringLiterals.add(v.text)
                        stringLiteralFieldNames.getOrPut(v.text) { LinkedHashSet() }.add(mem.name)
                    }
                    is DefaultFieldVal.ArrayAlloc -> arrayAllocs.add(v)
                    is DefaultFieldVal.FactoryValue -> factoryValues.add(v)
                    DefaultFieldVal.ClassLoaderOfSelf -> {
                        hasClassLoaderOfSelf = true
                        classLoaderFieldNames.add(mem.name)
                    }
                    is DefaultFieldVal.SelfLambda -> selfLambdaOwners.add(v.owner)
                }
            }
            for (i in classBools.indices) {
                for (j in i + 1 until classBools.size) {
                    val a = classBools[i]; val b = classBools[j]
                    boolPairs.add((b shl 8) or a)
                    boolPairs.add((a shl 8) or b)
                }
            }
        }

        fun build(): InlinedCtorDefaults = InlinedCtorDefaults(
            seen, constants, boolPairs, singletons, emptyAllocs, constFieldNames, logIfaces, logFieldNames, explicitZeroFieldNames,
            stringLiterals, stringLiteralFieldNames, arrayAllocs, factoryValues, hasClassLoaderOfSelf, classLoaderFieldNames,
            selfLambdaOwners
        )
    }

    /** Bytecode-proved constructors on [cls] that only delegate `super()` and store each parameter directly to an instance field. */
    fun simpleFieldAssigningCtors(cls: String): List<Pair<String, Map<Int, PlatformBytecode.Member>>> {
        val out = ArrayList<Pair<String, Map<Int, PlatformBytecode.Member>>>()
        for (m in RuntimeDependencies.methods(binary, cls).orEmpty()) {
            if (m.name != "<init>") continue
            val (params, _) = parseMethodDescriptor(m.descriptor) ?: continue
            if (params.isEmpty()) continue
            val pf = traceCtorPutfields(binary, cls, m) ?: continue
            if (pf.size == params.size) out.add(m.descriptor to pf)
        }
        return out
    }

    private fun parseImmutableBuilder(owner: String, m: PlatformBytecode.Method): ImmutableBuilder? {
        if ((m.access and 0x0001) == 0 || (m.access and 0x0420) != 0 || m.hasExceptionHandlers) return null
        val isStatic = (m.access and 0x0008) != 0
        val (params, ret) = parseMethodDescriptor(m.descriptor) ?: return null
        if (ret != owner) return null
        val ins = m.instructions
        if (ins.isEmpty()) return null
        var idx = 0
        var hasNotNull = false
        // Optional Assert guards on parameters
        while (idx + 2 < ins.size && isParamLoad(ins[idx], params, isStatic) != null &&
            ins[idx + 1].opcode in setOf(18, 19) &&
            ins[idx + 2].opcode == 184 && ins[idx + 2].member?.let {
                it.owner == "org.springframework.util.Assert" && it.name in setOf("notNull", "hasText", "noNullElements")
            } == true
        ) {
            hasNotNull = true
            idx += 3
        }
        if (idx + 4 >= ins.size) return null
        // new C; dup
        if (ins[idx].opcode != 187 || ins[idx + 1].opcode != 89) return null
        idx += 2

        fun parseCtorArgs(targetOwner: String, allowNested: Boolean): Pair<List<BuilderArg>, PlatformBytecode.Member>? {
            val out = ArrayList<BuilderArg>()
            while (idx < ins.size) {
                val cur = ins[idx]
                if (cur.opcode == 183) {
                    val mem = cur.member ?: return null
                    if (mem.owner != targetOwner || mem.name != "<init>") return null
                    idx++
                    return out to mem
                }
                when {
                    cur.opcode == 1 -> { out.add(BuilderArg.Null); idx++ }
                    cur.opcode == 3 -> { out.add(BuilderArg.BoolConst(false)); idx++ }
                    cur.opcode == 4 -> { out.add(BuilderArg.BoolConst(true)); idx++ }
                    !isStatic && cur.opcode == 42 && idx + 1 < ins.size && ins[idx + 1].opcode == 180 -> {
                        val fMem = ins[idx + 1].member ?: return null
                        val w = storageWidth(fMem.descriptor) ?: return null
                        val fOff = offsetOf(fMem.owner, fMem.name)
                        out.add(BuilderArg.SelfField(fOff, FieldLayout(fMem.owner, fMem.name, fMem.descriptor, w)))
                        idx += 2
                    }
                    allowNested && cur.opcode == 187 && idx + 1 < ins.size && ins[idx + 1].opcode == 89 -> {
                        val innerCls = cur.member?.owner ?: (findNewClassName(ins, idx) ?: return null)
                        idx += 2
                        val (innerArgs, innerInit) = parseCtorArgs(innerCls, allowNested = false) ?: return null
                        val innerLayout = constructorLayout(innerCls, innerInit.descriptor) ?: return null
                        val (innerCtorParams, _) = parseMethodDescriptor(innerInit.descriptor) ?: return null
                        if (innerArgs.size != innerCtorParams.size) return null
                        out.add(BuilderArg.NestedAlloc(innerCls, innerLayout, innerArgs))
                    }
                    else -> {
                        val pIdx = isParamLoad(cur, params, isStatic = isStatic) ?: return null
                        out.add(BuilderArg.Param(pIdx))
                        idx++
                    }
                }
            }
            return null
        }

        val (sources, initMem) = parseCtorArgs(owner, allowNested = true) ?: return null
        val areturn = ins.getOrNull(idx) ?: return null
        if (areturn.opcode != 176 || idx + 1 != ins.size) return null
        val ctorLayout = constructorLayout(owner, initMem.descriptor) ?: return null
        val (ctorParams, _) = parseMethodDescriptor(initMem.descriptor) ?: return null
        if (sources.size != ctorParams.size) return null
        return ImmutableBuilder(owner, m.name, m.descriptor, params, hasNotNull, ctorLayout, sources, isStatic)
    }

    private fun classChain(type: String): List<String> {
        val out = ArrayList<String>()
        var cur: String? = type
        var hops = 0
        while (cur != null && hops++ < 32) {
            out.add(cur)
            cur = superClassOf(cur)
        }
        return out
    }

    companion object {
        private val instances = WeakHashMap<BinaryFile, RuntimeDependencyFields>()

        fun isAssignable(binary: BinaryFile, source: String, target: String): Boolean {
            val src = if (source.startsWith("[")) io.vlinx.image.analyzer.util.ClassNameUtils.descriptorToType(source) else source
            val tgt = if (target.startsWith("[")) io.vlinx.image.analyzer.util.ClassNameUtils.descriptorToType(target) else target
            if (src == tgt) return true
            if (tgt == "java.lang.Object" && !isPrimitive(src)) return true
            if (src == "null") return !isPrimitive(tgt)
            if (src.endsWith("[]") || tgt.endsWith("[]")) return src == tgt
            if (isPrimitive(src) || isPrimitive(tgt)) return false
            val visited = HashSet<String>()
            val queue = ArrayDeque(listOf(src))
            val hubs = Hubs.of(binary)
            while (queue.isNotEmpty()) {
                val c = queue.removeFirst()
                if (!visited.add(c)) continue
                if (c == tgt) return true
                (hubs.hub(c)?.superName ?: RuntimeDependencies.superClass(binary, c))?.let(queue::add)
                hubs.interfacesOf(c).forEach(queue::add)
                hubs.hub(c)?.interfaces?.forEach(queue::add)
            }
            return false
        }

        private sealed interface EqToken {
            data class Call(val methodName: String) : EqToken
            data class Cmp(val mem: PlatformBytecode.Member, val width: Int) : EqToken
        }

        private sealed interface InitKind {
            data class Const(val bits: Long) : InitKind
            data class NewObj(val cls: String) : InitKind
            data class StrLit(val text: String) : InitKind
            data class Param(val index: Int) : InitKind
            data object AnyOther : InitKind
        }

        fun of(binary: BinaryFile): RuntimeDependencyFields = synchronized(instances) {
            instances.getOrPut(binary) { createLazy(binary) }
        }

        private fun isPrimitive(t: String) =
            t in setOf("boolean", "byte", "char", "short", "int", "long", "float", "double", "void")

        fun storageWidth(desc: String): Int? = when {
            desc == "Z" || desc == "B" -> 1
            desc == "C" || desc == "S" -> 2
            desc == "I" || desc == "F" -> 4
            desc == "J" || desc == "D" -> 8
            desc.startsWith("L") && desc.endsWith(";") -> 4
            desc.startsWith("[") -> 4
            else -> null
        }

        fun descriptorType(desc: String): String? = parseTypeDescriptor(desc, 0)?.let { (t, next) ->
            if (next == desc.length) t else null
        }

        internal fun parseMethodDescriptor(desc: String): Pair<List<String>, String>? {
            if (!desc.startsWith("(")) return null
            val close = desc.indexOf(')')
            if (close < 1) return null
            val params = ArrayList<String>()
            var pos = 1
            while (pos < close) {
                val (t, next) = parseTypeDescriptor(desc, pos) ?: return null
                params.add(t)
                pos = next
            }
            if (pos != close) return null
            val (ret, end) = parseTypeDescriptor(desc, close + 1) ?: return null
            if (end != desc.length) return null
            return params to ret
        }

        private fun parseTypeDescriptor(desc: String, start: Int): Pair<String, Int>? {
            if (start >= desc.length) return null
            return when (desc[start]) {
                'Z' -> "boolean" to (start + 1)
                'B' -> "byte" to (start + 1)
                'C' -> "char" to (start + 1)
                'S' -> "short" to (start + 1)
                'I' -> "int" to (start + 1)
                'F' -> "float" to (start + 1)
                'J' -> "long" to (start + 1)
                'D' -> "double" to (start + 1)
                'V' -> "void" to (start + 1)
                '[' -> {
                    val (elem, next) = parseTypeDescriptor(desc, start + 1) ?: return null
                    if (elem == "void") null else "$elem[]" to next
                }
                'L' -> {
                    val semi = desc.indexOf(';', start + 1)
                    if (semi <= start + 1) null
                    else desc.substring(start + 1, semi).replace('/', '.') to (semi + 1)
                }
                else -> null
            }
        }

        private fun isLoadLocal(insn: PlatformBytecode.Instruction?, slot: Int): Boolean {
            if (insn == null) return false
            return when (insn.opcode) {
                21, 22, 23, 24, 25 -> insn.local == slot
                26, 30, 34, 38, 42 -> slot == 0
                27, 31, 35, 39, 43 -> slot == 1
                28, 32, 36, 40, 44 -> slot == 2
                29, 33, 37, 41, 45 -> slot == 3
                else -> false
            }
        }

        private fun isLoadLocal1(insn: PlatformBytecode.Instruction?): Boolean = isLoadLocal(insn, 1)

        private fun isParamLoad(insn: PlatformBytecode.Instruction, params: List<String>, isStatic: Boolean): Int? {
            val slot = when (insn.opcode) {
                21, 22, 23, 24, 25 -> insn.local
                26, 30, 34, 38, 42 -> 0
                27, 31, 35, 39, 43 -> 1
                28, 32, 36, 40, 44 -> 2
                29, 33, 37, 41, 45 -> 3
                else -> return null
            }
            var curSlot = if (isStatic) 0 else 1
            for (i in params.indices) {
                if (curSlot == slot) return i
                curSlot += if (params[i] in setOf("long", "double")) 2 else 1
            }
            return null
        }

        /** Pure single-field getter of any visibility: `aload_0; getfield owner.f:D; <x>return`. */
        fun pureGetterMember(owner: String, m: PlatformBytecode.Method): PlatformBytecode.Member? {
            if ((m.access and 0x0428) != 0 || m.hasExceptionHandlers) return null
            if (!m.descriptor.startsWith("()")) return null
            val ins = m.instructions
            if (ins.size != 3 || ins[0].opcode != 42 || ins[1].opcode != 180) return null
            val mem = ins[1].member ?: return null
            if (mem.owner != owner && !isAncestorField(owner, mem)) { /* check later against chain */ }
            val expectedReturnOp = when (mem.descriptor) {
                "Z", "B", "C", "S", "I" -> 172
                "J" -> 173
                "F" -> 174
                "D" -> 175
                else -> if (mem.descriptor.startsWith("L") || mem.descriptor.startsWith("[")) 176 else return null
            }
            if (ins[2].opcode != expectedReturnOp) return null
            val exactDesc = "()${mem.descriptor}" == m.descriptor
            val refWidening = expectedReturnOp == 176 &&
                (m.descriptor.startsWith("()L") || m.descriptor.startsWith("()["))
            if (!exactDesc && !refWidening) return null
            return mem
        }

        /** Pure single-field setter of any visibility: `aload_0; <x>load_1; putfield f:D; return`, or boxed `Boolean.valueOf`. */
        fun pureSetterMember(owner: String, m: PlatformBytecode.Method): PlatformBytecode.Member? {
            if ((m.access and 0x0428) != 0 || m.hasExceptionHandlers) return null
            val ins = m.instructions
            if (ins.size == 5 && ins[0].opcode == 42 && isLoadLocal1(ins[1]) &&
                ins[2].opcode == 184 && ins[2].member?.let {
                    it.owner == "java.lang.Boolean" && it.name == "valueOf" && it.descriptor == "(Z)Ljava/lang/Boolean;"
                } == true &&
                ins[3].opcode == 181 && ins[4].opcode == 177 && m.descriptor == "(Z)V"
            ) {
                val mem = ins[3].member ?: return null
                return if (mem.descriptor == "Ljava/lang/Boolean;") mem else null
            }
            if (ins.size != 4 || ins[0].opcode != 42 || ins[2].opcode != 181 || ins[3].opcode != 177) return null
            val mem = ins[2].member ?: return null
            val refToObj = mem.descriptor == "Ljava/lang/Object;" && m.descriptor.startsWith("(L") && m.descriptor.endsWith(";)V")
            if ("(${mem.descriptor})V" != m.descriptor && !refToObj) return null
            if (!isLoadLocal1(ins[1])) return null
            return mem
        }

        /**
         * Null-guarded single-field setter: `aload_1; ifnull END; aload_0; aload_1; putfield f:L...; return`.
         * (e.g. `JpaRepositoryFactoryBean.setQueryMethodFactory(JpaQueryMethodFactory)`).
         */
        fun nullGuardedSetterMember(owner: String, m: PlatformBytecode.Method): PlatformBytecode.Member? {
            if ((m.access and 0x0428) != 0 || m.hasExceptionHandlers) return null
            val ins = m.instructions
            if (ins.size != 6 || !isLoadLocal1(ins[0]) || ins[1].opcode != 198 ||
                ins[2].opcode != 42 || !isLoadLocal1(ins[3]) || ins[4].opcode != 181 || ins[5].opcode != 177
            ) return null
            if (ins[1].branchTarget != ins[5].offset) return null
            val mem = ins[4].member ?: return null
            val refToObj = mem.descriptor == "Ljava/lang/Object;" && m.descriptor.startsWith("(L") && m.descriptor.endsWith(";)V")
            if ("(${mem.descriptor})V" != m.descriptor && !refToObj) return null
            return mem
        }

        /**
         * Fluent single-field setter with optional `Assert.notNull` guard:
         * `[aload_1; ldc ...; invokestatic Assert.notNull]; aload_0; <x>load_1; putfield f:D; aload_0; areturn`.
         */
        fun fluentCheckedSetterMember(owner: String, m: PlatformBytecode.Method): PlatformBytecode.Member? {
            if ((m.access and 0x0428) != 0 || m.hasExceptionHandlers) return null
            val ins = m.instructions
            val tailStart = when {
                ins.size == 5 -> 0
                ins.size == 8 && isLoadLocal1(ins[0]) && ins[1].opcode in setOf(18, 19) &&
                    ins[2].opcode == 184 && ins[2].member?.let {
                        it.owner == "org.springframework.util.Assert" && it.name == "notNull"
                    } == true -> 3
                else -> return null
            }
            if (ins[tailStart].opcode != 42 || !isLoadLocal1(ins[tailStart + 1]) ||
                ins[tailStart + 2].opcode != 181 || ins[tailStart + 3].opcode != 42 || ins[tailStart + 4].opcode != 176
            ) return null
            val mem = ins[tailStart + 2].member ?: return null
            val expectedDesc = "(${mem.descriptor})L${owner.replace('.', '/')};"
            if (m.descriptor != expectedDesc) return null
            return mem
        }

        private fun isAncestorField(owner: String, mem: PlatformBytecode.Member): Boolean = true

        private fun createLazy(binary: BinaryFile): RuntimeDependencyFields {
            val mapping = binary.svmMapping()
            val hubs = Hubs.of(binary)
            val depClasses = hubs.allHubs().map { it.name }.filterTo(LinkedHashSet()) { RuntimeDependencies.contains(binary, it) }
            if (depClasses.isEmpty()) {
                return RuntimeDependencyFields(binary, hubs, emptySet(), emptyMap(), emptyMap())
            }
            val methodsByClass = HashMap<String, MutableList<io.vlinx.image.analyzer.meta.svm.SVMMethodMapping.MethodInfo>>()
            val factoryMethodsByShortName = HashMap<String, MutableList<io.vlinx.image.analyzer.meta.svm.SVMMethodMapping.MethodInfo>>()
            for (info in mapping.getMappedMethods().values) {
                val cls = info.className
                if (cls in depClasses) {
                    methodsByClass.getOrPut(cls) { ArrayList() }.add(info)
                } else if (cls == "com.oracle.svm.core.code.FactoryMethodHolder") {
                    val ctorPrefix = PlatformConstructorFactories.extractSimpleClassName(info.methodName)?.first.orEmpty()
                    if (ctorPrefix.isNotEmpty()) {
                        factoryMethodsByShortName.getOrPut(ctorPrefix) { ArrayList() }.add(info)
                    }
                }
            }
            return RuntimeDependencyFields(binary, hubs, depClasses, methodsByClass, factoryMethodsByShortName)
        }

        private fun isCopyInitCandidate(m: PlatformBytecode.Method): Boolean {
            val (params, _) = parseMethodDescriptor(m.descriptor) ?: return false
            return params.size == 1 && !isPrimitive(params[0])
        }

        private fun tailReturnOf(binary: BinaryFile, ssa: SsaFunction, blk: SsaBlock): Stmt.Return? {
            val last = blk.stmts.lastOrNull()
            if (last is Stmt.Return) return last
            if (last is Stmt.Branch) {
                val mapping = binary.svmMapping()
                fun isSafepointTarget(target: Long): Boolean {
                    var cur = target
                    val seen = HashSet<Long>()
                    while (cur in ssa.blocks && seen.add(cur)) {
                        val tb = ssa.blocks[cur] ?: return false
                        if (tb.stmts.isEmpty() && tb.succ.size == 1) {
                            cur = tb.succ.single()
                            continue
                        }
                        if (tb.stmts.isEmpty() && tb.succ.isEmpty() && tb.externalJumpTarget != null) {
                            cur = tb.externalJumpTarget!!
                            continue
                        }
                        return tb.stmts.all {
                            it is Stmt.Assign || it is Stmt.Return || it is Stmt.Terminate ||
                                (it is Stmt.Call && isBenignSvmRuntimeCall(binary, it))
                        } && tb.stmts.any { it is Stmt.Call }
                    }
                    val name = mapping.getMethodName(cur)
                    return io.vlinx.image.analyzer.ir1.analysis.NativeTailSafepoint.isPreservingStub(name)
                }
                val retTarget = when {
                    isSafepointTarget(last.taken) -> last.fallthrough
                    isSafepointTarget(last.fallthrough) -> last.taken
                    else -> null
                } ?: return null
                val rb = ssa.blocks[retTarget] ?: return null
                if (rb.stmts.all { it is Stmt.Assign || it is Stmt.Return }) {
                    return rb.stmts.lastOrNull() as? Stmt.Return
                }
            }
            return null
        }

        private fun isBenignSvmRuntimeCall(binary: BinaryFile, st: Stmt.Call): Boolean {
            val tn = st.site.target?.let { binary.svmMapping().getMethodName(it) } ?: return false
            return io.vlinx.image.analyzer.meta.svm.SvmRuntimeStubs.isWriteBarrier(tn) ||
                io.vlinx.image.analyzer.ir1.analysis.NativeTailSafepoint.isPreservingStub(tn) ||
                ClassInitialization.of(binary).isTypeReachedOnly(st.site)
        }

        private fun proveStandaloneGetter(binary: BinaryFile, addr: Long, mem: PlatformBytecode.Member): Long? {
            val w = storageWidth(mem.descriptor) ?: return null
            val flow = NativeStaticInitialization.graph(binary, addr, true) ?: return null
            val ssa = try { SsaBuilder(flow, TargetAbi.of(binary)).build() } catch (_: Throwable) { return null }
            val roots = ExpressionRoots()
            val loads = LinkedHashSet<Long>()
            for (b in ssa.blocks.values) {
                for (st in b.stmts) {
                    if (st is Stmt.Call && !isBenignSvmRuntimeCall(binary, st)) return null
                    if (st is Stmt.Return) {
                        val rax = st.env[TargetAbi.current().intRetLoc] ?: return null
                        extractThisFieldLoad(rax, w, roots)?.let(loads::add) ?: return null
                    }
                }
            }
            return loads.singleOrNull()
        }

        /** Pure 0-arg void single-field null/zero-clearing mutator: `aload_0; aconst_null/iconst_0/lconst_0; putfield f; return`. */
        fun pureZeroClearingMutatorMember(owner: String, m: PlatformBytecode.Method): PlatformBytecode.Member? {
            if ((m.access and 0x0428) != 0 || m.hasExceptionHandlers) return null
            if (m.descriptor != "()V") return null
            val ins = m.instructions
            if (ins.size != 4) return null
            if (ins[0].opcode != 42 && !(ins[0].opcode == 25 && ins[0].local == 0)) return null
            if (ins[2].opcode != 181 || ins[3].opcode != 177) return null
            val mem = ins[2].member ?: return null
            val zeroMatchesDesc = when (ins[1].opcode) {
                1 -> mem.descriptor.startsWith("L") || mem.descriptor.startsWith("[")
                3 -> mem.descriptor in setOf("Z", "B", "C", "S", "I")
                9 -> mem.descriptor == "J"
                else -> false
            }
            if (!zeroMatchesDesc) return null
            return mem
        }

        private fun proveStandaloneSetter(binary: BinaryFile, addr: Long, mem: PlatformBytecode.Member): Long? {
            val w = storageWidth(mem.descriptor) ?: return null
            val flow = NativeStaticInitialization.graph(binary, addr, true) ?: return null
            val ssa = try { SsaBuilder(flow, TargetAbi.of(binary)).build() } catch (_: Throwable) { return null }
            val roots = ExpressionRoots()
            val rdi = Expr.Entry(TargetAbi.current().intArg(0), 8)
            val offsets = LinkedHashSet<Long>()
            for (b in ssa.blocks.values) {
                for (st in b.stmts) {
                    if (st is Stmt.Call && !isBenignSvmRuntimeCall(binary, st)) return null
                    if (st is Stmt.Store) {
                        val (base, off) = addConst(st.target, roots)
                        if (roots.resolve(base) == rdi && off >= 4 && st.width == w) {
                            offsets.add(off)
                        }
                    }
                }
            }
            return offsets.singleOrNull()
        }

        private fun proveStandaloneZeroClearingMutator(binary: BinaryFile, addr: Long, mem: PlatformBytecode.Member): Long? {
            val w = storageWidth(mem.descriptor) ?: return null
            val flow = NativeStaticInitialization.graph(binary, addr, true) ?: return null
            val ssa = try { SsaBuilder(flow, TargetAbi.of(binary)).build() } catch (_: Throwable) { return null }
            val roots = ExpressionRoots()
            val rdi = Expr.Entry(TargetAbi.current().intArg(0), 8)
            val rsp = Expr.Entry(TargetAbi.current().spLoc, 8)
            val r15 = Expr.Entry(TargetAbi.current().threadLoc, 8)
            fun isZeroValue(e: Expr): Boolean {
                var cur = roots.resolve(e)
                while (cur is Expr.Trunc || cur is Expr.Ext) {
                    cur = roots.resolve(if (cur is Expr.Trunc) cur.a else (cur as Expr.Ext).a)
                }
                return (cur as? Expr.Const)?.value == 0L
            }
            fun isCardTableTarget(e: Expr): Boolean {
                var found = false
                SsaBuilder.rewrite(e) { n ->
                    val r = roots.resolve(n)
                    if (r is Expr.Entry && (r.loc == TargetAbi.current().threadLoc || r.loc == TargetAbi.current().heapBaseLoc)) found = true
                    else if (r is Expr.Binary && (r.op == BinOp.SHR || r.op == BinOp.SAR)) found = true
                    null
                }
                return found
            }
            val offsets = LinkedHashSet<Long>()
            for (b in ssa.blocks.values) {
                for (st in b.stmts) {
                    if (st is Stmt.Call && !isBenignSvmRuntimeCall(binary, st)) return null
                    if (st is Stmt.Store) {
                        val (base, off) = addConst(st.target, roots)
                        val rBase = roots.resolve(base)
                        if (rBase == rsp || rBase == r15) continue
                        if (rBase == rdi) {
                            if (off < 4L || st.width != w || !isZeroValue(st.value)) return null
                            offsets.add(off)
                        } else if (st.width == 1 && isCardTableTarget(st.target)) {
                            continue
                        } else {
                            return null
                        }
                    }
                }
            }
            return offsets.singleOrNull()
        }

        /**
         * Match a bytecode method with ONE `getfield` read on `this` after an optional anchor call,
         * passing the loaded value to the immediately following target call or type-test.
         */
        private fun proveFirstThisFieldBeforeCall(
        binary: BinaryFile,
        cls: String,
        method: PlatformBytecode.Method,
        addr: Long
    ): Pair<Long, PlatformBytecode.Member>? {
        if ((method.access and 0x0008) != 0 || method.hasExceptionHandlers) return null
        val ins = method.instructions
        if (ins.size < 4) return null
        // Pure getters declared on `cls` (so `this.getX()` expands to `this.x`).
        val pureGettersByNameDesc = HashMap<Pair<String, String>, PlatformBytecode.Member>()
        for (m in RuntimeDependencies.methods(binary, cls).orEmpty()) {
            pureGetterMember(cls, m)?.let { pureGettersByNameDesc[m.name to m.descriptor] = it }
        }
        // Scan straight-line prefix up to the first external/non-pure-getter, non-<init> call.
        var anchorMember: PlatformBytecode.Member? = null
        val thisFields = LinkedHashSet<PlatformBytecode.Member>()
        var i = 0
        while (i < ins.size) {
            val cur = ins[i]
            // Stop at any control-flow branch/return before anchor.
            if (cur.opcode in 153..177 || cur.opcode in 198..199 || cur.opcode == 191) break
            if (cur.opcode == 42 || (cur.opcode == 25 && cur.local == 0)) {
                val next = ins.getOrNull(i + 1)
                if (next != null && next.opcode == 180 && next.member != null) {
                    thisFields.add(next.member)
                    i += 2; continue
                }
                if (next != null && next.opcode in setOf(182, 183) && next.member != null && next.member.owner == cls) {
                    val gMem = pureGettersByNameDesc[next.member.name to next.member.descriptor]
                    if (gMem != null) {
                        thisFields.add(gMem)
                        i += 2; continue
                    }
                    // Other call on `this` before anchor — fail closed.
                    return null
                }
                // `this` escaped to another instruction before anchor — fail closed.
                return null
            }
            if (cur.opcode in setOf(182, 184, 185) && cur.member != null) {
                anchorMember = cur.member
                break
            }
            if (cur.opcode == 183 && cur.member != null && cur.member.name != "<init>") {
                anchorMember = cur.member
                break
            }
            i++
        }
        val anchor = anchorMember ?: return null
        val soleField = thisFields.singleOrNull() ?: return null
        val width = storageWidth(soleField.descriptor) ?: return null
        val targetQName = "${anchor.owner}.${anchor.name}"

        val flow = NativeStaticInitialization.graph(binary, addr, false) ?: return null
        val ssa = try { SsaBuilder(flow, TargetAbi.of(binary)).build() } catch (_: Throwable) { return null }
        val mapping = binary.svmMapping()
        val roots = ExpressionRoots()
        val rdiEntry = Expr.Entry(TargetAbi.current().intArg(0), 8)

        // Find the unique anchor call in `ssa` and collect all direct `entry(rdi) + off` loads on the prefix path.
        val anchorCalls = ArrayList<Pair<SsaBlock, Int>>()
        for (b in ssa.blocks.values) {
            for ((idx, st) in b.stmts.withIndex()) {
                if (st is Stmt.Call && st.site.target?.let(mapping::getMethodName) == targetQName) {
                    anchorCalls.add(b to idx)
                }
            }
        }
        val (anchorBlk, anchorIdx) = anchorCalls.singleOrNull() ?: return null

        // Collect blocks on paths from `ssa.entry` to `anchorBlk` (without passing beyond `anchorBlk`).
        val canReachAnchor = HashSet<Long>()
        val rev = HashMap<Long, MutableList<Long>>()
        for (b in ssa.blocks.values) {
            for (s in b.succ) rev.getOrPut(s) { ArrayList() }.add(b.start)
        }
        val rq = ArrayDeque<Long>().apply { add(anchorBlk.start) }
        while (rq.isNotEmpty()) {
            val u = rq.removeFirst()
            if (!canReachAnchor.add(u)) continue
            rev[u].orEmpty().forEach(rq::add)
        }
        val prefixBlks = HashSet<Long>()
        val fq = ArrayDeque<Long>().apply { add(ssa.entry) }
        while (fq.isNotEmpty()) {
            val u = fq.removeFirst()
            if (u !in canReachAnchor || !prefixBlks.add(u)) continue
            if (u != anchorBlk.start) ssa.blocks[u]?.succ?.forEach(fq::add)
        }
        if (anchorBlk.start !in prefixBlks) return null

        val observedOffsets = LinkedHashSet<Long>()
        fun isRdiEntry(e: Expr, seen: MutableSet<SsaValue> = HashSet()): Boolean {
            val r = roots.resolve(e)
            if (r == rdiEntry) return true
            if (r is Expr.Use && r.value.isPhi && seen.add(r.value)) {
                val phiIns = r.value.phiInputs?.values.orEmpty()
                return phiIns.isNotEmpty() &&
                    phiIns.any { isRdiEntry(it, seen) } &&
                    phiIns.all { p ->
                        val rp = roots.resolve(p)
                        rp is Expr.Unknown || isRdiEntry(p, seen)
                    }
            }
            return false
        }
        fun scanExpr(e: Expr, depth: Int = 0) {
            if (depth > 32) return
            when (val r = roots.resolve(e)) {
                is Expr.Load -> {
                    val a = roots.resolve(r.address)
                    if (a is Expr.Binary && a.op == BinOp.ADD) {
                        val l = roots.resolve(a.a); val rr = roots.resolve(a.b)
                        val off = when {
                            isRdiEntry(l) -> (rr as? Expr.Const)?.value
                            isRdiEntry(rr) -> (l as? Expr.Const)?.value
                            else -> null
                        }
                        if (off != null && off >= 4L) {
                            if (r.width == width) observedOffsets.add(off) else observedOffsets.add(-off)
                        }
                    }
                    scanExpr(r.address, depth + 1)
                }
                is Expr.Binary -> { scanExpr(r.a, depth + 1); scanExpr(r.b, depth + 1) }
                is Expr.Unary -> scanExpr(r.a, depth + 1)
                is Expr.Ext -> scanExpr(r.a, depth + 1)
                is Expr.Trunc -> scanExpr(r.a, depth + 1)
                is Expr.Flags -> { scanExpr(r.a, depth + 1); scanExpr(r.b, depth + 1) }
                is Expr.Cond -> scanExpr(r.flags, depth + 1)
                else -> Unit
            }
        }
        for (u in prefixBlks) {
            val b = ssa.blocks[u] ?: continue
            val limit = if (u == anchorBlk.start) anchorIdx else b.stmts.size
            for (k in 0 until limit) {
                when (val st = b.stmts[k]) {
                    is Stmt.Assign -> st.value.def?.let(::scanExpr)
                    is Stmt.Store -> { scanExpr(st.target); scanExpr(st.value) }
                    is Stmt.Branch -> scanExpr(st.cond)
                    is Stmt.Call -> {
                        val tn = st.site.target?.let(mapping::getMethodName).orEmpty()
                        if (!tn.startsWith("com.oracle.svm.")) return null
                        st.site.env.values.forEach(::scanExpr)
                    }
                    else -> Unit
                }
            }
        }
        val soleOff = observedOffsets.singleOrNull()?.takeIf { it >= 4L } ?: return null
        return soleOff to soleField
    }

    private fun proveForwardingRead(
            binary: BinaryFile,
            cls: String,
            m: PlatformBytecode.Method,
            addr: Long,
            pureSettersBySig: Map<Triple<String, String, String>, Pair<Long, Int>>,
            record: (Long, FieldLayout) -> Unit,
            ensureClass: (String) -> Unit = {}
        ): Pair<Long, PlatformBytecode.Member>? {
            if ((m.access and 0x0428) != 0 || m.hasExceptionHandlers) return null
            val allMethods = RuntimeDependencies.methods(binary, cls).orEmpty()
            val ins = expandGetters(cls, m.instructions, allMethods, binary)
            val thisGets = ins.withIndex().filter { (idx, i) -> i.opcode == 180 && itGetsThisField(ins, idx) }
            if (thisGets.size != 1) return null
            val (getIdx, getInsn) = thisGets.single()
            val fieldMem = getInsn.member ?: return null
            val w = storageWidth(fieldMem.descriptor) ?: return null
            val priorCall = ins.subList(0, getIdx).lastOrNull { it.opcode in setOf(182, 183, 184, 185) }?.member
            val nextCall = ins.subList(getIdx + 1, ins.size).firstOrNull { it.opcode in setOf(182, 183, 184, 185) }?.member
            val hasInstanceof = ins.subList(getIdx + 1, ins.size).any { it.opcode == 193 }
            if (nextCall == null && !hasInstanceof) return null
            val mapping = binary.svmMapping()
            val flow = NativeStaticInitialization.graph(binary, addr, true) ?: return null
            val ssa = try { SsaBuilder(flow, TargetAbi.of(binary)) { mapping.getMethodName(it) }.build() } catch (_: Throwable) { return null }
            val roots = ExpressionRoots()
            val entryBlock = ssa.effectiveEntryBlock() ?: return null
            val thisLoads = LinkedHashSet<Long>()

            fun isThisFieldLoad(st: Stmt.Assign): Pair<SsaValue, Long>? {
                val v = st.value.def ?: return null
                val load = peelLoad(v, w, roots) ?: return null
                val (base, off) = addConst(load.address, roots)
                if (roots.resolve(base) == Expr.Entry(TargetAbi.current().intArg(0), 8) && off >= 4) {
                    return st.value to off
                }
                return null
            }

            if (priorCall == null && hasInstanceof) {
                // e.g. `adaptDependencyComparator`: entry block reads `[entry(rdi) + off]` before first non-implicit call/alloc
                val firstCall = entryBlock.stmts.indexOfFirst {
                    it is Stmt.Call && !mapping.getMethodName(it.site.target ?: -1).orEmpty().contains("ImplicitExceptions")
                }
                for ((si, st) in entryBlock.stmts.withIndex()) {
                    if (firstCall in 0..si) break
                    if (st is Stmt.Assign) isThisFieldLoad(st)?.let { thisLoads.add(it.second) }
                }
                return thisLoads.singleOrNull()?.let { it to fieldMem }
            }

            if (nextCall != null) {
                // Case 1: non-inlined Stmt.Call in entry block
                if (priorCall != null) {
                    val calls = entryBlock.stmts.filterIsInstance<Stmt.Call>()
                    val pIdx = calls.indexOfFirst { mapping.getMethodName(it.site.target ?: -1)?.endsWith(".${priorCall.name}") == true }
                    val nIdx = calls.indexOfFirst { mapping.getMethodName(it.site.target ?: -1)?.endsWith(".${nextCall.name}") == true }
                    if (pIdx in 0 until nIdx) {
                        val rdiArg = calls[nIdx].site.env[TargetAbi.current().intArg(0)]
                        if (rdiArg != null) extractThisFieldLoad(rdiArg, w, roots)?.let(thisLoads::add)
                    }
                }
                // Case 2: pure setter `nextCall` was inlined as `store [((r14 + nextOff) + loadThis*8)] = ...`
                val nextBcField = findPureSetterFieldByHierarchy(binary, nextCall.owner, nextCall.name, nextCall.descriptor)
                if (nextBcField != null) ensureClass(nextCall.owner)
                val knownNext = findPureSetterByHierarchy(binary, nextCall.owner, nextCall.name, nextCall.descriptor, pureSettersBySig)
                if (nextBcField != null && w == 4) {
                    val nextW = storageWidth(nextBcField.descriptor)
                    if (nextW != null) {
                        val allThisFieldLoads = LinkedHashSet<Long>()
                        val matchedPairs = LinkedHashSet<Pair<Long, Long>>() // (thisOff, targetOff)
                        for (blk in ssa.blocks.values) {
                            for (st in blk.stmts) {
                                if (st is Stmt.Assign) isThisFieldLoad(st)?.let { allThisFieldLoads.add(it.second) }
                                if (st is Stmt.Store && st.width == nextW) {
                                    extractIndexedFieldStoreTarget(st.target, roots, TargetAbi.of(binary))?.let { (targetOff, thisOff) ->
                                        if ((knownNext == null || knownNext.first == targetOff) &&
                                            (isParam1Source(st.value, nextW, roots, TargetAbi.of(binary)))) {
                                            matchedPairs.add(thisOff to targetOff)
                                        }
                                    }
                                }
                            }
                        }
                        if (allThisFieldLoads.size == 1 && matchedPairs.size == 1) {
                            val (thisOff, targetOff) = matchedPairs.single()
                            if (thisOff == allThisFieldLoads.single()) {
                                record(targetOff, FieldLayout(nextBcField.owner, nextBcField.name, nextBcField.descriptor, nextW))
                                thisLoads.add(thisOff)
                            }
                        }
                    }
                }
                // Case 3: null-fallback getter (`T v = this.field; if (v != null) return v; return fallbackCall();`)
                val hasNoPutfields = ins.none { it.opcode == 181 }
                val fieldRetMatches = descriptorType(fieldMem.descriptor) == parseMethodDescriptor(m.descriptor)?.second
                if (priorCall == null && hasNoPutfields && fieldRetMatches && thisLoads.isEmpty()) {
                    val firstCall = entryBlock.stmts.indexOfFirst {
                        it is Stmt.Call && !mapping.getMethodName(it.site.target ?: -1).orEmpty().contains("ImplicitExceptions")
                    }
                    val entryThisLoads = LinkedHashSet<Long>()
                    for ((si, st) in entryBlock.stmts.withIndex()) {
                        if (firstCall in 0..si) break
                        if (st is Stmt.Assign) isThisFieldLoad(st)?.let { entryThisLoads.add(it.second) }
                    }
                    val allThisLoads = LinkedHashSet<Long>()
                    for (blk in ssa.blocks.values) {
                        for (st in blk.stmts) {
                            if (st is Stmt.Assign) isThisFieldLoad(st)?.let { allThisLoads.add(it.second) }
                        }
                    }
                    if (entryThisLoads.size == 1 && allThisLoads == entryThisLoads) {
                        thisLoads.add(entryThisLoads.single())
                    }
                }
            }
            return thisLoads.singleOrNull()?.let { it to fieldMem }
        }

        private fun isParam1Source(e: Expr, width: Int, roots: ExpressionRoots, abi: TargetAbi = TargetAbi.current()): Boolean =
            entryCompressedSource(e, width, roots) == abi.intArg(1)

        private fun findPureSetterFieldByHierarchy(
            binary: BinaryFile,
            owner: String,
            name: String,
            descriptor: String
        ): PlatformBytecode.Member? {
            val hubs = Hubs.of(binary)
            var cur: String? = owner
            var hops = 0
            while (cur != null && hops++ < 16) {
                for (pm in RuntimeDependencies.methods(binary, cur).orEmpty()) {
                    if (pm.name == name && pm.descriptor == descriptor) {
                        pureSetterMember(cur, pm)?.let { return it }
                        guardedSingleFieldSetterMember(pm)?.let { return it }
                    }
                }
                cur = hubs.hub(cur)?.superName
            }
            return null
        }

        /** Single-field setter with optional `Assert.notNull(param1, msg)` preamble before `aload_0; xload_1; putfield; return`. */
        private fun guardedSingleFieldSetterMember(m: PlatformBytecode.Method): PlatformBytecode.Member? {
            if ((m.access and 0x0428) != 0 || m.hasExceptionHandlers) return null
            val ins = m.instructions
            if (ins.size != 7) return null
            if (!isLoadLocal1(ins[0]) || ins[1].opcode !in setOf(18, 19)) return null
            val chk = ins[2].member ?: return null
            if (ins[2].opcode != 184 || chk.owner != "org.springframework.util.Assert" || chk.name != "notNull") return null
            if (ins[3].opcode != 42 || !isLoadLocal1(ins[4]) || ins[5].opcode != 181 || ins[6].opcode != 177) return null
            val mem = ins[5].member ?: return null
            return if ("(${mem.descriptor})V" == m.descriptor) mem else null
        }

        private fun extractIndexedFieldStoreTarget(target: Expr, roots: ExpressionRoots, abi: TargetAbi = TargetAbi.LINUX_AMD64): Pair<Long, Long>? {
            val (base, off) = addConst(target, roots)
            if (off < 4L || off > 65536L) return null
            val add = roots.resolve(base) as? Expr.Binary ?: return null
            if (add.op != BinOp.ADD || add.width != 8) return null
            val r14 = Expr.Entry(TargetAbi.current().heapBaseLoc, 8)
            val scaled = when {
                roots.resolve(add.a) == r14 -> roots.resolve(add.b)
                roots.resolve(add.b) == r14 -> roots.resolve(add.a)
                else -> return null
            } as? Expr.Binary ?: return null
            if (scaled.op != BinOp.MUL || roots.resolve(scaled.b) != Expr.Const(8, 8)) return null
            val thisOff = extractThisFieldLoad(scaled.a, 4, roots, abi) ?: return null
            return off to thisOff
        }

        private fun findPureSetterByHierarchy(
            binary: BinaryFile,
            owner: String,
            name: String,
            descriptor: String,
            pureSettersBySig: Map<Triple<String, String, String>, Pair<Long, Int>>
        ): Pair<Long, Int>? {
            val hubs = Hubs.of(binary)
            var cur: String? = owner
            var hops = 0
            while (cur != null && hops++ < 16) {
                pureSettersBySig[Triple(cur, name, descriptor)]?.let { return it }
                cur = hubs.hub(cur)?.superName
            }
            return null
        }

        private fun extractIndexedFieldLoadFromTarget(target: Expr, fieldOffset: Long, roots: ExpressionRoots, abi: TargetAbi = TargetAbi.LINUX_AMD64): Long? {
            val (base, off) = addConst(target, roots)
            if (off != fieldOffset) return null
            val add = roots.resolve(base) as? Expr.Binary ?: return null
            if (add.op != BinOp.ADD || add.width != 8) return null
            val r14 = Expr.Entry(TargetAbi.current().heapBaseLoc, 8)
            val scaled = when {
                roots.resolve(add.a) == r14 -> roots.resolve(add.b)
                roots.resolve(add.b) == r14 -> roots.resolve(add.a)
                else -> return null
            } as? Expr.Binary ?: return null
            if (scaled.op != BinOp.MUL || roots.resolve(scaled.b) != Expr.Const(8, 8)) return null
            return extractThisFieldLoad(scaled.a, 4, roots, abi)
        }

        private fun itGetsThisField(ins: List<PlatformBytecode.Instruction>, idx: Int): Boolean =
            idx > 0 && ins[idx - 1].opcode == 42

        /** Expand `aload_0; invokevirtual C.pureGetter()` into synthetic `getfield` entries on a local copy. */
        private fun expandGetters(
            owner: String,
            ins: List<PlatformBytecode.Instruction>,
            methods: List<PlatformBytecode.Method>,
            binary: BinaryFile? = null
        ): List<PlatformBytecode.Instruction> {
            val pureBySig = HashMap<Pair<String, String>, PlatformBytecode.Member>()
            for (m in methods) pureGetterMember(owner, m)?.let { pureBySig.putIfAbsent(m.name to m.descriptor, it) }
            if (binary != null) {
                val hubs = Hubs.of(binary)
                var cur = hubs.hub(owner)?.superName ?: RuntimeDependencies.superClass(binary, owner)
                var hops = 0
                while (cur != null && cur != "java.lang.Object" && hops++ < 16) {
                    for (m in RuntimeDependencies.methods(binary, cur).orEmpty()) {
                        pureGetterMember(cur, m)?.let { pureBySig.putIfAbsent(m.name to m.descriptor, it) }
                    }
                    cur = hubs.hub(cur)?.superName ?: RuntimeDependencies.superClass(binary, cur)
                }
            }
            return ins.map { i ->
                if (i.opcode == 182 && i.member != null) {
                    val target = pureBySig[i.member.name to i.member.descriptor]
                    if (target != null) PlatformBytecode.Instruction(i.offset, 180, target) else i
                } else i
            }
        }

        private fun collectCopyAccessors(
            binary: BinaryFile,
            cls: String
        ): Triple<Set<String>, Map<Pair<String, String>, PlatformBytecode.Member>, Map<Pair<String, String>, PlatformBytecode.Member>> {
            val hubs = Hubs.of(binary)
            val chain = LinkedHashSet<String>()
            val getters = HashMap<Pair<String, String>, PlatformBytecode.Member>()
            val setters = HashMap<Pair<String, String>, PlatformBytecode.Member>()
            var curCls: String? = cls
            var hops = 0
            while (curCls != null && hops++ < 16) {
                chain.add(curCls)
                for (pm in RuntimeDependencies.methods(binary, curCls).orEmpty()) {
                    pureGetterMember(curCls, pm)?.let { getters.putIfAbsent(pm.name to pm.descriptor, it) }
                    pureSetterMember(curCls, pm)?.let { setters.putIfAbsent(pm.name to pm.descriptor, it) }
                }
                curCls = hubs.hub(curCls)?.superName ?: RuntimeDependencies.superClass(binary, curCls)
            }
            return Triple(chain, getters, setters)
        }

        private fun matchCopyPair(
            ins: List<PlatformBytecode.Instruction>,
            idx: Int,
            getters: Map<Pair<String, String>, PlatformBytecode.Member>,
            setters: Map<Pair<String, String>, PlatformBytecode.Member>,
            expectedSrcSlot: Int? = null
        ): Pair<Int, PlatformBytecode.Member>? {
            if (idx < 0 || idx + 3 >= ins.size) return null
            if (ins[idx].opcode != 42) return null
            val srcSlot = when (ins[idx + 1].opcode) { 25 -> ins[idx + 1].local ?: -1; 43 -> 1; 44 -> 2; else -> -1 }
            if (srcSlot < 1 || (expectedSrcSlot != null && srcSlot != expectedSrcSlot)) return null
            val gInsn = ins[idx + 2]
            val sInsn = ins[idx + 3]
            val gf = when {
                gInsn.opcode == 180 -> gInsn.member
                gInsn.opcode in setOf(182, 185) && gInsn.member != null -> getters[gInsn.member.name to gInsn.member.descriptor]
                else -> null
            } ?: return null
            val sf = when {
                sInsn.opcode == 181 -> sInsn.member
                sInsn.opcode == 182 && sInsn.member != null -> setters[sInsn.member.name to sInsn.member.descriptor]
                else -> null
            } ?: return null
            if (gf.owner != sf.owner || gf.name != sf.name || gf.descriptor != sf.descriptor) return null
            return srcSlot to sf
        }

        private fun matchCopyStores(
            seq: List<PlatformBytecode.Member>,
            dstStores: List<Pair<Stmt.Store, Long>>,
            roots: ExpressionRoots
        ): List<Pair<Long, PlatformBytecode.Member>>? {
            val out = ArrayList<Pair<Long, PlatformBytecode.Member>>(seq.size)
            var srcBase: Expr? = null
            var ki = 0
            var si = 0
            while (ki < seq.size && si < dstStores.size) {
                val mem = seq[ki]
                val expectedWidth = storageWidth(mem.descriptor) ?: return null
                val (st, dstOff) = dstStores[si]
                if (st.width == expectedWidth) {
                    val load = peelLoad(st.value, expectedWidth, roots)
                    if (load != null) {
                        val (lb, loff) = addConst(load.address, roots)
                        if (loff != dstOff) return null
                        val rlb = roots.resolve(lb)
                        if (srcBase == null) srcBase = rlb else if (rlb != srcBase) return null
                    } else {
                        val cVal = (roots.resolve(st.value) as? Expr.Const)?.value
                        if (cVal != 0L || (mem.descriptor != "Z" && !mem.descriptor.startsWith("L") && !mem.descriptor.startsWith("["))) {
                            return null
                        }
                    }
                    out.add(dstOff to mem)
                    ki++
                    si++
                } else if (expectedWidth == 1 && st.width in setOf(2, 4) && ki + st.width <= seq.size &&
                    (0 until st.width).all { d -> storageWidth(seq[ki + d].descriptor) == 1 }
                ) {
                    // GraalVM coalesces consecutive 1-byte boolean copies into a single 2/4-byte copy.
                    // Verify matching load offset/base; do not guess individual byte ordering inside the coalesced run,
                    // just advance past the coalesced run so surrounding fields (like `dependsOn`) are still proved!
                    val load = peelLoad(st.value, st.width, roots)
                    if (load != null) {
                        val (lb, loff) = addConst(load.address, roots)
                        if (loff != dstOff) return null
                        val rlb = roots.resolve(lb)
                        if (srcBase == null) srcBase = rlb else if (rlb != srcBase) return null
                    } else {
                        val cVal = (roots.resolve(st.value) as? Expr.Const)?.value
                        if (cVal != 0L) return null
                    }
                    ki += st.width
                    si++
                } else {
                    return null
                }
            }
            if (ki != seq.size || si != dstStores.size) return null
            return out
        }

        private fun findAnchorCallSites(
            binary: BinaryFile,
            ssa: SsaFunction,
            flow: NativeValueFlow,
            cls: String,
            anchorMethod: PlatformBytecode.Member,
            expectedOwners: Set<String> = setOf(cls, anchorMethod.owner)
        ): List<Pair<Long, Stmt.Call>> {
            val mapping = binary.svmMapping()
            return ssa.blocks.values.flatMap { b -> b.stmts.filterIsInstance<Stmt.Call>().map { b.start to it } }
                .filter { (_, c) ->
                    val targetInfo = c.site.target?.let { mapping.getMethodInfo(it) }
                    val targetMatch = targetInfo != null && targetInfo.className in expectedOwners && targetInfo.methodName == anchorMethod.name
                    val retIp = c.address + (flow.instructions[c.address]?.size ?: 5)
                    val stack = mapping.getInlineStack(retIp).orEmpty()
                    targetMatch || stack.any { it.className in expectedOwners && it.methodName == anchorMethod.name }
                }
                .filter { (blkStart, _) -> ssa.blocks[blkStart]?.stmts?.lastOrNull() !is Stmt.Terminate }
        }

        /** Match linear copy tail after an anchor call (like `copyQualifiersFrom` -> `return` in `AbstractBeanDefinition.<init>(BeanDefinition)`). */
        private fun proveTailCopySequence(
            binary: BinaryFile,
            cls: String,
            m: PlatformBytecode.Method,
            addr: Long
        ): List<Pair<Long, PlatformBytecode.Member>>? {
            val ins = m.instructions
            val (chain, getters, setters) = collectCopyAccessors(binary, cls)
            // Search backwards for an anchor invoke followed by >= 2 getter->setter copy pairs ending in `goto`/`return`.
            var bestAnchor: PlatformBytecode.Member? = null
            var bestTail: List<PlatformBytecode.Member>? = null
            for (anchorIdx in ins.indices.reversed()) {
                val i = ins[anchorIdx]
                if (i.opcode !in setOf(182, 183, 184) || i.member == null) continue
                val key = i.member.name to i.member.descriptor
                if (key in getters || key in setters || i.member.owner != cls) continue
                val candidateTail = ArrayList<PlatformBytecode.Member>()
                var idx = anchorIdx + 1
                var valid = true
                while (idx < ins.size) {
                    val cur = ins[idx]
                    if (cur.opcode == 167 || cur.opcode == 177) break
                    val pair = matchCopyPair(ins, idx, getters, setters)
                    if (pair == null) { valid = false; break }
                    candidateTail.add(pair.second)
                    idx += 4
                }
                if (valid && idx < ins.size && (ins[idx].opcode == 167 || ins[idx].opcode == 177) && candidateTail.size >= 2) {
                    bestAnchor = i.member
                    bestTail = candidateTail
                    break
                }
            }
            val anchorMethod = bestAnchor ?: return null
            val tail = bestTail ?: return null
            val flow = NativeStaticInitialization.graph(binary, addr, true) ?: return null
            val mapping = binary.svmMapping()
            val ssa = try { SsaBuilder(flow, TargetAbi.of(binary)) { mapping.getMethodName(it) }.build() } catch (_: Throwable) { return null }
            val anchorCandidates = findAnchorCallSites(binary, ssa, flow, cls, anchorMethod, chain.toSet() + anchorMethod.owner).reversed()
            for (anchorCall in anchorCandidates) {
                // Walk linear path after anchorCall skipping GC write barrier diamond blocks, collecting dst stores up to return
                val dstStores = ArrayList<Pair<Stmt.Store, Long>>()
                val entryBlkId = anchorCall.first
                var blkId: Long? = entryBlkId
                var startIdx = ssa.blocks.getValue(entryBlkId).stmts.indexOf(anchorCall.second) + 1
                val visited = HashSet<Long>()
                val roots = ExpressionRoots()
                var dstBase: Expr? = null
                var ok = true
                while (blkId != null && visited.add(blkId)) {
                    val blk = ssa.blocks[blkId]
                    if (blk == null) { ok = false; break }
                    for (si in startIdx until blk.stmts.size) {
                        val st = blk.stmts[si]
                        when (st) {
                            is Stmt.Call -> if (!isBenignSvmRuntimeCall(binary, st)) { ok = false; break }
                            is Stmt.Store -> {
                                val (base, off) = addConst(st.target, roots)
                                val rBase = roots.resolve(base)
                                if (rBase == Expr.Entry(TargetAbi.current().threadLoc, 8)) continue // ignore safepoint poll store
                                if (st.width == 1 && (off == 0x30L || off == 0x38L ||
                                        InlinedDependencyOps.isCardTableBarrierStore(st, { (roots.resolve(it) as? Expr.Const)?.value }, roots::resolve))) continue
                                if (off < 4) { ok = false; break }
                                if (dstBase == null) dstBase = rBase else if (rBase != dstBase) { ok = false; break }
                                dstStores.add(st to off)
                            }
                            else -> {}
                        }
                    }
                    if (!ok) break
                    startIdx = 0
                    blkId = when (val last = blk.stmts.lastOrNull()) {
                        is Stmt.Return -> null
                        is Stmt.Branch -> if (tailReturnOf(binary, ssa, blk) != null) null
                            else skipBarrierMerge(binary, ssa, blk.start, last) ?: run { ok = false; null }
                        else -> blk.succ.singleOrNull() ?: run { ok = false; null }
                    }
                }
                if (!ok) continue
                matchCopyStores(tail, dstStores, roots)?.let { return it }
            }
            return null
        }

        /** Match linear getter->setter copy run immediately preceding an anchor call (e.g. `copyAttributesFrom`). */
        internal fun provePreAnchorCopySequence(
            binary: BinaryFile,
            cls: String,
            m: PlatformBytecode.Method,
            addr: Long
        ): List<Pair<Long, PlatformBytecode.Member>>? {
            val ins = m.instructions
            val (chain, getters, setters) = collectCopyAccessors(binary, cls)
            val candidates = ArrayList<Pair<PlatformBytecode.Member, List<PlatformBytecode.Member>>>()
            for (anchorIdx in ins.indices) {
                val i = ins[anchorIdx]
                if (i.opcode !in setOf(182, 183) || i.member == null) continue
                val key = i.member.name to i.member.descriptor
                if (key in getters || key in setters || i.member.owner !in chain) continue
                if (anchorIdx < 2 || ins[anchorIdx - 2].opcode != 42) continue
                val anchorSrcSlot = when (ins[anchorIdx - 1].opcode) { 25 -> ins[anchorIdx - 1].local ?: -1; 43 -> 1; 44 -> 2; else -> -1 }
                if (anchorSrcSlot < 1) continue
                val seq = ArrayList<PlatformBytecode.Member>()
                var idx = anchorIdx - 6
                while (idx >= 0) {
                    val pair = matchCopyPair(ins, idx, getters, setters, anchorSrcSlot) ?: break
                    seq.add(pair.second)
                    idx -= 4
                }
                if (seq.size >= 2) candidates.add(i.member to seq.reversed())
            }
            if (candidates.isEmpty()) return null
            val flow = NativeStaticInitialization.graph(binary, addr, true) ?: return null
            val mapping = binary.svmMapping()
            val ssa = try { SsaBuilder(flow, TargetAbi.of(binary)) { mapping.getMethodName(it) }.build() } catch (_: Throwable) { return null }
            val recovered = ArrayList<Pair<Long, PlatformBytecode.Member>>()
            val roots = ExpressionRoots()
            for ((anchorMethod, seq) in candidates) {
                for ((blkId, callStmt) in findAnchorCallSites(binary, ssa, flow, cls, anchorMethod, chain.toSet() + anchorMethod.owner)) {
                    val blk = ssa.blocks[blkId] ?: continue
                    val callIdx = blk.stmts.indexOf(callStmt)
                    if (callIdx < 0) continue
                    val expectedTotalBytes = seq.sumOf { storageWidth(it.descriptor) ?: 0 }
                    if (expectedTotalBytes <= 0) continue
                    val dstStores = ArrayList<Pair<Stmt.Store, Long>>()
                    var collectedBytes = 0
                    var dstBase: Expr? = null
                    var ok = true
                    var curBlkId: Long? = blkId
                    var curStartIdx = callIdx - 1
                    val visitedBack = HashSet<Long>()
                    while (curBlkId != null && collectedBytes < expectedTotalBytes && visitedBack.add(curBlkId)) {
                        val curBlk = ssa.blocks[curBlkId] ?: break
                        var hitCall = false
                        for (si in curStartIdx downTo 0) {
                            val st = curBlk.stmts[si]
                            if (st is Stmt.Call) {
                                if (isBenignSvmRuntimeCall(binary, st)) continue
                                hitCall = true; break
                            }
                            if (st !is Stmt.Store) continue
                            val (base, off) = addConst(st.target, roots)
                            val rBase = roots.resolve(base)
                            if (rBase == Expr.Entry(TargetAbi.current().threadLoc, 8)) continue
                            // Ignore GC card-table barrier stores (1-byte store to card table + 0x30 (G21) / + 0x38 (G25), or ARM64 indexed barrier)
                            if (st.width == 1 && (off == 0x30L || off == 0x38L ||
                                    InlinedDependencyOps.isCardTableBarrierStore(st, { (roots.resolve(it) as? Expr.Const)?.value }, roots::resolve))) continue
                            if (off < 4) { ok = false; break }
                            if (dstBase == null) dstBase = rBase else if (rBase != dstBase) { hitCall = true; break }
                            dstStores.add(st to off)
                            collectedBytes += st.width
                            if (collectedBytes >= expectedTotalBytes) break
                        }
                        if (!ok || hitCall || collectedBytes >= expectedTotalBytes) break
                        // Walk backwards across single-pred edges or GC write-barrier diamonds whose skipBarrierMerge lands on curBlkId.
                        val preds = curBlk.pred
                        curBlkId = when {
                            preds.size == 1 -> preds.single()
                            preds.size == 2 -> {
                                val dom = curBlk.idom
                                val domBlk = dom?.let { ssa.blocks[it] }
                                val domBr = domBlk?.stmts?.lastOrNull() as? Stmt.Branch
                                if (dom != null && domBr != null && skipBarrierMerge(binary, ssa, dom, domBr) == curBlkId) dom else null
                            }
                            else -> null
                        }
                        curStartIdx = (curBlkId?.let { ssa.blocks[it]?.stmts?.lastIndex } ?: -1)
                    }
                    if (!ok || collectedBytes != expectedTotalBytes) continue
                    matchCopyStores(seq, dstStores.reversed(), roots)?.let { recovered.addAll(it) }
                }
            }
            return recovered.takeIf { it.isNotEmpty() }
        }

        private fun skipBarrierMerge(binary: BinaryFile, ssa: SsaFunction, from: Long, br: Stmt.Branch): Long? {
            // Card table write barrier merges two edges at post-barrier join block; walk past 1- or 2-level barrier diamonds.
            val tBlk = ssa.blocks[br.taken]; val fBlk = ssa.blocks[br.fallthrough]
            if (tBlk == null || fBlk == null) return null
            fun isBarrierBlock(b: SsaBlock): Boolean =
                b.stmts.all {
                    it is Stmt.Assign || it is Stmt.Branch || it is Stmt.Store ||
                        (it is Stmt.Call && isBenignSvmRuntimeCall(binary, it))
                } && !b.stmts.any { it is Stmt.Return }
            fun barrierReach(start: Long): Set<Long> {
                val out = LinkedHashSet<Long>()
                val q = ArrayDeque<Long>().apply { add(start) }
                while (q.isNotEmpty() && out.size <= 6) {
                    val u = q.removeFirst()
                    if (!out.add(u)) continue
                    val b = ssa.blocks[u] ?: continue
                    if (isBarrierBlock(b)) {
                        for (nx in b.succ) if (nx !in out) q.add(nx)
                    }
                }
                return out
            }
            val fNext = fBlk.start
            if (tBlk.succ.contains(fNext)) return fNext
            if (fBlk.succ.contains(tBlk.start)) return tBlk.start
            if (isBarrierBlock(tBlk) && tBlk.succ.size == 1 && fBlk.succ.contains(tBlk.succ.single())) {
                return tBlk.succ.single()
            }
            val tReach = barrierReach(tBlk.start)
            val fReach = barrierReach(fBlk.start)
            return fReach.firstOrNull { it in tReach && it != from }
                ?: tReach.firstOrNull { it in fReach && it != from }
        }

        /** Match singleton field init in `<init>()` after an anchor call (e.g. `DefaultListableBeanFactory.<init>` -> `+216`). */
        private fun proveInitSingletonAfterAnchor(
            binary: BinaryFile,
            cls: String,
            m: PlatformBytecode.Method,
            addr: Long
        ): List<Pair<Long, PlatformBytecode.Member>>? {
            if (m.descriptor != "()V") return null
            val ins = m.instructions
            // Find `getstatic Anchor` / `invokestatic Anchor`, then `putfield cls.field` with `getstatic SingletonClass.INSTANCE`
            val putIndices = ins.indices.filter { idx ->
                idx >= 2 && ins[idx].opcode == 181 && ins[idx - 1].opcode == 178 && ins[idx - 2].opcode == 42
            }
            if (putIndices.isEmpty()) return null
            val flow = NativeStaticInitialization.graph(binary, addr, true) ?: return null
            val ssa = try { SsaBuilder(flow, TargetAbi.of(binary)) { binary.svmMapping().getMethodName(it) }.build() } catch (_: Throwable) { return null }
            val roots = ExpressionRoots()
            val hubs = Hubs.of(binary)
            val thisExpr = Expr.Entry(TargetAbi.current().intArg(0), 8)
            val heapStores = ArrayList<Pair<Long, Long>>() // (fieldOffset, heapObjOffset)
            for (b in ssa.blocks.values) {
                for (st in b.stmts) {
                    if (st is Stmt.Store && st.width == 4) {
                        val (base, off) = addConst(st.target, roots)
                        if (off >= 4 && sameEntryRdi(base, roots, TargetAbi.of(binary))) {
                            val c = (roots.resolve(st.value) as? Expr.Const)?.value
                            if (c != null && c > 0L) {
                                val obj = c shl 3
                                if (binary.heapObjectClassName(obj) != null) heapStores.add(off to obj)
                            }
                        }
                    }
                }
            }
            if (heapStores.isEmpty()) return null
            val matched = ArrayList<Pair<Long, PlatformBytecode.Member>>()
            for (pIdx in putIndices) {
                val putMem = ins[pIdx].member ?: continue
                val staticMem = ins[pIdx - 1].member ?: continue
                val fieldType = descriptorType(putMem.descriptor) ?: continue
                val staticType = descriptorType(staticMem.descriptor) ?: continue
                val candidates = heapStores.filter { (_, obj) ->
                    val actualCls = binary.heapObjectClassName(obj) ?: return@filter false
                    actualCls == staticType && isAssignableType(hubs, actualCls, fieldType)
                }
                if (candidates.size == 1) {
                    matched.add(candidates.single().first to putMem)
                }
            }
            return matched.takeIf { it.isNotEmpty() }
        }

        /** Extract contiguous primitive field checks immediately preceding `super.equals(obj)` in JVM bytecode. */
        internal fun equalsTailFields(
            cls: String,
            m: PlatformBytecode.Method,
            isAssignable: (String, String) -> Boolean
        ): Pair<PlatformBytecode.Member, List<PlatformBytecode.Member>>? {
            val ins = m.instructions
            val anchors = ins.indices.filter { idx ->
                val i = ins[idx]
                i.opcode == 183 && i.member != null &&
                    i.member.name == "equals" && i.member.descriptor == "(Ljava/lang/Object;)Z" &&
                    i.member.owner != cls && isAssignable(cls, i.member.owner) &&
                    idx >= 2 && ins[idx - 2].opcode == 42 && isLoadLocal1(ins[idx - 1]) &&
                    idx + 1 < ins.size && ins[idx + 1].opcode in setOf(153, 172)
            }
            val anchorIdx = anchors.singleOrNull() ?: return null
            val anchorCall = ins[anchorIdx].member!!
            var cursor = anchorIdx - 2
            var otherSlot: Int? = null
            var failTarget: Int? = if (ins[anchorIdx + 1].opcode == 153) ins[anchorIdx + 1].branchTarget else null
            val tail = ArrayList<PlatformBytecode.Member>()
            while (cursor >= 5) {
                val i0 = ins[cursor - 5]
                val i1 = ins[cursor - 4]
                val i2 = ins[cursor - 3]
                val i3 = ins[cursor - 2]
                val i4 = ins[cursor - 1]
                if (i0.opcode != 42 || i1.opcode != 180 || i3.opcode != 180 || i4.opcode != 160) break
                val isOtherLoad = (i2.opcode == 25 || i2.opcode in 42..45) && (i2.local ?: -1) >= 2
                if (!isOtherLoad) break
                val slot = i2.local!!
                if (otherSlot != null && otherSlot != slot) break
                val gf1 = i1.member ?: break
                val gf2 = i3.member ?: break
                if (gf1 != gf2 || gf1.descriptor !in setOf("Z", "B", "C", "S", "I")) break
                if (!isAssignable(cls, gf1.owner)) break
                val target = i4.branchTarget ?: break
                if (failTarget != null && failTarget != target) break
                otherSlot = slot
                failTarget = target
                tail.add(gf1)
                cursor -= 5
            }
            if (tail.size < 2) return null
            if (cursor > 0 && ins[cursor - 1].opcode in setOf(159, 160)) return null
            tail.reverse()
            return anchorCall to tail
        }

        /** Match contiguous scalar field equality comparisons immediately before `super.equals(obj)`. */
        internal fun proveEqualsTailSequence(
            binary: BinaryFile,
            cls: String,
            m: PlatformBytecode.Method,
            addr: Long
        ): List<Pair<Long, PlatformBytecode.Member>>? {
            val hubs = Hubs.of(binary)
            val (anchorCall, tail) = equalsTailFields(cls, m) { sub, sup -> isAssignableType(hubs, sub, sup) }
                ?: return null
            val flow = NativeStaticInitialization.graph(binary, addr, true) ?: return null
            val mapping = binary.svmMapping()
            val ssa = try { SsaBuilder(flow, TargetAbi.of(binary)) { mapping.getMethodName(it) }.build() } catch (_: Throwable) { return null }
            return matchEqualsTailInSsa(ssa, tail) { target ->
                val targetInfo = mapping.getMethodInfo(target) ?: return@matchEqualsTailInSsa false
                targetInfo.methodName == anchorCall.name && isAssignableType(hubs, anchorCall.owner, targetInfo.className)
            }
        }

        internal fun matchEqualsTailInSsa(
            ssa: SsaFunction,
            tail: List<PlatformBytecode.Member>,
            matchesSuperEquals: (Long) -> Boolean
        ): List<Pair<Long, PlatformBytecode.Member>>? {
            if (tail.size < 2) return null
            val superCalls = ssa.blocks.values.flatMap { blk ->
                blk.stmts.mapIndexedNotNull { idx, st ->
                    val target = (st as? Stmt.Call)?.site?.target ?: return@mapIndexedNotNull null
                    if (matchesSuperEquals(target)) Triple(blk, idx, st) else null
                }
            }
            val (callBlk, callIdx, _) = superCalls.singleOrNull() ?: return null
            if (callBlk.stmts.subList(0, callIdx).any { it is Stmt.Call || it is Stmt.Branch }) return null
            val roots = ExpressionRoots()

            fun unwrapLoad(expr: Expr, expectedWidth: Int): Expr.Load? {
                var cur = expr
                val seen = HashSet<SsaValue>()
                for (step in 0 until 16) {
                    cur = when (cur) {
                        is Expr.Use -> if (seen.add(cur.value)) cur.value.def ?: return null else return null
                        is Expr.Ext -> cur.a
                        is Expr.Trunc -> {
                            if (cur.width < expectedWidth) return null
                            cur.a
                        }
                        is Expr.Load -> return cur.takeIf { it.width == expectedWidth }
                        else -> return null
                    }
                }
                return null
            }

            fun extractComparison(blk: SsaBlock, nextStart: Long, expectedWidth: Int): Triple<Long, Set<Expr>, Long>? {
                if (blk.phis.isNotEmpty() || blk.stmts.any { it is Stmt.Call }) return null
                val br = blk.stmts.lastOrNull() as? Stmt.Branch ?: return null
                val expectedCc = when (nextStart) {
                    br.taken -> Cc.E
                    br.fallthrough -> Cc.NE
                    else -> return null
                }
                val failStart = if (nextStart == br.taken) br.fallthrough else br.taken
                val cond = roots.resolve(br.cond) as? Expr.Cond ?: return null
                if (cond.cc != expectedCc) return null
                val flags = roots.resolve(cond.flags) as? Expr.Flags ?: return null
                if (flags.kind != FlagKind.CMP || (flags.operandWidth != expectedWidth && !(expectedWidth < 4 && flags.operandWidth == 4))) return null
                val loadA = unwrapLoad(flags.a, expectedWidth) ?: return null
                val loadB = unwrapLoad(flags.b, expectedWidth) ?: return null
                val (baseA, offA) = addConst(loadA.address, roots)
                val (baseB, offB) = addConst(loadB.address, roots)
                if (offA != offB || offA < 4L || offA > 65536L) return null
                val rA = roots.resolve(baseA)
                val rB = roots.resolve(baseB)
                if (rA == rB) return null
                val failBlk = ssa.blocks[failStart] ?: return null
                if (failBlk.stmts.any { it is Stmt.Call }) return null
                return Triple(offA, setOf(rA, rB), failStart)
            }

            var curBlk = callBlk
            var receivers: Set<Expr>? = null
            val reversedOffsets = ArrayList<Long>(tail.size)
            for (mem in tail.asReversed()) {
                val expectedW = storageWidth(mem.descriptor) ?: return null
                val predStart = curBlk.pred.singleOrNull() ?: return null
                val prevBlk = ssa.blocks[predStart] ?: return null
                val (off, pair, _) = extractComparison(prevBlk, curBlk.start, expectedW) ?: return null
                if (receivers == null) receivers = pair else if (receivers != pair) return null
                reversedOffsets.add(off)
                curBlk = prevBlk
            }
            // Boundary check: the predecessor before the matched tail must not be another identical comparison block.
            curBlk.pred.singleOrNull()?.let { beforeStart ->
                val beforeBlk = ssa.blocks[beforeStart]
                if (beforeBlk != null && beforeBlk.stmts.none { it is Stmt.Call }) {
                    for (w in listOf(1, 2, 4)) {
                        val extra = extractComparison(beforeBlk, curBlk.start, w)
                        if (extra != null && extra.second == receivers) return null
                    }
                }
            }
            return reversedOffsets.asReversed().zip(tail)
        }

        private fun buildSpillMap(ssa: SsaFunction, roots: ExpressionRoots): Map<Long, Expr> {
            val writesByRspOff = HashMap<Long, MutableList<Expr>>()
            val rsp = Expr.Entry(TargetAbi.current().spLoc, 8)
            for (b in ssa.blocks.values) {
                for (st in b.stmts) {
                    if (st is Stmt.Store && st.width == 8) {
                        val (tb, to) = addConst(st.target, roots)
                        if (roots.resolve(tb) == rsp) {
                            writesByRspOff.getOrPut(to) { ArrayList() }.add(st.value)
                        }
                    }
                }
            }
            val single = HashMap<Long, Expr>()
            for ((off, vals) in writesByRspOff) {
                if (vals.size == 1) single[off] = vals.single()
            }
            return single
        }

        private fun resolveSpillBase(
            e: Expr,
            roots: ExpressionRoots,
            spills: Map<Long, Expr>,
            visited: MutableSet<SsaValue> = HashSet(),
            depth: Int = 0
        ): Expr {
            if (depth > 8) return roots.resolve(e)
            var cur = roots.resolve(e)
            for (step in 0 until 8) {
                when (cur) {
                    is Expr.Use -> {
                        val sv = cur.value
                        if (!visited.add(sv)) return cur
                        if (sv.isPhi) {
                            val ins = sv.phiInputs?.values?.map { resolveSpillBase(it, roots, spills, visited, depth + 1) }?.distinct()
                            return if (ins != null && ins.size == 1) ins.single() else cur
                        }
                        val d = sv.def ?: return cur
                        cur = roots.resolve(d)
                    }
                    is Expr.Load -> {
                        val (lb, loff) = addConst(cur.address, roots)
                        if (cur.width == 8 && roots.resolve(lb) == Expr.Entry(TargetAbi.current().spLoc, 8)) {
                            val spilled = spills[loff] ?: return cur
                            return resolveSpillBase(spilled, roots, spills, visited, depth + 1)
                        }
                        return cur
                    }
                    else -> return cur
                }
            }
            return cur
        }

        /** Match sequential null-check-and-return reference getters (e.g. `RootBeanDefinition.getResolvableType`). */
        internal fun proveChainedNullCheckGetters(
            binary: BinaryFile,
            m: PlatformBytecode.Method,
            addr: Long
        ): List<Pair<Long, PlatformBytecode.Member>>? {
            if ((m.access and 0x0008) != 0 || m.hasExceptionHandlers) return null
            val (_, ret) = parseMethodDescriptor(m.descriptor) ?: return null
            if (ret == "void" || isPrimitive(ret)) return null
            val ins = m.instructions
            val chainFields = ArrayList<PlatformBytecode.Member>()
            var idx = 0
            while (idx + 3 < ins.size) {
                if (ins[idx].opcode != 42 || ins[idx].local != 0 || ins[idx + 1].opcode != 180) break
                val mem = ins[idx + 1].member ?: break
                if (storageWidth(mem.descriptor) != 4) break
                var cur = idx + 2
                var storedLocal: Int? = null
                if (cur + 1 < ins.size && ins[cur].opcode in setOf(58, 75, 76, 77, 78)) {
                    val slot = when (ins[cur].opcode) { 75 -> 0; 76 -> 1; 77 -> 2; 78 -> 3; else -> ins[cur].local ?: -1 }
                    if (slot < 0) break
                    val nextLoad = ins[cur + 1]
                    val loadSlot = when (nextLoad.opcode) { 42 -> 0; 43 -> 1; 44 -> 2; 45 -> 3; 25 -> nextLoad.local ?: -1; else -> -1 }
                    if (loadSlot != slot) break
                    storedLocal = slot
                    cur += 2
                }
                if (cur >= ins.size || ins[cur].opcode != 198) break // ifnull
                cur++
                if (storedLocal != null && cur < ins.size) {
                    val loadSlot = when (ins[cur].opcode) { 42 -> 0; 43 -> 1; 44 -> 2; 45 -> 3; 25 -> ins[cur].local ?: -1; else -> -1 }
                    if (loadSlot != storedLocal) break
                    cur++
                }
                if (cur >= ins.size || ins[cur].opcode != 176) break // areturn
                chainFields.add(mem)
                idx = cur + 1
            }
            if (chainFields.size < 2 || chainFields.distinct().size != chainFields.size) return null

            val flow = NativeStaticInitialization.graph(binary, addr, true) ?: return null
            val ssa = try { SsaBuilder(flow, TargetAbi.of(binary)) { binary.svmMapping().getMethodName(it) }.build() } catch (_: Throwable) { return null }
            val roots = ExpressionRoots()
            val rdi = Expr.Entry(TargetAbi.current().intArg(0), 8)
            val r14 = Expr.Entry(TargetAbi.current().heapBaseLoc, 8)

            fun decompressedLoadedVal(e: Expr, targetLoad: Expr.Load): Boolean {
                var cur = roots.resolve(e)
                for (step in 0 until 8) {
                    cur = when (cur) {
                        is Expr.Use -> if (cur.value.isPhi) return false else cur.value.def?.let(roots::resolve) ?: return false
                        is Expr.Binary -> {
                            if (cur.op == BinOp.ADD && cur.width == 8) {
                                val (ha, hb) = roots.resolve(cur.a) to roots.resolve(cur.b)
                                val sc = when { ha == r14 -> hb; hb == r14 -> ha; else -> return false } as? Expr.Binary ?: return false
                                if (sc.op != BinOp.MUL || (roots.resolve(sc.b) as? Expr.Const)?.value != 8L) return false
                                var x = roots.resolve(sc.a)
                                for (s in 0 until 12) {
                                    x = when (val cx = x) {
                                        is Expr.Ext -> roots.resolve(cx.a)
                                        is Expr.Trunc -> roots.resolve(cx.a)
                                        is Expr.Use -> if (!cx.value.isPhi && cx.value.def != null) roots.resolve(cx.value.def!!) else break
                                        else -> break
                                    }
                                }
                                return x == targetLoad
                            }
                            return false
                        }
                        else -> return false
                    }
                }
                return false
            }

            fun extractNullCheckLoad(blk: SsaBlock): Triple<Long, SsaBlock, SsaBlock>? {
                if (blk.stmts.any { it is Stmt.Call && !isBenignSvmRuntimeCall(binary, it) }) return null
                val br = blk.stmts.lastOrNull() as? Stmt.Branch ?: return null
                val cond = roots.resolve(br.cond) as? Expr.Cond ?: return null
                if (cond.cc != Cc.E && cond.cc != Cc.NE) return null
                val flags = roots.resolve(cond.flags) as? Expr.Flags ?: return null
                var loadExpr: Expr.Load? = null
                fun peelTestVal(expr: Expr): Expr {
                    var cur = roots.resolve(expr)
                    for (step in 0 until 8) {
                        val c = cur
                        cur = when {
                            c is Expr.Trunc && c.width >= 4 -> roots.resolve(c.a)
                            c is Expr.Ext && !c.signed -> roots.resolve(c.a)
                            c is Expr.Use && !c.value.isPhi && c.value.def != null -> roots.resolve(c.value.def!!)
                            else -> break
                        }
                    }
                    return cur
                }
                when (flags.kind) {
                    FlagKind.TEST -> if (flags.operandWidth == 4) {
                        val a = peelTestVal(flags.a)
                        val b = peelTestVal(flags.b)
                        if (a == b && a is Expr.Load && a.width == 4) loadExpr = a
                    }
                    FlagKind.CMP -> if (flags.operandWidth == 4 && (roots.resolve(flags.b) as? Expr.Const)?.value == 0L) {
                        val a = peelTestVal(flags.a)
                        if (a is Expr.Load && a.width == 4) loadExpr = a
                    }
                    else -> Unit
                }
                val ld = loadExpr ?: return null
                val (lb, loff) = addConst(ld.address, roots)
                if (roots.resolve(lb) != rdi || loff < 4L || loff > 65536L) return null
                val nullBlkStart = if (cond.cc == Cc.E) br.taken else br.fallthrough
                val nonNullBlkStart = if (cond.cc == Cc.E) br.fallthrough else br.taken
                val nonNullBlk = ssa.blocks[nonNullBlkStart] ?: return null
                val nullBlk = ssa.blocks[nullBlkStart] ?: return null
                if (nonNullBlk.stmts.any { it is Stmt.Call && !isBenignSvmRuntimeCall(binary, it) }) return null
                val retStmt = tailReturnOf(binary, ssa, nonNullBlk) ?: return null
                val rax = retStmt.env[TargetAbi.current().intRetLoc] ?: return null
                if (!decompressedLoadedVal(rax, ld)) return null
                return Triple(loff, nonNullBlk, nullBlk)
            }

            var curBlk = ssa.effectiveEntryBlock() ?: return null
            val out = ArrayList<Pair<Long, PlatformBytecode.Member>>(chainFields.size)
            for (mem in chainFields) {
                val matched = extractNullCheckLoad(curBlk)
                if (matched == null) {
                    if (out.size == 1 && chainFields.size >= 2) {
                        // Closed-world constant-folding: when GraalVM proves `chainFields[1..]` are
                        // never written and folds them to null, verify from bytecode + image memberNames
                        // that `chainFields[0]` has a reachable non-copy-ctor writer while `chainFields[1..]` do not.
                        val ownerCls = m.instructions[1].member?.owner ?: return null
                        val memberNames = binary.svmMapping().getFields()?.memberNames?.toSet() ?: return null
                        val clsMethods = RuntimeDependencies.methods(binary, ownerCls).orEmpty()
                        fun hasReachableWriter(target: PlatformBytecode.Member): Boolean =
                            clsMethods.any { cm ->
                                cm.name != "<init>" && cm.name in memberNames &&
                                    cm.instructions.any { ins0 ->
                                        ins0.opcode == 181 && ins0.member == target
                                    }
                            }
                        if (hasReachableWriter(chainFields[0]) && chainFields.drop(1).none(::hasReachableWriter)) {
                            return out
                        }
                        // When GraalVM inlines a trivial setter completely (no frame-info entry in memberNames),
                        // verify from bytecode that `chainFields[0]` has a declared non-copy writer on `ownerCls`
                        // while `chainFields[1..]` have neither a declared writer on `ownerCls` nor any compiled
                        // non-copy writer in the same package.
                        val copyCtorDesc = "(L${ownerCls.replace('.', '/')};)V"
                        fun hasDeclaredWriter(target: PlatformBytecode.Member): Boolean =
                            clsMethods.any { cm ->
                                !(cm.name == "<init>" && cm.descriptor == copyCtorDesc) &&
                                    cm.instructions.any { ins0 -> ins0.opcode == 181 && ins0.member == target }
                            }
                        fun hasCompiledPackageWriter(target: PlatformBytecode.Member): Boolean {
                            val pkg = target.owner.substringBeforeLast('.', "")
                            val mapping = binary.svmMapping()
                            for (c in RuntimeDependencies.classesInPackage(binary, pkg)) {
                                val compiledNames = mapping.methodsOfClass(c).mapTo(HashSet()) { it.methodName }
                                if (compiledNames.isEmpty()) continue
                                for (cm in RuntimeDependencies.methods(binary, c).orEmpty()) {
                                    if (cm.name !in compiledNames) continue
                                    val puts = cm.instructions.filter { it.opcode == 181 && it.member == target }
                                    if (puts.isEmpty()) continue
                                    // Pure copy methods only read `target` from another instance and write it back.
                                    val readsSame = cm.instructions.any { it.opcode == 180 && it.member == target }
                                    if (!readsSame) return true
                                }
                            }
                            return false
                        }
                        if (hasDeclaredWriter(chainFields[0]) &&
                            chainFields.drop(1).none { hasDeclaredWriter(it) || hasCompiledPackageWriter(it) }
                        ) {
                            return out
                        }
                    }
                    return null
                }
                out.add(matched.first to mem)
                curBlk = matched.third
            }
            return out
        }

        /** Match a method comparing ONE single field on both `this` (`rdi`) and param 1 (`rsi`) before any calls. */
        internal fun provePeerFieldReads(
            binary: BinaryFile,
            cls: String,
            m: PlatformBytecode.Method,
            addr: Long,
            hubs: Hubs
        ): Pair<Long, PlatformBytecode.Member>? {
            if ((m.access and 0x0008) != 0 || m.hasExceptionHandlers) return null
            val (params, _) = parseMethodDescriptor(m.descriptor) ?: return null
            if (params.size != 1 || isPrimitive(params[0])) return null
            val chain = hubs.superChain(cls).toSet()

            val allGetFields = LinkedHashSet<PlatformBytecode.Member>()
            val visitedMethods = HashSet<String>()
            fun collectGets(curCls: String, method: PlatformBytecode.Method, depth: Int) {
                if (depth > 2 || !visitedMethods.add("$curCls.${method.name}${method.descriptor}")) return
                for (i in method.instructions) {
                    if (i.opcode == 180 && i.member != null && i.member.owner in chain) {
                        allGetFields.add(i.member)
                    } else if (depth < 2 && i.opcode in setOf(182, 183) && i.member != null && i.member.owner in chain) {
                        val subM = RuntimeDependencies.methods(binary, i.member.owner).orEmpty()
                            .firstOrNull { it.name == i.member.name && it.descriptor == i.member.descriptor }
                        if (subM != null) collectGets(i.member.owner, subM, depth + 1)
                    }
                }
            }
            collectGets(cls, m, 0)
            val mem = allGetFields.singleOrNull() ?: run {
                // Or before the first invoke, bytecode has `aload_0; getfield f; aload_1; getfield f` on one field `f`.
                val ins = m.instructions
                val firstCallIdx = ins.indexOfFirst { it.opcode in setOf(182, 183, 184, 185) }.let { if (it < 0) ins.size else it }
                val preGets = ins.subList(0, firstCallIdx).filter { it.opcode == 180 }.mapNotNull { it.member }
                    .filter { it.owner in chain }
                if (preGets.size == 2 && preGets.distinct().size == 1) preGets.first() else null
            } ?: return null
            val w = storageWidth(mem.descriptor) ?: return null

            val flow = NativeStaticInitialization.graph(binary, addr, true) ?: return null
            val mapping = binary.svmMapping()
            val ssa = try { SsaBuilder(flow, TargetAbi.of(binary)) { mapping.getMethodName(it) }.build() } catch (_: Throwable) { return null }
            val roots = ExpressionRoots()
            val entry = ssa.effectiveEntryBlock() ?: return null
            val rdi = Expr.Entry(TargetAbi.current().intArg(0), 8)
            val rsi = Expr.Entry(TargetAbi.current().intArg(1), 8)
            val rdiOffs = LinkedHashSet<Long>()
            val rsiOffs = LinkedHashSet<Long>()
            fun scanLoads(e: Expr, d: Int = 0) {
                if (d > 16) return
                when (val node = roots.resolve(e)) {
                    is Expr.Load -> {
                        if (node.width == w) {
                            val (b, o) = addConst(node.address, roots)
                            val rb = roots.resolve(b)
                            if (o in 4L..65536L) {
                                if (rb == rdi) rdiOffs.add(o)
                                else if (rb == rsi) rsiOffs.add(o)
                            }
                        }
                        scanLoads(node.address, d + 1)
                    }
                    is Expr.Use -> if (!node.value.isPhi) node.value.def?.let { scanLoads(it, d + 1) }
                    is Expr.Ext -> scanLoads(node.a, d + 1)
                    is Expr.Trunc -> scanLoads(node.a, d + 1)
                    is Expr.Binary -> { scanLoads(node.a, d + 1); scanLoads(node.b, d + 1) }
                    is Expr.Select -> { scanLoads(node.cond, d + 1); scanLoads(node.yes, d + 1); scanLoads(node.no, d + 1) }
                    is Expr.Cond -> scanLoads(node.flags, d + 1)
                    is Expr.Flags -> { scanLoads(node.a, d + 1); scanLoads(node.b, d + 1) }
                    else -> Unit
                }
            }
            val queue = ArrayDeque<SsaBlock>()
            val visited = HashSet<Long>()
            queue.add(entry)
            visited.add(entry.start)
            while (queue.isNotEmpty() && visited.size <= 16) {
                val curBlk = queue.removeFirst()
                var hitCall = false
                for (st in curBlk.stmts) {
                    if (st is Stmt.Call && !mapping.getMethodName(st.site.target ?: -1).orEmpty().contains("ImplicitExceptions")) {
                        hitCall = true
                        break
                    }
                    when (st) {
                        is Stmt.Assign -> st.value.def?.let { scanLoads(it) }
                        is Stmt.Branch -> scanLoads(st.cond)
                        is Stmt.Return -> st.env.values.forEach { scanLoads(it) }
                        is Stmt.Store -> { scanLoads(st.target); scanLoads(st.value) }
                        else -> Unit
                    }
                }
                if (!hitCall) {
                    for (nx in curBlk.succ) {
                        if (visited.add(nx)) ssa.blocks[nx]?.let(queue::add)
                    }
                }
            }
            val offR = rdiOffs.singleOrNull() ?: return null
            val offS = rsiOffs.singleOrNull() ?: return null
            if (offR != offS) return null
            return offR to mem
        }

        /** Match `aload_0; getfield F; aload_k; getfield F; invokestatic Arrays.equals:([Ljava/lang/Object;[Ljava/lang/Object;)Z` in `equals(Object)`. */
        internal fun proveEqualsArraysEqualsFields(
            binary: BinaryFile,
            cls: String,
            m: PlatformBytecode.Method,
            addr: Long,
            hubs: Hubs
        ): List<Pair<Long, PlatformBytecode.Member>>? {
            if (m.name != "equals" || m.descriptor != "(Ljava/lang/Object;)Z" || m.hasExceptionHandlers) return null
            val chain = hubs.superChain(cls).toSet()
            val ins = m.instructions
            val castStoreIdx = ins.indices.firstOrNull { idx ->
                idx >= 1 && ins[idx - 1].opcode == 192 && ins[idx].opcode in setOf(58, 75, 76, 77, 78)
            } ?: return null
            val otherSlot = when (ins[castStoreIdx].opcode) {
                75 -> 0; 76 -> 1; 77 -> 2; 78 -> 3
                else -> ins[castStoreIdx].local ?: return null
            }
            fun localOf(i: PlatformBytecode.Instruction): Int? = when (i.opcode) {
                42 -> 0; 43 -> 1; 44 -> 2; 45 -> 3
                25 -> i.local
                else -> null
            }
            val bcFields = ArrayList<PlatformBytecode.Member>()
            for (i in castStoreIdx + 1..ins.size - 5) {
                if (localOf(ins[i]) == 0 && ins[i + 1].opcode == 180 &&
                    localOf(ins[i + 2]) == otherSlot && ins[i + 3].opcode == 180 &&
                    ins[i + 4].opcode == 184 && ins[i + 4].member?.let {
                        it.owner == "java.util.Arrays" && it.name == "equals" && it.descriptor == "([Ljava/lang/Object;[Ljava/lang/Object;)Z"
                    } == true
                ) {
                    val m1 = ins[i + 1].member
                    val m2 = ins[i + 3].member
                    if (m1 != null && m1 == m2 && m1.owner in chain && m1.descriptor.startsWith("[L")) {
                        bcFields.add(m1)
                    }
                }
            }
            if (bcFields.isEmpty()) return null
            val flow = NativeStaticInitialization.graph(binary, addr, true) ?: return null
            val mapping = binary.svmMapping()
            val ssa = try { SsaBuilder(flow, TargetAbi.of(binary)) { mapping.getMethodName(it) }.build() } catch (_: Throwable) { return null }
            val roots = ExpressionRoots()
            val rdi = Expr.Entry(TargetAbi.current().intArg(0), 8)
            val rsi = Expr.Entry(TargetAbi.current().intArg(1), 8)
            val r14 = Expr.Entry(TargetAbi.current().heapBaseLoc, 8)
            fun fieldLoadOff(e: Expr, expectedBase: Expr): Long? {
                val r = roots.resolve(e)
                // Decompressed reference: `r14 + zext(load4[base + off]) * 8` or `r14 + (load4[base + off] << 3)`
                if (r is Expr.Binary && r.op == BinOp.ADD) {
                    val other = when {
                        roots.resolve(r.a) == r14 -> roots.resolve(r.b)
                        roots.resolve(r.b) == r14 -> roots.resolve(r.a)
                        else -> null
                    }
                    if (other is Expr.Binary && ((other.op == BinOp.MUL && (roots.resolve(other.b) as? Expr.Const)?.value == 8L) ||
                        (other.op == BinOp.SHL && (roots.resolve(other.b) as? Expr.Const)?.value == 3L))
                    ) {
                        val ld = peelLoad(other.a, 4, roots) ?: return null
                        val (b, off) = addConst(ld.address, roots)
                        if (off >= 4L && roots.resolve(b) == expectedBase) return off
                    }
                }
                return null
            }
            val natOffs = ArrayList<Pair<Long, Long>>() // callAddr to fieldOff
            for (b in ssa.blocks.values) {
                for (st in b.stmts) {
                    if (st !is Stmt.Call) continue
                    val tn = st.site.target?.let(mapping::getMethodName) ?: continue
                    if (tn != "java.util.Arrays.equals") continue
                    val a0 = st.site.env[TargetAbi.current().intArg(0)] ?: continue
                    val a1 = st.site.env[TargetAbi.current().intArg(1)] ?: continue
                    val o0 = fieldLoadOff(a0, rdi) ?: fieldLoadOff(a0, rsi) ?: continue
                    val o1 = fieldLoadOff(a1, rsi) ?: fieldLoadOff(a1, rdi) ?: continue
                    if (o0 == o1) natOffs.add(st.address to o0)
                }
            }
            val orderedNat = natOffs.sortedBy { it.first }.map { it.second }
            if (orderedNat.size != bcFields.size) return null
            return orderedNat.zip(bcFields)
        }

        /**
         * Match ordered `ObjectUtils.nullSafeEquals(this.F, other.F)` calls in `equals(Object)`.
         * Requires exact 1-to-1 count alignment between bytecode and native `nullSafeEquals` calls;
         * folded `(null, null)` pairs keep slot alignment without binding a field.
         */
        internal fun proveEqualsNullSafeEqualsFields(
            binary: BinaryFile,
            cls: String,
            m: PlatformBytecode.Method,
            addr: Long,
            hubs: Hubs
        ): List<Pair<Long, PlatformBytecode.Member>>? {
            if (m.name != "equals" || m.descriptor != "(Ljava/lang/Object;)Z" || m.hasExceptionHandlers) return null
            val chain = hubs.superChain(cls).toSet()
            val ins = m.instructions
            val castStoreIdx = ins.indices.firstOrNull { idx ->
                idx >= 1 && ins[idx - 1].opcode == 192 && ins[idx].opcode in setOf(58, 75, 76, 77, 78)
            } ?: return null
            val otherSlot = when (ins[castStoreIdx].opcode) {
                75 -> 0; 76 -> 1; 77 -> 2; 78 -> 3
                else -> ins[castStoreIdx].local ?: return null
            }
            fun localOf(i: PlatformBytecode.Instruction): Int? = when (i.opcode) {
                42 -> 0; 43 -> 1; 44 -> 2; 45 -> 3
                25 -> i.local
                else -> null
            }
            val bcSlots = ArrayList<PlatformBytecode.Member?>()
            for (i in castStoreIdx + 1 until ins.size) {
                val cur = ins[i]
                if (cur.opcode == 184 && cur.member?.let {
                    it.owner == "org.springframework.util.ObjectUtils" && it.name == "nullSafeEquals" &&
                        it.descriptor == "(Ljava/lang/Object;Ljava/lang/Object;)Z"
                } == true) {
                    val directField = if (i >= 4 &&
                        localOf(ins[i - 4]) == 0 && ins[i - 3].opcode == 180 &&
                        localOf(ins[i - 2]) == otherSlot && ins[i - 1].opcode == 180
                    ) {
                        val m1 = ins[i - 3].member
                        val m2 = ins[i - 1].member
                        if (m1 != null && m1 == m2 && m1.owner in chain && storageWidth(m1.descriptor) == 4) m1 else null
                    } else null
                    bcSlots.add(directField)
                }
            }
            if (bcSlots.none { it != null }) return null
            val flow = NativeStaticInitialization.graph(binary, addr, true) ?: return null
            val mapping = binary.svmMapping()
            val ssa = try { SsaBuilder(flow, TargetAbi.of(binary)) { mapping.getMethodName(it) }.build() } catch (_: Throwable) { return null }
            val roots = ExpressionRoots()
            val spills = buildSpillMap(ssa, roots)
            val rdi = Expr.Entry(TargetAbi.current().intArg(0), 8)
            val rsi = Expr.Entry(TargetAbi.current().intArg(1), 8)
            val r14 = Expr.Entry(TargetAbi.current().heapBaseLoc, 8)
            fun fieldLoadOff(e: Expr, expectedBase: Expr): Long? {
                val r = roots.resolve(e)
                if (r is Expr.Binary && r.op == BinOp.ADD) {
                    val other = when {
                        roots.resolve(r.a) == r14 -> roots.resolve(r.b)
                        roots.resolve(r.b) == r14 -> roots.resolve(r.a)
                        else -> null
                    }
                    if (other is Expr.Binary && ((other.op == BinOp.MUL && (roots.resolve(other.b) as? Expr.Const)?.value == 8L) ||
                        (other.op == BinOp.SHL && (roots.resolve(other.b) as? Expr.Const)?.value == 3L))
                    ) {
                        val ld = peelLoad(other.a, 4, roots) ?: return null
                        val (b, off) = addConst(ld.address, roots)
                        if (off >= 4L && resolveSpillBase(b, roots, spills) == expectedBase) return off
                    }
                }
                return null
            }
            val natCalls = ssa.blocks.values.flatMap { it.stmts }.filterIsInstance<Stmt.Call>()
                .filter { it.site.target?.let(mapping::getMethodName) == "org.springframework.util.ObjectUtils.nullSafeEquals" }
                .sortedBy { it.address }
            if (natCalls.size != bcSlots.size) return null
            val out = ArrayList<Pair<Long, PlatformBytecode.Member>>()
            for (i in bcSlots.indices) {
                val mem = bcSlots[i] ?: continue
                val site = natCalls[i].site
                val a0 = site.env[TargetAbi.current().intArg(0)] ?: continue
                val a1 = site.env[TargetAbi.current().intArg(1)] ?: continue
                val o0 = fieldLoadOff(a0, rdi) ?: fieldLoadOff(a0, rsi) ?: continue
                val o1 = fieldLoadOff(a1, rsi) ?: fieldLoadOff(a1, rdi) ?: continue
                if (o0 == o1) out.add(o0 to mem)
            }
            return out.takeIf { it.isNotEmpty() }
        }

        /**
         * Match unique `sb.append("<label>"); sb.append(this.F)` sequences in `toString()` methods.
         * Each `<label>` must occur uniquely in the bytecode and uniquely in native `append(String)` calls.
         */
        internal fun proveStringBuilderToStringFields(
            binary: BinaryFile,
            cls: String,
            m: PlatformBytecode.Method,
            addr: Long,
            hubs: Hubs
        ): List<Pair<Long, PlatformBytecode.Member>>? {
            if (m.name != "toString" || m.descriptor != "()Ljava/lang/String;" || m.hasExceptionHandlers) return null
            val chain = hubs.superChain(cls).toSet()
            val ins = m.instructions
            fun isSbAppend(mem: PlatformBytecode.Member?): Boolean =
                mem != null && mem.name == "append" &&
                    mem.owner in setOf("java.lang.StringBuilder", "java.lang.AbstractStringBuilder", "java.lang.StringBuffer")
            val literalCounts = HashMap<String, Int>()
            for (inst in ins) inst.literal?.let { literalCounts[it] = (literalCounts[it] ?: 0) + 1 }
            val pairs = ArrayList<Pair<String, PlatformBytecode.Member>>()
            for (i in 0..ins.size - 5) {
                val lit = ins[i].literal ?: continue
                if (literalCounts[lit] != 1) continue
                if (ins[i + 1].opcode != 182 || !isSbAppend(ins[i + 1].member)) continue
                if ((ins[i + 2].opcode == 42 || (ins[i + 2].opcode == 25 && ins[i + 2].local == 0)) &&
                    ins[i + 3].opcode == 180 && ins[i + 4].opcode == 182 && isSbAppend(ins[i + 4].member)
                ) {
                    val fm = ins[i + 3].member ?: continue
                    if (fm.owner in chain && storageWidth(fm.descriptor) != null) {
                        pairs.add(lit to fm)
                    }
                }
            }
            if (pairs.isEmpty()) return null
            val flow = NativeStaticInitialization.graph(binary, addr, true) ?: return null
            val mapping = binary.svmMapping()
            val ssa = try { SsaBuilder(flow, TargetAbi.of(binary)) { mapping.getMethodName(it) }.build() } catch (_: Throwable) { return null }
            val roots = ExpressionRoots()
            val spills = buildSpillMap(ssa, roots)
            val rdi = Expr.Entry(TargetAbi.current().intArg(0), 8)
            val r14 = Expr.Entry(TargetAbi.current().heapBaseLoc, 8)
            fun isNativeAppend(st: Stmt.Call): Boolean {
                val nm = st.site.target?.let(mapping::getMethodName) ?: return false
                return nm.endsWith(".append") &&
                    (nm.startsWith("java.lang.StringBuilder.") || nm.startsWith("java.lang.AbstractStringBuilder.") || nm.startsWith("java.lang.StringBuffer."))
            }
            fun heapStringLiteral(e: Expr?): String? {
                if (e == null) return null
                val (b, off) = addConst(e, roots)
                if (roots.resolve(b) != r14 || off <= 0L) return null
                return try {
                    if (binary.heapObjectClassName(off) != "java.lang.String") null
                    else (binary.getInstanceFromHeap(off)?.value as? io.vlinx.image.analyzer.ir0.analysis.data.instance.StringInstanceInfo)?.value
                } catch (_: Throwable) { null }
            }
            fun extractThisFieldOff(e: Expr, w: Int, isRef: Boolean): Long? {
                val r = roots.resolve(e)
                if (isRef) {
                    if (r is Expr.Binary && r.op == BinOp.ADD) {
                        val other = when {
                            roots.resolve(r.a) == r14 -> roots.resolve(r.b)
                            roots.resolve(r.b) == r14 -> roots.resolve(r.a)
                            else -> null
                        }
                        if (other is Expr.Binary && ((other.op == BinOp.MUL && (roots.resolve(other.b) as? Expr.Const)?.value == 8L) ||
                            (other.op == BinOp.SHL && (roots.resolve(other.b) as? Expr.Const)?.value == 3L))
                        ) {
                            val ld = peelLoad(other.a, 4, roots) ?: return null
                            val (b, off) = addConst(ld.address, roots)
                            if (off >= 4L && resolveSpillBase(b, roots, spills) == rdi) return off
                        }
                    }
                    return null
                }
                val ld = peelLoad(r, w, roots) ?: return null
                val (b, off) = addConst(ld.address, roots)
                return if (off >= 4L && resolveSpillBase(b, roots, spills) == rdi) off else null
            }
            val appendCallsByBlock = ssa.blocks.values.associate { b ->
                b.start to b.stmts.filterIsInstance<Stmt.Call>().filter(::isNativeAppend)
            }
            val allAppends = ssa.blocks.values.flatMap { b ->
                appendCallsByBlock[b.start].orEmpty().mapIndexed { idx, st -> Triple(b, idx, st) }
            }
            val out = ArrayList<Pair<Long, PlatformBytecode.Member>>()
            for ((lit, fm) in pairs) {
                val matches = allAppends.filter { (_, _, st) -> heapStringLiteral(st.site.env[TargetAbi.current().intArg(1)]) == lit }
                val (blk, idx, _) = matches.singleOrNull() ?: continue
                val blkAppends = appendCallsByBlock[blk.start].orEmpty()
                val nextAppend = blkAppends.getOrNull(idx + 1) ?: run {
                    val nxt = blk.succ.singleOrNull()?.let { ssa.blocks[it] } ?: return@run null
                    appendCallsByBlock[nxt.start]?.firstOrNull()
                } ?: continue
                val w = storageWidth(fm.descriptor) ?: continue
                val isRef = fm.descriptor.startsWith("L") || fm.descriptor.startsWith("[")
                val arg = nextAppend.site.env[TargetAbi.current().intArg(1)] ?: continue
                val off = extractThisFieldOff(arg, w, isRef) ?: continue
                out.add(off to fm)
            }
            return out.takeIf { it.isNotEmpty() }
        }

        /** Match bracketed scalar field comparison runs in `equals(Object)` between uniquely matched calls. */
        internal fun proveEqualsComparisonRuns(
            binary: BinaryFile,
            cls: String,
            m: PlatformBytecode.Method,
            addr: Long,
            hubs: Hubs
        ): List<Pair<Long, PlatformBytecode.Member>>? {
            if (m.name != "equals" || m.descriptor != "(Ljava/lang/Object;)Z" || m.hasExceptionHandlers) return null
            val chain = hubs.superChain(cls).toSet()
            val ins = m.instructions
            val castStoreIdx = ins.indices.firstOrNull { idx ->
                idx >= 1 && ins[idx - 1].opcode == 192 && ins[idx].opcode in setOf(58, 75, 76, 77, 78)
            } ?: return null
            val otherSlot = when (ins[castStoreIdx].opcode) {
                75 -> 0; 76 -> 1; 77 -> 2; 78 -> 3
                else -> ins[castStoreIdx].local ?: return null
            }

            fun localOf(i: PlatformBytecode.Instruction): Int? = when (i.opcode) {
                42 -> 0; 43 -> 1; 44 -> 2; 45 -> 3
                25 -> i.local
                else -> null
            }

            val tokens = ArrayList<EqToken>()
            var idx = castStoreIdx + 1
            while (idx < ins.size) {
                if (idx + 4 < ins.size &&
                    localOf(ins[idx]) == 0 && ins[idx + 1].opcode == 180 &&
                    localOf(ins[idx + 2]) == otherSlot && ins[idx + 3].opcode == 180 &&
                    ins[idx + 4].opcode in setOf(159, 160, 165, 166)
                ) {
                    val m1 = ins[idx + 1].member
                    val m2 = ins[idx + 3].member
                    val w = m1?.let { storageWidth(it.descriptor) }
                    if (m1 != null && m1 == m2 && m1.owner in chain && w in setOf(1, 2, 4)) {
                        tokens.add(EqToken.Cmp(m1, w!!))
                        idx += 5
                        continue
                    }
                }
                val cur = ins[idx]
                if (cur.opcode in setOf(182, 183, 184, 185) && cur.member != null) {
                    if (cur.opcode == 183 && cur.member.name == "equals" && cur.member.owner != cls) break
                    tokens.add(EqToken.Call(cur.member.name))
                }
                idx++
            }
            // Extract segments bounded by non-equals helper noise? Wait: keep all Call(equals / nullSafeEquals / equals*) as boundaries.
            data class BcRun(val startAnchor: String, val endAnchor: String?, val cmps: List<EqToken.Cmp>)
            val bcRuns = ArrayList<BcRun>()
            var lastAnchor: String? = null
            var curCmps = ArrayList<EqToken.Cmp>()
            for (tk in tokens) {
                when (tk) {
                    is EqToken.Cmp -> curCmps.add(tk)
                    is EqToken.Call -> {
                        if (lastAnchor != null && curCmps.isNotEmpty()) {
                            bcRuns.add(BcRun(lastAnchor, tk.methodName, curCmps))
                        }
                        curCmps = ArrayList()
                        lastAnchor = tk.methodName
                    }
                }
            }
            if (lastAnchor != null && curCmps.isNotEmpty()) {
                bcRuns.add(BcRun(lastAnchor, null, curCmps))
            }
            if (bcRuns.isEmpty()) return null

            val flow = NativeStaticInitialization.graph(binary, addr, true) ?: return null
            val mapping = binary.svmMapping()
            val ssa = try { SsaBuilder(flow, TargetAbi.of(binary)) { mapping.getMethodName(it) }.build() } catch (_: Throwable) { return null }
            val roots = ExpressionRoots()
            val spills = buildSpillMap(ssa, roots)
            val rdi = Expr.Entry(TargetAbi.current().intArg(0), 8)
            val rsi = Expr.Entry(TargetAbi.current().intArg(1), 8)

            fun unwrapLoad(expr: Expr, expectedWidth: Int): Expr.Load? {
                var cur = expr
                val seen = HashSet<SsaValue>()
                for (step in 0 until 16) {
                    cur = when (cur) {
                        is Expr.Use -> if (seen.add(cur.value)) cur.value.def ?: return null else return null
                        is Expr.Ext -> cur.a
                        is Expr.Trunc -> if (cur.width < expectedWidth) return null else cur.a
                        is Expr.Load -> return cur.takeIf { it.width == expectedWidth }
                        else -> return null
                    }
                }
                return null
            }

            fun extractPeerCmp(blk: SsaBlock): Triple<Long, Int, Long>? {
                if (blk.stmts.any { it is Stmt.Call && !mapping.getMethodName(it.site.target ?: -1).orEmpty().contains("ImplicitExceptions") }) return null
                val br = blk.stmts.lastOrNull() as? Stmt.Branch ?: return null
                val cond = roots.resolve(br.cond) as? Expr.Cond ?: return null
                val flags = roots.resolve(cond.flags) as? Expr.Flags ?: return null
                if (flags.kind != FlagKind.CMP || flags.operandWidth !in setOf(1, 2, 4)) return null
                val la = unwrapLoad(flags.a, flags.operandWidth) ?: return null
                val lb = unwrapLoad(flags.b, flags.operandWidth) ?: return null
                val (ba, oa) = addConst(la.address, roots)
                val (bb, ob) = addConst(lb.address, roots)
                if (oa != ob || oa < 4L || oa > 65536L) return null
                val ra = resolveSpillBase(ba, roots, spills)
                val rb = resolveSpillBase(bb, roots, spills)
                if (setOf(ra, rb) != setOf(rdi, rsi)) return null
                val contStart = when (cond.cc) {
                    Cc.E -> br.taken
                    Cc.NE -> br.fallthrough
                    else -> return null
                }
                return Triple(oa, flags.operandWidth, contStart)
            }

            // Walk the unique post-nullSafeEquals continue spine collecting NativeCall -> List<NativeCmp>.
            data class NatCmp(val offset: Long, val width: Int)
            data class NatRun(val startAnchor: String, val endAnchor: String?, val cmps: List<NatCmp>)

            fun returnsZero(bStart: Long): Boolean {
                val b = ssa.blocks[bStart] ?: return false
                if (b.stmts.any { it is Stmt.Call && !isBenignSvmRuntimeCall(binary, it) && !mapping.getMethodName(it.site.target ?: -1).orEmpty().contains("ImplicitExceptions") }) return false
                val r = tailReturnOf(binary, ssa, b)
                if (r != null) {
                    return (roots.resolve(r.env[TargetAbi.current().intRetLoc] ?: return false) as? Expr.Const)?.value == 0L
                }
                val joinId = b.succ.singleOrNull() ?: return false
                val jb = ssa.blocks[joinId] ?: return false
                if (tailReturnOf(binary, ssa, jb) == null) return false
                val raxWrite = b.stmts.filterIsInstance<Stmt.Assign>().lastOrNull { it.value.loc == TargetAbi.current().intRetLoc } ?: return false
                return (roots.resolve(raxWrite.value.def ?: return false) as? Expr.Const)?.value == 0L
            }

            val startCalls = ssa.blocks.values.flatMap { blk ->
                blk.stmts.filterIsInstance<Stmt.Call>().mapNotNull { st ->
                    val name = st.site.target?.let(mapping::getMethodName)?.substringAfterLast('.') ?: return@mapNotNull null
                    if (name == "nullSafeEquals") blk to name else null
                }
            }
            if (startCalls.isEmpty()) return null
            val allRecovered = LinkedHashSet<Pair<Long, PlatformBytecode.Member>>()
            for ((anchorBlk, anchorName) in startCalls) {
                // Walk forward along the continue spine from anchorBlk (which tested rax != 0)
                val natRuns = ArrayList<NatRun>()
                var curAnchor = anchorName
                var curCmps = ArrayList<NatCmp>()
                var curBlk: SsaBlock? = run {
                    val br = anchorBlk.stmts.lastOrNull() as? Stmt.Branch
                    if (br != null) {
                        when {
                            returnsZero(br.fallthrough) -> ssa.blocks[br.taken]
                            returnsZero(br.taken) -> ssa.blocks[br.fallthrough]
                            else -> null
                        }
                    } else anchorBlk.succ.singleOrNull()?.let { ssa.blocks[it] }
                }
                val visited = HashSet<Long>()
                var steps = 0
                while (curBlk != null && visited.add(curBlk.start) && steps++ < 64) {
                    val peer = extractPeerCmp(curBlk)
                    if (peer != null) {
                        curCmps.add(NatCmp(peer.first, peer.second))
                        curBlk = ssa.blocks[peer.third]
                        continue
                    }
                    val calls = curBlk.stmts.filterIsInstance<Stmt.Call>().filter {
                        !mapping.getMethodName(it.site.target ?: -1).orEmpty().contains("ImplicitExceptions")
                    }
                    if (calls.size == 1) {
                        val cName = calls.single().site.target?.let(mapping::getMethodName)?.substringAfterLast('.')
                        if (cName != null) {
                            if (curCmps.isNotEmpty()) {
                                natRuns.add(NatRun(curAnchor, cName, curCmps))
                                curCmps = ArrayList()
                            }
                            curAnchor = cName
                            val br = curBlk.stmts.lastOrNull() as? Stmt.Branch
                            curBlk = if (br != null) {
                                when {
                                    returnsZero(br.fallthrough) -> ssa.blocks[br.taken]
                                    returnsZero(br.taken) -> ssa.blocks[br.fallthrough]
                                    else -> null
                                }
                            } else curBlk.succ.singleOrNull()?.let { ssa.blocks[it] }
                            continue
                        }
                    }
                    if (curCmps.isNotEmpty()) {
                        natRuns.add(NatRun(curAnchor, null, curCmps))
                    }
                    break
                }
                // Match NatRun against unique BcRun with matching anchor signatures and exact width sequence.
                for (nr in natRuns) {
                    val matches = bcRuns.filter { br ->
                        br.startAnchor == nr.startAnchor &&
                            (nr.endAnchor == null || br.endAnchor == nr.endAnchor ||
                                (nr.endAnchor == "equals" && br.endAnchor in setOf("equals", "nullSafeEquals"))) &&
                            br.cmps.size == nr.cmps.size &&
                            br.cmps.zip(nr.cmps).all { (bc, nc) -> bc.width == nc.width }
                    }
                    val single = matches.singleOrNull() ?: continue
                    for ((bc, nc) in single.cmps.zip(nr.cmps)) {
                        allRecovered.add(nc.offset to bc.mem)
                    }
                }
            }
            return allRecovered.toList().takeIf { it.isNotEmpty() }
        }

        /** Match trailing contiguous direct `this.f = other.f` copies in copy constructors (`<init>(SameCls)`). */
        private fun resolveBasePhi(
            e: Expr,
            roots: ExpressionRoots,
            spills: Map<Long, Expr>,
            seen: HashSet<SsaValue> = HashSet()
        ): Expr? {
            var cur = roots.resolve(e)
            var hops = 0
            while (hops++ < 16) {
                cur = when {
                    cur is Expr.Entry -> return cur
                    cur is Expr.Use && !cur.value.isPhi -> {
                        val d = cur.value.def ?: return null
                        if (!seen.add(cur.value)) return null
                        roots.resolve(d)
                    }
                    cur is Expr.Use && cur.value.isPhi -> {
                        if (!seen.add(cur.value)) return null
                        val ins = cur.value.phiInputs?.values?.toList() ?: return null
                        return ins.mapNotNull { inp -> resolveBasePhi(inp, roots, spills, HashSet(seen)) }.distinct().singleOrNull()
                    }
                    else -> return resolveSpillBase(cur, roots, spills)
                }
            }
            return null
        }

        internal fun proveDirectTailCopySequence(
            binary: BinaryFile,
            cls: String,
            m: PlatformBytecode.Method,
            addr: Long
        ): List<Pair<Long, PlatformBytecode.Member>>? {
            val (params, _) = parseMethodDescriptor(m.descriptor) ?: return null
            if (params.singleOrNull() != cls || m.hasExceptionHandlers) return null
            val ins = m.instructions
            if (ins.isEmpty() || ins.last().opcode != 177) return null
            val copiesReversed = ArrayList<PlatformBytecode.Member>()
            var idx = ins.size - 2
            while (idx >= 3) {
                val i0 = ins[idx - 3]
                val i1 = ins[idx - 2]
                val i2 = ins[idx - 1]
                val i3 = ins[idx]
                if (i0.opcode == 42 && i0.local == 0 && isLoadLocal1(i1) &&
                    i2.opcode == 180 && i3.opcode == 181 && i2.member != null && i2.member == i3.member
                ) {
                    copiesReversed.add(i2.member)
                    idx -= 4
                } else break
            }
            if (copiesReversed.size < 2) return null
            val tailCopies = copiesReversed.reversed()

            val flow = NativeStaticInitialization.graph(binary, addr, true) ?: return null
            val ssa = try { SsaBuilder(flow, TargetAbi.of(binary)) { binary.svmMapping().getMethodName(it) }.build() } catch (_: Throwable) { return null }
            val roots = ExpressionRoots()
            val spills = buildSpillMap(ssa, roots)
            val rdi = Expr.Entry(TargetAbi.current().intArg(0), 8)
            val rsi = Expr.Entry(TargetAbi.current().intArg(1), 8)
            val r15 = Expr.Entry(TargetAbi.current().threadLoc, 8)

            fun unwrapLoadSrc(e: Expr, w: Int, seen: HashSet<SsaValue> = HashSet()): Long? {
                var cur = roots.resolve(e)
                for (step in 0 until 8) {
                    cur = when (cur) {
                        is Expr.Use -> {
                            if (!seen.add(cur.value)) return null
                            if (cur.value.isPhi) {
                                val offs = cur.value.phiInputs?.values?.mapNotNull { unwrapLoadSrc(it, w, HashSet(seen)) }?.distinct()
                                return offs?.singleOrNull()
                            } else roots.resolve(cur.value.def ?: return null)
                        }
                        is Expr.Ext -> roots.resolve(cur.a)
                        is Expr.Trunc -> if (cur.width >= w) roots.resolve(cur.a) else return null
                        is Expr.Load -> {
                            if (cur.width != w) return null
                            val (lb, loff) = addConst(cur.address, roots)
                            return if (resolveBasePhi(lb, roots, spills) == rsi && loff >= 4L) loff else null
                        }
                        else -> return null
                    }
                }
                return null
            }

            val retBlk = ssa.blocks.values.singleOrNull { b -> b.stmts.lastOrNull() is Stmt.Return } ?: return null
            // Collect backwards from retBlk's statements: sequence of Copy(off, w) and pre-copy Zero(w) on rdi
            val copiesRev = ArrayList<Pair<Long, Int>>()
            val zeroWidthsRev = ArrayList<Int>()
            for (st in retBlk.stmts.asReversed()) {
                if (st !is Stmt.Store) continue
                val (tb, to) = addConst(st.target, roots)
                if (roots.resolve(tb) == r15) continue
                if (resolveBasePhi(tb, roots, spills) != rdi || to < 4L || to > 65536L) break
                val srcOff = unwrapLoadSrc(st.value, st.width)
                if (srcOff != null && srcOff == to && zeroWidthsRev.isEmpty()) {
                    copiesRev.add(to to st.width)
                } else if ((roots.resolve(st.value) as? Expr.Const)?.value == 0L && copiesRev.isNotEmpty()) {
                    zeroWidthsRev.add(st.width)
                } else break
            }
            val natCopies = copiesRev.reversed()
            val zeroWidths = zeroWidthsRev.reversed()
            if (natCopies.size < 2 || natCopies.size > tailCopies.size) return null
            val skipped = tailCopies.size - natCopies.size
            if (skipped > zeroWidths.size) return null
            if (skipped > 0 && zeroWidths.takeLast(skipped) != tailCopies.take(skipped).map { storageWidth(it.descriptor) }) return null
            val suffix = tailCopies.drop(skipped)
            if (suffix.zip(natCopies).all { (mem, nc) -> storageWidth(mem.descriptor) == nc.second }) {
                return natCopies.map { it.first }.zip(suffix)
            }
            return null
        }

        /** Match un-anchored constructor field writes bracketed between already-proved anchor fields or at tail. */
        internal fun proveLinearInitBetweenAnchors(
            binary: BinaryFile,
            cls: String,
            m: PlatformBytecode.Method,
            addr: Long,
            knownOffsets: Map<Pair<String, String>, Long>,
            hubs: Hubs
        ): List<Pair<Long, PlatformBytecode.Member>>? {
            if (m.name != "<init>" || m.hasExceptionHandlers) return null
            val chain = hubs.superChain(cls).toSet()
            data class BcWrite(val mem: PlatformBytecode.Member, val width: Int, val kind: InitKind)

            // Trace all `putfield` on `this` in linear constructors (walking past super() calls & TLAB/Object inits).
            val bcWrites = ArrayList<BcWrite>()
            val ins = m.instructions
            val stack = ArrayList<InitKind>()
            var stop = false
            for (idx in ins.indices) {
                if (stop) break
                val cur = ins[idx]
                when (cur.opcode) {
                    1 -> stack.add(InitKind.Const(0L)) // aconst_null
                    in 2..8 -> stack.add(InitKind.Const((cur.opcode - 3).toLong()))
                    in 9..15 -> stack.add(InitKind.Const(0L))
                    16, 17 -> stack.add(InitKind.Const((cur.intConstant ?: 0).toLong()))
                    18, 19 -> stack.add(cur.literal?.let { InitKind.StrLit(it) } ?: InitKind.AnyOther)
                    20, 178 -> stack.add(InitKind.AnyOther)
                    42 -> stack.add(InitKind.AnyOther)
                    in 21..25, in 26..41, in 43..45 -> {
                        val loc = cur.local
                        stack.add(if (loc != null && loc >= 1) InitKind.Param(loc) else InitKind.AnyOther)
                    }
                    89 -> stack.add(stack.lastOrNull() ?: break)
                    187 -> stack.add(InitKind.NewObj(cur.member?.owner ?: findNewClassName(ins, idx) ?: ""))
                    183 -> {
                        val cm = cur.member ?: break
                        val (cp, _) = parseMethodDescriptor(cm.descriptor) ?: break
                        if (stack.size < cp.size + 1) break
                        repeat(cp.size) { stack.removeLast() }
                        val recv = stack.removeLast()
                        if (recv is InitKind.NewObj && stack.lastOrNull() == recv) stack[stack.lastIndex] = recv
                    }
                    181 -> {
                        val mem = cur.member ?: break
                        if (stack.size < 2) break
                        val v = stack.removeLast()
                        stack.removeLast()
                        val w = storageWidth(mem.descriptor)
                        if (mem.owner in chain && w != null && mem.descriptor != "J" && mem.descriptor != "D") {
                            bcWrites.add(BcWrite(mem, w, v))
                        }
                    }
                    else -> if (cur.opcode in 153..177 || cur.opcode in setOf(182, 184, 185, 186, 198, 199)) {
                        // Only stop after we saw at least one putfield, or ignore super() args setup.
                        if (bcWrites.isNotEmpty() || cur.opcode != 182) stop = true
                    }
                }
            }
            if (bcWrites.size < 3) return null

            val flow = NativeStaticInitialization.graph(binary, addr, true) ?: return null
            val ssa = try { SsaBuilder(flow, TargetAbi.of(binary)) { binary.svmMapping().getMethodName(it) }.build() } catch (_: Throwable) { return null }
            val roots = ExpressionRoots()
            val spills = buildSpillMap(ssa, roots)
            val rdi = Expr.Entry(TargetAbi.current().intArg(0), 8)
            val r15 = Expr.Entry(TargetAbi.current().threadLoc, 8)
            val r14 = Expr.Entry(TargetAbi.current().heapBaseLoc, 8)

            fun allocOwner(e: Expr): String? {
                var cur = roots.resolve(e)
                while (cur is Expr.Trunc || cur is Expr.Ext || (cur is Expr.Use && !cur.value.isPhi)) {
                    cur = when (cur) {
                        is Expr.Trunc -> roots.resolve(cur.a)
                        is Expr.Ext -> roots.resolve(cur.a)
                        is Expr.Use -> roots.resolve(cur.value.def ?: return null)
                        else -> break
                    }
                }
                val bin = cur as? Expr.Binary ?: return null
                if (bin.op != BinOp.SHR && bin.op != BinOp.SAR) return null
                val sub = roots.resolve(bin.a) as? Expr.Binary ?: return null
                if (sub.op != BinOp.SUB || roots.resolve(sub.b) != r14) return null
                val ptrCands = ArrayList<Expr>()
                fun collectPtrs(x: Expr, seen: HashSet<SsaValue> = HashSet()) {
                    var p = roots.resolve(x)
                    while (p is Expr.Use && !p.value.isPhi && seen.add(p.value) && p.value.def != null) p = roots.resolve(p.value.def!!)
                    if (p is Expr.Use && p.value.isPhi && seen.add(p.value)) {
                        p.value.phiInputs?.values?.forEach { collectPtrs(it, seen) }
                    } else ptrCands.add(p)
                }
                collectPtrs(sub.a)
                val candSet = ptrCands.toSet()
                val found = LinkedHashSet<String>()
                // TLAB hub tag stored at `[ptr]`
                for (b in ssa.blocks.values) for (st in b.stmts) {
                    if (st is Stmt.Store && st.width == 4) {
                        val (tb, to) = addConst(st.target, roots)
                        if (to == 0L && roots.resolve(tb) in candSet) {
                            factoryHubTagConst(st.value, roots)?.let { tag ->
                                hubs.hubAt(tag ushr 2)?.name?.let(found::add)
                            }
                        }
                    }
                }
                return found.singleOrNull()
            }

            fun stepTlabOrBarrier(blk: SsaBlock, br: Stmt.Branch): Long? {
                skipBarrierMerge(binary, ssa, blk.start, br)?.let { return it }
                fun reachesWithin(startId: Long, maxHops: Int, allowStubCall: Boolean): LinkedHashSet<Long>? {
                    val q = ArrayDeque<Pair<Long, Int>>()
                    val reach = LinkedHashSet<Long>()
                    q.add(startId to 0)
                    while (q.isNotEmpty()) {
                        val (id, d) = q.removeFirst()
                        if (!reach.add(id) || d >= maxHops) continue
                        val b0 = ssa.blocks[id] ?: continue
                        val calls = b0.stmts.count {
                            it is Stmt.Call && !isBenignSvmRuntimeCall(binary, it) &&
                                !binary.svmMapping().getMethodName(it.site.target ?: -1).orEmpty().contains("Implicit")
                        }
                        if (calls > (if (allowStubCall) 8 else 0)) continue
                        if (!allowStubCall) {
                            val writesThis = b0.stmts.any { s ->
                                s is Stmt.Store && addConst(s.target, roots).let { (tb, to) -> to >= 4L && resolveBasePhi(tb, roots, spills) == rdi }
                            }
                            if (writesThis) return null
                        }
                        for (nx in b0.succ) q.add(nx to (d + 1))
                    }
                    return reach
                }
                val f0 = reachesWithin(br.fallthrough, 4, allowStubCall = false)
                val t1 = reachesWithin(br.taken, 6, allowStubCall = true)
                f0?.firstOrNull { t1 != null && it in t1 }?.let { return it }
                val t0 = reachesWithin(br.taken, 4, allowStubCall = false)
                val f1 = reachesWithin(br.fallthrough, 6, allowStubCall = true)
                return t0?.firstOrNull { f1 != null && it in f1 }
            }

            val (ctorParams, _) = parseMethodDescriptor(m.descriptor) ?: (emptyList<String>() to "void")
            val singleSlotParams = ctorParams.none { it == "long" || it == "double" }
            val argRegs = TargetAbi.of(binary).javaIntParamLocs.drop(1).take(ctorParams.size)

            data class NatWrite(val off: Long, val width: Int, val kind: InitKind)
            val natWrites = ArrayList<NatWrite>()
            val seenOffs = HashSet<Long>()
            // Walk linear path through entry block (skipping write-barrier & TLAB diamonds after each store)
            var curBlk: SsaBlock? = ssa.effectiveEntryBlock()
            val visited = HashSet<Long>()
            var hops = 0
            while (curBlk != null && visited.add(curBlk.start) && hops++ < 64) {
                for (st in curBlk.stmts) {
                    if (st !is Stmt.Store) continue
                    val (tb, to) = addConst(st.target, roots)
                    if (roots.resolve(tb) == r15 || resolveBasePhi(tb, roots, spills) != rdi || to < 4L || to > 65536L) continue
                    if (!seenOffs.add(to)) continue
                    val kind = when (val rv = roots.resolve(st.value)) {
                        is Expr.Const -> {
                            val strText = if (st.width == 4 && rv.value > 0L) {
                                try {
                                    val hOff = (rv.value and 0xFFFF_FFFFL) shl 3
                                    if (binary.heapObjectClassName(hOff) == "java.lang.String") {
                                        (binary.getInstanceFromHeap(hOff)?.value as? io.vlinx.image.analyzer.ir0.analysis.data.instance.StringInstanceInfo)?.value
                                    } else null
                                } catch (_: Throwable) { null }
                            } else null
                            if (strText != null) InitKind.StrLit(strText) else InitKind.Const(rv.value)
                        }
                        else -> {
                            val paramIdx = if (singleSlotParams && argRegs.isNotEmpty()) {
                                val srcLoc = entryCompressedSource(st.value, st.width, roots)
                                val idx = if (srcLoc != null) argRegs.indexOfFirst { it == srcLoc } else -1
                                if (idx >= 0) idx + 1 else null
                            } else null
                            if (paramIdx != null) InitKind.Param(paramIdx)
                            else allocOwner(st.value)?.let { InitKind.NewObj(it) } ?: InitKind.AnyOther
                        }
                    }
                    natWrites.add(NatWrite(to, st.width, kind))
                }
                curBlk = when (val last = curBlk.stmts.lastOrNull()) {
                    is Stmt.Branch -> stepTlabOrBarrier(curBlk, last)?.let { ssa.blocks[it] }
                    else -> if (curBlk.succ.size == 1 && !curBlk.stmts.any {
                            it is Stmt.Call && !isBenignSvmRuntimeCall(binary, it) &&
                                !binary.svmMapping().getMethodName(it.site.target ?: -1).orEmpty().contains("Implicit")
                        }) {
                        ssa.blocks[curBlk.succ.single()]
                    } else null
                }
            }
            if (natWrites.isEmpty()) return null

            // Match anchor pairs `(bcIdx, natIdx)` where `(mem.owner, mem.name)` in `knownOffsets` equals `natWrites[natIdx].off`.
            val anchors = ArrayList<Pair<Int, Int>>()
            var lastNat = -1
            for (bi in bcWrites.indices) {
                val bw = bcWrites[bi]
                val ko = knownOffsets[bw.mem.owner to bw.mem.name] ?: continue
                val ni = ((lastNat + 1) until natWrites.size).firstOrNull { natWrites[it].off == ko && natWrites[it].width == bw.width }
                if (ni != null) {
                    anchors.add(bi to ni)
                    lastNat = ni
                }
            }
            if (anchors.isEmpty()) return null
            val out = ArrayList<Pair<Long, PlatformBytecode.Member>>()
            fun kindMatches(bk: InitKind, nk: InitKind): Boolean = when (bk) {
                is InitKind.Const -> nk is InitKind.Const && (bk.bits == nk.bits)
                is InitKind.NewObj -> nk is InitKind.NewObj && bk.cls == nk.cls
                is InitKind.StrLit -> nk is InitKind.StrLit && bk.text == nk.text
                is InitKind.Param -> nk is InitKind.Param && bk.index == nk.index
                InitKind.AnyOther -> true
            }
            for (ai in 0 until anchors.size - 1) {
                val (b0, n0) = anchors[ai]
                val (b1, n1) = anchors[ai + 1]
                val gap = b1 - b0 - 1
                if (gap in 1..12 && (n1 - n0 - 1) == gap) {
                    val ok = (1..gap).all { d ->
                        val bw = bcWrites[b0 + d]
                        val nw = natWrites[n0 + d]
                        bw.width == nw.width && kindMatches(bw.kind, nw.kind)
                    }
                    if (ok) {
                        for (d in 1..gap) out.add(natWrites[n0 + d].off to bcWrites[b0 + d].mem)
                    }
                }
            }
            // Also check trailing contiguous prefix from the last anchor for `NewObj` / `Const` / `StrLit` / `Param` initializers.
            val (bLast, nLast) = anchors.last()
            val maxTail = minOf(8, bcWrites.size - 1 - bLast, natWrites.size - 1 - nLast)
            for (d in 1..maxTail) {
                val bw = bcWrites[bLast + d]; val nw = natWrites[nLast + d]
                if (bw.width == nw.width && bw.kind !is InitKind.AnyOther && kindMatches(bw.kind, nw.kind)) {
                    out.add(nw.off to bw.mem)
                } else break
            }
            return out.takeIf { it.isNotEmpty() }
        }

        private fun isAssignableType(hubs: Hubs, source: String, target: String): Boolean {
            if (source == target) return true
            val visited = HashSet<String>()
            val queue = ArrayDeque(listOf(source))
            while (queue.isNotEmpty()) {
                val c = queue.removeFirst()
                if (!visited.add(c)) continue
                if (c == target) return true
                hubs.hub(c)?.superName?.let(queue::add)
                hubs.interfacesOf(c).forEach(queue::add)
                hubs.hub(c)?.interfaces?.forEach(queue::add)
            }
            return false
        }

        private fun sameEntryRdi(e: Expr, roots: ExpressionRoots, abi: TargetAbi = TargetAbi.LINUX_AMD64, visited: MutableSet<SsaValue> = HashSet()): Boolean {
            val cur = roots.resolve(e)
            if (cur is Expr.Entry && cur.loc == TargetAbi.current().intArg(0)) return true
            if (cur is Expr.Use) {
                if (!visited.add(cur.value)) return true
                cur.value.def?.let { return sameEntryRdi(it, roots, abi, visited) }
                val inputs = cur.value.phiInputs?.values
                if (inputs != null && inputs.isNotEmpty()) {
                    return inputs.all { sameEntryRdi(it, roots, abi, visited) }
                }
            }
            return false
        }

        /** Match `FactoryMethodHolder.Simple_constructor_...` parameter stores `[newObj + off] = param_i`. */
        private data class AllocMatcher(
            val size: Long,
            val isObject: (Expr) -> Boolean,
            val storeFieldOffset: (Expr) -> Long?
        )

        private fun findAllocMatcher(
            ssa: SsaFunction,
            binary: BinaryFile,
            cls: String,
            hubs: Hubs,
            roots: ExpressionRoots
        ): AllocMatcher? {
            val clsHub = hubs.hub(cls) ?: return null
            val size = hubs.instanceSize(cls) ?: return null
            val expectedHubTag = clsHub.offset shl 2
            val newAllocs = HashSet<CallSite>()
            // TLAB-coalesced allocations can sit at a non-zero offset from `load8[r15 + 40]`.
            val tlabAllocs = ArrayList<Pair<SsaValue, Long>>()

            fun directSsaVal(e: Expr): SsaValue? {
                var cur = e
                for (step in 0 until 8) {
                    val c = cur as? Expr.Use ?: return null
                    val v = c.value
                    val d = v.def
                    if (d is Expr.Use) cur = d else return v
                }
                return null
            }

            fun isTlabLoad(v: SsaValue): Boolean {
                val d = v.def as? Expr.Load ?: return false
                if (d.width != 8) return false
                val (tb, toff) = addConst(d.address, roots)
                return tb == Expr.Entry(TargetAbi.current().threadLoc, 8) && toff == 40L
            }

            for (b in ssa.blocks.values) {
                for (st in b.stmts) {
                    if (st is Stmt.Call) {
                        val name = st.site.target?.let { binary.svmMapping().getMethodName(it) }.orEmpty()
                        if (io.vlinx.image.analyzer.meta.svm.SvmRuntimeStubs.isSlowNewInstance(name) && st.site.env[TargetAbi.current().intArg(0)]?.let {
                                val (base, off) = addConst(it, roots)
                                (base == Expr.Entry(TargetAbi.current().heapBaseLoc, 8) && off == clsHub.offset) ||
                                    factoryHubTagConst(it, roots) == expectedHubTag
                            } == true) {
                            newAllocs.add(st.site)
                        }
                    }
                    if (st is Stmt.Store && st.width == 4) {
                        val (base, off) = addConstRaw(st.target, roots)
                        val sv = directSsaVal(base)
                        if (off >= 0L && sv != null && isTlabLoad(sv)) {
                            val tagVal = factoryHubTagConst(st.value, roots)
                            if (tagVal == expectedHubTag) tlabAllocs.add(sv to off)
                        }
                    }
                }
            }
            if (newAllocs.isEmpty() && tlabAllocs.isEmpty()) return null

            fun matchesSlow(e: Expr, depth: Int): Boolean {
                if (depth > 8) return false
                val sv = directSsaVal(e)
                if (sv != null) {
                    val d = sv.def
                    if (d is Expr.CallResult) return d.loc == TargetAbi.current().intRetLoc && d.call in newAllocs
                    if (sv.isPhi) {
                        val ins = sv.phiInputs?.values
                        return !ins.isNullOrEmpty() && ins.any { matchesSlow(it, depth + 1) }
                    }
                }
                val r = roots.resolve(e)
                return r is Expr.CallResult && r.loc == TargetAbi.current().intRetLoc && r.call in newAllocs
            }

            fun matchesTlabBase(e: Expr, targetSv: SsaValue, depth: Int): Boolean {
                if (depth > 8) return false
                val sv = directSsaVal(e) ?: return false
                if (sv === targetSv) return true
                if (sv.isPhi) {
                    val ins = sv.phiInputs?.values
                    return !ins.isNullOrEmpty() && ins.any { matchesTlabBase(it, targetSv, depth + 1) }
                }
                return false
            }

            fun isObject(e: Expr): Boolean {
                val (eb, eo) = addConstRaw(e, roots)
                if (eo == 0L && newAllocs.isNotEmpty() && matchesSlow(eb, 0)) return true
                return tlabAllocs.any { (sv, tOff) -> eo == tOff && matchesTlabBase(eb, sv, 0) }
            }

            fun storeFieldOffset(target: Expr): Long? {
                val (tb, to) = addConstRaw(target, roots)
                if (to >= 4L && to < size && newAllocs.isNotEmpty() && matchesSlow(tb, 0)) return to
                for ((sv, tOff) in tlabAllocs) {
                    val rel = to - tOff
                    if (rel >= 4L && rel < size && matchesTlabBase(tb, sv, 0)) return rel
                }
                return null
            }

            return AllocMatcher(size.toLong(), ::isObject, ::storeFieldOffset)
        }

        private sealed class BytecodeStackVal {
            object This : BytecodeStackVal()
            object Other : BytecodeStackVal()
            data class Param(val index: Int) : BytecodeStackVal()
            data class ThisField(val member: PlatformBytecode.Member) : BytecodeStackVal()
            data class UninitAlloc(val id: Int) : BytecodeStackVal()
            data class ConstructedAlloc(val cls: String, val ctorDesc: String, val args: List<BytecodeStackVal>) : BytecodeStackVal()
        }

        private fun traceCtorPutfields(
            binary: BinaryFile,
            cls: String,
            ctor: PlatformBytecode.Method,
            depth: Int = 0
        ): Map<Int, PlatformBytecode.Member>? {
            if (depth > 5 || ctor.name != "<init>" || ctor.hasExceptionHandlers) return null
            val (params, _) = parseMethodDescriptor(ctor.descriptor) ?: return null
            val slotToParam = HashMap<Int, Int>()
            var slot = 1
            for ((i, pt) in params.withIndex()) {
                slotToParam[slot] = i
                slot += if (pt in setOf("long", "double")) 2 else 1
            }
            val stack = ArrayList<BytecodeStackVal>()
            val result = LinkedHashMap<Int, PlatformBytecode.Member>()
            val chain = Hubs.of(binary).superChain(cls)
            val ins = ctor.instructions
            var idx = 0
            var seenSuperInit = false
            while (idx < ins.size) {
                val cur = ins[idx]
                when (cur.opcode) {
                    in 1..15, 16, 17, 18, 19, 20, 178 -> { stack.add(BytecodeStackVal.Other); idx++ }
                    42 -> { stack.add(BytecodeStackVal.This); idx++ }
                    in 21..25 -> {
                        val p = cur.local?.let(slotToParam::get)
                        stack.add(if (p != null) BytecodeStackVal.Param(p) else BytecodeStackVal.Other)
                        idx++
                    }
                    in 26..29, in 30..33, in 34..37, in 38..41, in 43..45 -> {
                        val localIdx = when (cur.opcode) {
                            in 26..29 -> cur.opcode - 26
                            in 30..33 -> cur.opcode - 30
                            in 34..37 -> cur.opcode - 34
                            in 38..41 -> cur.opcode - 38
                            else -> cur.opcode - 42
                        }
                        val p = slotToParam[localIdx]
                        stack.add(if (p != null) BytecodeStackVal.Param(p) else BytecodeStackVal.Other)
                        idx++
                    }
                    in 153..166, 198, 199 -> {
                        // Allow simple argument validation guards (`if <cond> { new X(...); athrow; }`) with no field writes.
                        val popCount = if (cur.opcode in 159..166) 2 else 1
                        if (stack.size < popCount) return null
                        repeat(popCount) { stack.removeAt(stack.lastIndex) }
                        var j = idx + 1
                        var foundThrow = false
                        while (j < ins.size && j <= idx + 12) {
                            val op = ins[j].opcode
                            if (op == 191) { foundThrow = true; break } // athrow
                            if (op in setOf(167, 172, 173, 174, 175, 176, 177, 179, 181)) break
                            j++
                        }
                        if (!foundThrow) return null
                        idx = j + 1
                    }
                    89 -> { stack.add(stack.lastOrNull() ?: return null); idx++ }
                    184 -> {
                        val mem = cur.member ?: return null
                        val (cp, cret) = parseMethodDescriptor(mem.descriptor) ?: return null
                        if (stack.size < cp.size) return null
                        repeat(cp.size) { stack.removeAt(stack.lastIndex) }
                        if (cret != "void") stack.add(BytecodeStackVal.Other)
                        idx++
                    }
                    182 -> {
                        val mem = cur.member ?: return null
                        val (cp, cret) = parseMethodDescriptor(mem.descriptor) ?: return null
                        if (stack.size < cp.size + 1) return null
                        val args = ArrayList<BytecodeStackVal>(cp.size)
                        repeat(cp.size) { args.add(0, stack.removeAt(stack.lastIndex)) }
                        val recv = stack.removeAt(stack.lastIndex)
                        if (recv == BytecodeStackVal.This && cp.size == 1 && cret == "void" && mem.owner in chain) {
                            val arg = args[0]
                            var resolvedSetterField: PlatformBytecode.Member? = null
                            for (owner in chain.dropWhile { it != mem.owner }) {
                                val method = RuntimeDependencies.methods(binary, owner).orEmpty()
                                    .firstOrNull { it.name == mem.name && it.descriptor == mem.descriptor && (it.access and 0x0408) == 0 }
                                if (method != null) {
                                    resolvedSetterField = pureSetterMember(owner, method)
                                    break
                                }
                            }
                            if (arg is BytecodeStackVal.Param && resolvedSetterField != null) {
                                result[arg.index] = resolvedSetterField
                            }
                        } else if (cret != "void") {
                            stack.add(BytecodeStackVal.Other)
                        }
                        idx++
                    }
                    183 -> {
                        val mem = cur.member ?: return null
                        val (cp, cret) = parseMethodDescriptor(mem.descriptor) ?: return null
                        if (stack.size < cp.size + 1) return null
                        val callArgs = ArrayList<BytecodeStackVal>(cp.size)
                        repeat(cp.size) { callArgs.add(0, stack.removeAt(stack.lastIndex)) }
                        val recv = stack.removeAt(stack.lastIndex)
                        if (recv == BytecodeStackVal.This && mem.name == "<init>" && !seenSuperInit && cp.isEmpty()) {
                            seenSuperInit = true
                        } else if (recv == BytecodeStackVal.This && mem.name == "<init>" && !seenSuperInit &&
                            ((mem.owner == cls && mem.descriptor != ctor.descriptor) || (mem.owner != cls && mem.owner in chain))
                        ) {
                            val targetCtor = RuntimeDependencies.methods(binary, mem.owner).orEmpty()
                                .firstOrNull { it.name == "<init>" && it.descriptor == mem.descriptor }
                            if (targetCtor != null) {
                                val delegated = traceCtorPutfields(binary, mem.owner, targetCtor, depth + 1) ?: return null
                                for ((di, argVal) in callArgs.withIndex()) {
                                    if (argVal is BytecodeStackVal.Param) {
                                        delegated[di]?.let { result[argVal.index] = it }
                                    }
                                }
                                seenSuperInit = true
                            } else if (!RuntimeDependencies.contains(binary, mem.owner) &&
                                Hubs.of(binary).isSubtype(cls, "java.lang.Throwable")
                            ) {
                                // Super constructor enters JDK Throwable hierarchy (e.g. RuntimeException/Throwable);
                                // treat super.<init> as opaque so subclass putfields remain provable.
                                seenSuperInit = true
                            } else {
                                return null
                            }
                        } else if (cret != "void") {
                            stack.add(BytecodeStackVal.Other)
                        }
                        idx++
                    }
                    187 -> {
                        if (!Hubs.of(binary).isSubtype(cls, "java.lang.Throwable")) return null
                        stack.add(BytecodeStackVal.Other)
                        idx++
                    }
                    181 -> {
                        val mem = cur.member ?: return null
                        if (stack.size < 2) return null
                        val value = stack.removeAt(stack.lastIndex)
                        val recv = stack.removeAt(stack.lastIndex)
                        if (recv == BytecodeStackVal.This && value is BytecodeStackVal.Param && mem.owner in chain) {
                            result[value.index] = mem
                        }
                        idx++
                    }
                    177 -> return if (result.isNotEmpty() || (depth > 0 && seenSuperInit)) result else null
                    else -> return null
                }
            }
            return null
        }

        private fun proveForwardingCallReads(
            binary: BinaryFile,
            m: PlatformBytecode.Method,
            addr: Long,
            record: (Long, FieldLayout) -> Unit
        ) {
            if ((m.access and 0x0428) != 0 || m.hasExceptionHandlers) return
            val (params, _) = parseMethodDescriptor(m.descriptor) ?: return
            val slotToParam = HashMap<Int, Int>()
            var slot = 1
            for ((i, pt) in params.withIndex()) {
                slotToParam[slot] = i
                slot += if (pt in setOf("long", "double")) 2 else 1
            }
            val ins = m.instructions
            val stack = ArrayList<BytecodeStackVal>()
            var foundCall: Pair<PlatformBytecode.Member, List<BytecodeStackVal>>? = null
            var idx = 0
            while (idx < ins.size) {
                val cur = ins[idx]
                when (cur.opcode) {
                    in 2..15, 16, 17, 18, 19, 20 -> { stack.add(BytecodeStackVal.Other); idx++ }
                    42 -> { stack.add(BytecodeStackVal.This); idx++ }
                    in 21..25, in 26..29, in 30..33, in 34..37, in 38..41, in 43..45 -> { stack.add(BytecodeStackVal.Other); idx++ }
                    180 -> {
                        val mem = cur.member ?: return
                        if (stack.isEmpty()) return
                        val recv = stack.removeAt(stack.lastIndex)
                        stack.add(if (recv == BytecodeStackVal.This) BytecodeStackVal.ThisField(mem) else BytecodeStackVal.Other)
                        idx++
                    }
                    in 182..185 -> {
                        val mem = cur.member ?: return
                        val (cp, cret) = parseMethodDescriptor(mem.descriptor) ?: return
                        val need = cp.size + if (cur.opcode == 184) 0 else 1
                        if (stack.size < need) return
                        val args = (0 until need).map { stack.removeAt(stack.lastIndex) }.asReversed()
                        if (args.any { it is BytecodeStackVal.ThisField }) {
                            foundCall = mem to args
                            break
                        }
                        if (cret != "void") stack.add(BytecodeStackVal.Other)
                        idx++
                    }
                    else -> break
                }
            }
            val (callMem, callArgs) = foundCall ?: return
            val mapping = binary.svmMapping()
            val flow = NativeStaticInitialization.graph(binary, addr, true) ?: return
            val ssa = try { SsaBuilder(flow, TargetAbi.of(binary)) { mapping.getMethodName(it) }.build() } catch (_: Throwable) { return }
            val roots = ExpressionRoots()
            val matchingCalls = ssa.blocks.values.flatMap { it.stmts }.filterIsInstance<Stmt.Call>().filter { st ->
                val info = st.site.target?.let { mapping.getMethodInfo(it) }
                info != null && info.className == callMem.owner && info.methodName == callMem.name
            }
            val targetCall = matchingCalls.singleOrNull() ?: return
            for ((pos, sv) in callArgs.withIndex()) {
                val tf = sv as? BytecodeStackVal.ThisField ?: continue
                val loc = TargetAbi.of(binary).javaIntParamLocs.getOrNull(pos) ?: continue
                val w = storageWidth(tf.member.descriptor) ?: continue
                val expr = targetCall.site.env[loc] ?: continue
                val load = peelLoad(expr, w, roots) ?: continue
                val (base, off) = addConst(load.address, roots)
                if (sameEntryRdi(base, roots, TargetAbi.of(binary)) && off >= 4L) {
                    record(off, FieldLayout(tf.member.owner, tf.member.name, tf.member.descriptor, w))
                }
            }
        }

        /**
         * Proves instance field offsets on [cls] when bytecode method [m] (or a single private helper
         * `this.helper()` it directly returns) invokes a method `calleeName` EXCLUSIVELY on `this.f`,
         * and native SSA passes a single `load4[rdi + off]` offset as `rdi` to calls to `calleeName`.
         */
        private fun proveReceiverMethodCallReads(
            binary: BinaryFile,
            cls: String,
            m: PlatformBytecode.Method,
            addr: Long,
            hubs: Hubs,
            alreadyCollected: Set<Pair<String, String>>,
            record: (Long, FieldLayout) -> Unit
        ) {
            if ((m.access and 0x0428) != 0 || m.hasExceptionHandlers) return
            val ins0 = m.instructions
            val targetBc = if (ins0.size == 3 && ins0[0].opcode == 42 &&
                ins0[1].opcode in setOf(182, 183) && ins0[1].member?.owner == cls && ins0[2].opcode == 176
            ) {
                val hm = ins0[1].member!!
                RuntimeDependencies.methods(binary, cls).orEmpty().singleOrNull {
                    it.name == hm.name && it.descriptor == hm.descriptor && !it.hasExceptionHandlers
                } ?: m
            } else m

            val ins = targetBc.instructions
            if (ins.size > 120) return
            // Map calleeName -> list of (callOwner, fieldMember or null if called on non-`this.f`).
            val callsByMethodName = HashMap<String, MutableList<Pair<String, PlatformBytecode.Member?>>>()
            for (i in ins.indices) {
                val cur = ins[i]
                if (cur.opcode !in setOf(182, 185)) continue
                val mem = cur.member ?: continue
                val (cp, _) = parseMethodDescriptor(mem.descriptor) ?: continue
                if (cp.isNotEmpty()) continue // 0-arg call on receiver: `aload_0; getfield f; invokeX`
                val prevField = if (i >= 2 && ins[i - 2].opcode == 42 && ins[i - 1].opcode == 180) {
                    ins[i - 1].member?.takeIf { it.descriptor.startsWith("L") || it.descriptor.startsWith("[") }
                } else null
                callsByMethodName.getOrPut(mem.name) { ArrayList() }.add(mem.owner to prevField)
            }
            val uniqueFieldByCallee = HashMap<String, Pair<String, PlatformBytecode.Member>>()
            for ((calleeName, uses) in callsByMethodName) {
                if (uses.any { it.second == null }) continue
                val distinctFields = uses.map { it.second!! }.distinctBy { it.owner to it.name }
                val distinctOwners = uses.map { it.first }.distinct()
                if (distinctFields.size == 1 && distinctOwners.size == 1) {
                    val fMem = distinctFields.single()
                    if ((fMem.owner to fMem.name) in alreadyCollected) continue
                    uniqueFieldByCallee[calleeName] = distinctOwners.single() to fMem
                }
            }
            if (uniqueFieldByCallee.isEmpty()) return

            val mapping = binary.svmMapping()
            val nextAddr = mapping.getNextMethodAddr(addr)
            if (nextAddr > addr && (nextAddr - addr) > 4096L) return
            val flow = NativeStaticInitialization.graph(binary, addr, true) ?: return
            if (flow.instructions.values.none { NativeValueFlow.isCall(it) }) return
            val ssa = try { SsaBuilder(flow) { mapping.getMethodName(it) }.build() } catch (_: Throwable) { return }
            val roots = ExpressionRoots()

            fun indirectVtableOffset(indirect: Expr?): Long? {
                val load = roots.resolve(indirect ?: return null) as? Expr.Load ?: return null
                if (load.width != 8) return null
                val terms = ArrayList<Expr>()
                fun flat(x0: Expr) {
                    val x = roots.resolve(x0)
                    if (x is Expr.Binary && x.op == BinOp.ADD) { flat(x.a); flat(x.b) } else terms.add(x)
                }
                flat(load.address)
                val heap = terms.singleOrNull { it is Expr.Entry && it.loc == TargetAbi.current().heapBaseLoc } ?: return null
                val off = terms.filterIsInstance<Expr.Const>().singleOrNull()?.value ?: return null
                val scaled = terms.filter { it !== heap && it !is Expr.Const }.singleOrNull() ?: return null
                val word = when {
                    scaled is Expr.Binary && scaled.op == BinOp.MUL && roots.resolve(scaled.b) == Expr.Const(8, 8) -> roots.resolve(scaled.a)
                    scaled is Expr.Binary && scaled.op == BinOp.SHL && (roots.resolve(scaled.b) as? Expr.Const)?.value == 3L -> roots.resolve(scaled.a)
                    else -> return null
                }
                var w = word
                while (w is Expr.Ext && !w.signed || w is Expr.Trunc && w.width >= 4) {
                    w = roots.resolve(if (w is Expr.Ext) w.a else (w as Expr.Trunc).a)
                }
                val shr = w as? Expr.Binary ?: return null
                if (shr.op != BinOp.SHR || (roots.resolve(shr.b) as? Expr.Const)?.value != 5L) return null
                return off
            }

            val allCalls = ssa.blocks.values.flatMap { it.stmts }.filterIsInstance<Stmt.Call>()
            if (allCalls.isEmpty()) return

            for ((calleeName, pair) in uniqueFieldByCallee) {
                val (callOwner, fieldMem) = pair
                val w = storageWidth(fieldMem.descriptor) ?: continue
                val concreteSubtypes by lazy {
                    if (callOwner == "java.lang.Object") emptyList()
                    else hubs.subtypes(callOwner)
                        .filter { hubs.isInterface(it.name) != true && hubs.isAbstract(it.name) != true }
                }
                val matchedOffsets = HashSet<Long>()
                var sawCall = false
                for (st in allCalls) {
                    val directMatch = st.site.target?.let { mapping.getMethodInfo(it) }?.let { info ->
                        info.methodName == calleeName && isAssignableType(hubs, info.className, callOwner)
                    } == true
                    val indirectMatch = !directMatch && st.site.target == null && indirectVtableOffset(st.site.indirect)?.let { vOff ->
                        val subs = concreteSubtypes
                        if (subs.isEmpty() || subs.size > 64) false
                        else {
                            val implNames = subs.mapNotNull { h ->
                                hubs.vtableEntry(h, vOff)?.let(mapping::getMethodInfo)
                                    ?.takeUnless { it.className.startsWith("com.oracle.svm.") }
                                    ?.methodName
                            }.distinct()
                            implNames.singleOrNull() == calleeName
                        }
                    } == true
                    if (!directMatch && !indirectMatch) continue
                    sawCall = true
                    val rdi = st.site.env[TargetAbi.current().intArg(0)] ?: continue
                    val off = extractThisFieldLoad(rdi, w, roots) ?: continue
                    matchedOffsets.add(off)
                }
                if (sawCall && matchedOffsets.size == 1) {
                    record(matchedOffsets.single(), FieldLayout(fieldMem.owner, fieldMem.name, fieldMem.descriptor, w))
                }
            }
        }

        /**
         * Proves a single instance field offset on [cls] when compiled instance method [m]'s bytecode
         * reads strictly one unique `this.<field>` (and calls no other instance method on `cls` that
         * reads any `this` field), and its native SSA reads strictly one unique offset off `entry(rdi)`.
         */
        /**
         * Proves 2 same-width fields on `cls` when a method `m` reads `field0` unconditionally
         * before the first branch and `field1` only after a conditional branch, and the native SSA
         * reads exactly 2 distinct offsets of that width on `this`: one in the entry block and one
         * exclusively in non-entry blocks (e.g. `ObservationConfiguration$1..3.postProcess`).
         */
        private fun proveDominatedTwoFieldReads(
            binary: BinaryFile,
            cls: String,
            m: PlatformBytecode.Method,
            addr: Long,
            hubs: Hubs,
            record: (Long, FieldLayout) -> Unit
        ) {
            if ((m.access and 0x0408) != 0 || m.hasExceptionHandlers) return
            val ins = m.instructions
            val chain = hubs.superChain(cls)
            val beforeBranch = LinkedHashSet<PlatformBytecode.Member>()
            val afterBranch = LinkedHashSet<PlatformBytecode.Member>()
            var seenBranch = false
            for (i in ins.indices) {
                val op = ins[i].opcode
                if (op in 153..166 || op == 198 || op == 199) seenBranch = true
                if (op == 180 && i > 0 && ins[i - 1].opcode == 42) {
                    val mem = ins[i].member ?: continue
                    if (mem.owner !in chain) continue
                    if (!seenBranch) beforeBranch.add(mem) else afterBranch.add(mem)
                }
            }
            if (beforeBranch.size != 1 || afterBranch.size != 1) return
            val f0 = beforeBranch.single()
            val f1 = afterBranch.single()
            if (f0 == f1) return
            val w0 = storageWidth(f0.descriptor) ?: return
            val w1 = storageWidth(f1.descriptor) ?: return
            if (w0 != w1) return
            val flow = NativeStaticInitialization.graph(binary, addr, true) ?: return
            val ssa = try { SsaBuilder(flow, TargetAbi.of(binary)) { binary.svmMapping().getMethodName(it) }.build() } catch (_: Throwable) { return }
            val roots = ExpressionRoots()
            val rdi = Expr.Entry(TargetAbi.current().intArg(0), 8)
            val blocksByOff = LinkedHashMap<Long, MutableSet<Long>>()
            for ((blkId, blk) in ssa.blocks) {
                for (st in blk.stmts) {
                    val expr = (st as? Stmt.Assign)?.value?.def ?: continue
                    val load = peelLoad(expr, w0, roots) ?: continue
                    val (base, off) = addConst(load.address, roots)
                    if (roots.resolve(base) == rdi && off >= 4L) {
                        blocksByOff.getOrPut(off) { LinkedHashSet() }.add(blkId)
                    }
                }
            }
            if (blocksByOff.size != 2) return
            fun allPathsPassThrough(through: Set<Long>, targets: Set<Long>): Boolean {
                if (through.isEmpty() || targets.isEmpty()) return false
                if (targets.any { it in through }) return false
                val reachWithout = HashSet<Long>()
                val q = ArrayDeque<Long>()
                if (ssa.entry !in through) {
                    reachWithout.add(ssa.entry)
                    q.add(ssa.entry)
                }
                while (q.isNotEmpty()) {
                    val u = q.removeFirst()
                    for (nx in ssa.blocks[u]?.succ.orEmpty()) {
                        if (nx !in through && reachWithout.add(nx)) q.add(nx)
                    }
                }
                return targets.none { it in reachWithout }
            }
            val offs = blocksByOff.keys.toList()
            val aOff = offs[0]; val bOff = offs[1]
            val aBlks = blocksByOff.getValue(aOff); val bBlks = blocksByOff.getValue(bOff)
            val aDomB = allPathsPassThrough(aBlks, bBlks) && !allPathsPassThrough(bBlks, aBlks)
            val bDomA = allPathsPassThrough(bBlks, aBlks) && !allPathsPassThrough(aBlks, bBlks)
            if (aDomB && !bDomA) {
                record(aOff, FieldLayout(f0.owner, f0.name, f0.descriptor, w0))
                record(bOff, FieldLayout(f1.owner, f1.name, f1.descriptor, w1))
            } else if (bDomA && !aDomB) {
                record(bOff, FieldLayout(f0.owner, f0.name, f0.descriptor, w0))
                record(aOff, FieldLayout(f1.owner, f1.name, f1.descriptor, w1))
            }
        }

        /**
         * Proves field offsets of a fluent builder's `build()` method (e.g. `User$UserBuilder.build()`)
         * strictly from its JAR bytecode and compiled binary SSA:
         * - `aload_0; getfield fnField; aload_0; getfield argField; invokeinterface Function.apply` followed by
         *   `new Product; dup; aload_0; getfield strField; ...; aload_0; getfield colField; invokespecial Product.<init>`
         *   where `Product.<init>` checks `"".equals(strField)` (proving `strField` via heap `""` comparison in SSA),
         *   `fnField` is the first null-checked 4-byte field at entry, `colField` is passed to a helper call in SSA,
         *   and `argField` is the remaining 4-byte field read from `this` in the entry block!
         */
        private fun proveFluentBuilderBuildReads(
            binary: BinaryFile,
            cls: String,
            m: PlatformBytecode.Method,
            addr: Long,
            hubs: Hubs,
            record: (Long, FieldLayout) -> Unit
        ) {
            if ((m.access and 0x0428) != 0 || m.hasExceptionHandlers) return
            val (params, ret) = parseMethodDescriptor(m.descriptor) ?: return
            if (params.isNotEmpty() || ret == "void") return
            val clsMethods = RuntimeDependencies.methods(binary, cls).orEmpty()
            if (clsMethods.none { fluentCheckedSetterMember(cls, it) != null }) return
            val ins = m.instructions
            // Match `aload_0; getfield fnField; aload_0; getfield argField; invokeinterface/invokevirtual ...` at start.
            if (ins.size < 12) return
            if (ins[0].opcode != 42 || ins[1].opcode != 180 || ins[2].opcode != 42 || ins[3].opcode != 180 ||
                ins[4].opcode !in setOf(182, 185)
            ) return
            val fnField = ins[1].member ?: return
            val argField = ins[3].member ?: return
            val newIdx = ins.indexOfFirst { it.opcode == 187 }
            val invIdx = ins.indexOfLast { it.opcode == 183 && it.member?.name == "<init>" }
            if (newIdx < 5 || invIdx <= newIdx) return
            val productCls = ins[invIdx].member?.owner ?: return
            val productDesc = ins[invIdx].member?.descriptor ?: return
            val chain = hubs.superChain(cls)
            val ctorThisFields = ArrayList<PlatformBytecode.Member>()
            for (i in (newIdx + 2) until invIdx) {
                if (ins[i].opcode == 180 && ins[i - 1].opcode == 42) {
                    val fm = ins[i].member ?: continue
                    if (fm.owner in chain && storageWidth(fm.descriptor) == 4) ctorThisFields.add(fm)
                }
            }
            if (ctorThisFields.size != 2) return
            val strField = ctorThisFields[0]
            val colField = ctorThisFields[1]
            if (strField.descriptor != "Ljava/lang/String;" || argField.descriptor != "Ljava/lang/String;") return
            // Verify `productCls.<init>` checks `"".equals(param0)` in JAR bytecode.
            val productCtor = RuntimeDependencies.methods(binary, productCls).orEmpty()
                .singleOrNull { it.name == "<init>" && it.descriptor == productDesc } ?: return
            val checksEmptyOnP0 = productCtor.instructions.withIndex().any { (idx, ci) ->
                ci.opcode == 182 && ci.member?.let { it.owner == "java.lang.String" && it.name == "equals" } == true &&
                    idx >= 2 && productCtor.instructions[idx - 1].let { it.opcode == 43 || (it.opcode == 25 && it.local == 1) } &&
                    productCtor.instructions[idx - 2].opcode in setOf(18, 19)
            }
            if (!checksEmptyOnP0) return
            val mapping = binary.svmMapping()
            val flow = NativeStaticInitialization.graph(binary, addr, true) ?: return
            val ssa = try { SsaBuilder(flow, TargetAbi.of(binary)) { mapping.getMethodName(it) }.build() } catch (_: Throwable) { return }
            val roots = ExpressionRoots()
            val rdi = Expr.Entry(TargetAbi.current().intArg(0), 8)
            val entryBlk = ssa.effectiveEntryBlock() ?: return
            // Collect all 4-byte loads from `rdi + off` across blocks in order.
            val loadValByOff = LinkedHashMap<Long, MutableList<SsaValue>>()
            var firstEntryOff: Long? = null
            for (blk in ssa.blocks.values) {
                for (st in blk.stmts) {
                    val v = (st as? Stmt.Assign)?.value ?: continue
                    val load = peelLoad(v.def ?: continue, 4, roots) ?: continue
                    val (base, off) = addConst(load.address, roots)
                    if (roots.resolve(base) == rdi && off >= 4L) {
                        if (blk.start == entryBlk.start && firstEntryOff == null) firstEntryOff = off
                        loadValByOff.getOrPut(off) { ArrayList() }.add(v)
                    }
                }
            }
            if (loadValByOff.size != 4 || firstEntryOff == null) return
            val fnOff = firstEntryOff
            // Identify `strField` offset: the offset whose loaded value is compared against heap constant `""`.
            val strCandidates = LinkedHashSet<Long>()
            for (blk in ssa.blocks.values) {
                for (st in blk.stmts) {
                    val def = (st as? Stmt.Assign)?.value?.def ?: continue
                    val fl = roots.resolve(def) as? Expr.Flags ?: continue
                    if (fl.kind != FlagKind.CMP) continue
                    for ((lhs, rhs) in listOf(fl.a to fl.b, fl.b to fl.a)) {
                        val c = (roots.resolve(rhs) as? Expr.Const)?.value ?: continue
                        if (c <= 0L) continue
                        val heapStr = try {
                            (binary.getInstanceFromHeap((c and 0xFFFF_FFFFL) shl 3)?.value as? io.vlinx.image.analyzer.ir0.analysis.data.instance.StringInstanceInfo)?.value
                        } catch (_: Throwable) { null }
                        if (heapStr == "") {
                            val ld = peelLoad(lhs, 4, roots)
                            if (ld != null) {
                                val (b, off) = addConst(ld.address, roots)
                                if (roots.resolve(b) == rdi && off in loadValByOff) strCandidates.add(off)
                            }
                        }
                    }
                }
            }
            val strOff = strCandidates.singleOrNull() ?: return
            // Identify `colField` offset: passed (decompressed) as `rdi` to a direct helper call (e.g. `User.sortAuthorities`).
            val colCandidates = LinkedHashSet<Long>()
            for (blk in ssa.blocks.values) {
                for (st in blk.stmts) {
                    if (st !is Stmt.Call) continue
                    val targetCls = st.site.target?.let(mapping::getMethodInfo)?.className ?: continue
                    if (targetCls != productCls) continue
                    val arg0 = st.site.env[TargetAbi.current().intArg(0)] ?: continue
                    val rArg0 = roots.resolve(arg0)
                    // Unwrap `r14 + ext(load4[rdi + off]) * 8`
                    if (rArg0 is Expr.Binary && rArg0.op == BinOp.ADD) {
                        val scaled = when {
                            roots.resolve(rArg0.a) == Expr.Entry(TargetAbi.current().heapBaseLoc, 8) -> roots.resolve(rArg0.b)
                            roots.resolve(rArg0.b) == Expr.Entry(TargetAbi.current().heapBaseLoc, 8) -> roots.resolve(rArg0.a)
                            else -> null
                        }
                        if (scaled is Expr.Binary && (scaled.op == BinOp.MUL || scaled.op == BinOp.SHL)) {
                            val ld = peelLoad(scaled.a, 4, roots)
                            if (ld != null) {
                                val (b, off) = addConst(ld.address, roots)
                                if (roots.resolve(b) == rdi && off in loadValByOff) colCandidates.add(off)
                            }
                        }
                    }
                }
            }
            val colOff = colCandidates.singleOrNull() ?: return
            val remaining = loadValByOff.keys - setOf(fnOff, strOff, colOff)
            val argOff = remaining.singleOrNull() ?: return
            record(fnOff, FieldLayout(fnField.owner, fnField.name, fnField.descriptor, 4))
            record(strOff, FieldLayout(strField.owner, strField.name, strField.descriptor, 4))
            record(colOff, FieldLayout(colField.owner, colField.name, colField.descriptor, 4))
            record(argOff, FieldLayout(argField.owner, argField.name, argField.descriptor, 4))
        }

        private fun proveSingleThisGetfieldMethod(
            binary: BinaryFile,
            cls: String,
            m: PlatformBytecode.Method,
            addr: Long,
            hubs: Hubs,
            record: (Long, FieldLayout) -> Unit
        ) {
            if ((m.access and 0x0428) != 0 || m.hasExceptionHandlers) return
            val ins = m.instructions
            if (ins.isEmpty() || ins.size > 120) return
            val chain = hubs.superChain(cls).toSet()
            val thisFields = LinkedHashSet<PlatformBytecode.Member>()
            val clsMethods by lazy { RuntimeDependencies.methods(binary, cls).orEmpty() }
            for (i in ins.indices) {
                val cur = ins[i]
                if (cur.opcode == 180) {
                    val mem = cur.member ?: return
                    if (i > 0 && ins[i - 1].opcode == 42 && mem.owner in chain) {
                        thisFields.add(mem)
                    }
                } else if (cur.opcode in setOf(182, 183) && cur.member?.owner in chain) {
                    val cm = cur.member!!
                    if (cm.name == "<init>") continue
                    // Only allow calling helper methods on `cls` whose bytecode has zero `getfield` instructions.
                    val target = clsMethods.singleOrNull { it.name == cm.name && it.descriptor == cm.descriptor } ?: return
                    if (target.instructions.any { it.opcode == 180 }) return
                }
            }
            val soleField = thisFields.singleOrNull() ?: return
            val w = storageWidth(soleField.descriptor) ?: return
            val objSize = hubs.instanceSize(cls)?.toLong() ?: 4096L
            val mapping = binary.svmMapping()
            val nextAddr = mapping.getNextMethodAddr(addr)
            if (nextAddr > addr && (nextAddr - addr) > 4096L) return
            val flow = NativeStaticInitialization.graph(binary, addr, true) ?: return
            val ssa = try { SsaBuilder(flow, TargetAbi.of(binary)) { mapping.getMethodName(it) }.build() } catch (_: Throwable) { return }
            val roots = ExpressionRoots()
            val rdiOffsets = HashSet<Long>()
            fun visit(e: Expr?) {
                if (e == null) return
                SsaBuilder.rewrite(e) { n ->
                    if (n is Expr.Load && n.width == w) {
                        val (base, off) = addConst(n.address, roots)
                        if (sameEntryRdi(base, roots, TargetAbi.of(binary)) && off >= 4L && off + w <= objSize) {
                            rdiOffsets.add(off)
                        }
                    }
                    null
                }
            }
            for (b in ssa.blocks.values) {
                for (st in b.stmts) when (st) {
                    is Stmt.Assign -> visit(st.value.def)
                    is Stmt.Store -> { visit(st.target); visit(st.value) }
                    is Stmt.Branch -> visit(st.cond)
                    is Stmt.Call -> st.site.env.values.forEach(::visit)
                    is Stmt.Return -> st.env.values.forEach(::visit)
                    else -> Unit
                }
            }
            val soleOff = rdiOffsets.singleOrNull() ?: return
            record(soleOff, FieldLayout(soleField.owner, soleField.name, soleField.descriptor, w))
        }

        /**
         * Proves instance field offsets on [cls] when compiled method [m] (or a private no-arg helper
         * `this.helper()` called by [m]) allocates `new Target(this.f0, ..., this.fk)` where every
         * `Target` constructor parameter's field offset is already proved in [uniquePrelimOffsets],
         * and native SSA copies `load[entry(rdi) + srcOff_i]` into `store[targetAlloc + dstOff_i]`.
         */
        private fun proveDelegatedObjectConstructionCopies(
            binary: BinaryFile,
            cls: String,
            m: PlatformBytecode.Method,
            addr: Long,
            uniquePrelimOffsets: Map<Pair<String, String>, Long>,
            hubs: Hubs,
            record: (Long, FieldLayout) -> Unit,
            ensureClass: (String) -> Unit = {},
            lookupOffset: (String, String) -> Long? = { o, n -> uniquePrelimOffsets[o to n] }
        ) {
            if ((m.access and 0x0428) != 0 || m.hasExceptionHandlers) return
            val clsMethods = RuntimeDependencies.methods(binary, cls).orEmpty()
            val candidateBodies = ArrayList<PlatformBytecode.Method>()
            candidateBodies.add(m)
            for (ins in m.instructions) {
                if (ins.opcode in setOf(182, 183) && ins.member?.owner == cls && ins.member.name != "<init>") {
                    clsMethods.singleOrNull { it.name == ins.member.name && it.descriptor == ins.member.descriptor && !it.hasExceptionHandlers }
                        ?.let(candidateBodies::add)
                }
            }
            data class CopySpec(val targetCls: String, val dstOffToSrcField: Map<Long, PlatformBytecode.Member>)
            val specs = ArrayList<CopySpec>()
            val chain = hubs.superChain(cls).toSet()
            for (body in candidateBodies) {
                val ins = body.instructions
                for (i in ins.indices) {
                    if (ins[i].opcode != 187 || i + 2 >= ins.size || ins[i + 1].opcode != 89) continue
                    // Scan consecutive `aload_0; getfield f` pairs followed by `invokespecial Target.<init>`
                    val srcFields = ArrayList<PlatformBytecode.Member>()
                    var j = i + 2
                    while (j + 1 < ins.size && ins[j].opcode == 42 && ins[j + 1].opcode == 180) {
                        val fm = ins[j + 1].member ?: break
                        if (fm.owner !in chain) break
                        srcFields.add(fm)
                        j += 2
                    }
                    if (srcFields.size < 2 || j >= ins.size || ins[j].opcode != 183) continue
                    val ctorMem = ins[j].member ?: continue
                    if (ctorMem.name != "<init>") continue
                    val targetCls = ctorMem.owner
                    ensureClass(targetCls)
                    val targetCtor = RuntimeDependencies.methods(binary, targetCls).orEmpty()
                        .singleOrNull { it.name == "<init>" && it.descriptor == ctorMem.descriptor } ?: continue
                    val dstPutfields = traceCtorPutfields(binary, targetCls, targetCtor) ?: continue
                    if (dstPutfields.size != srcFields.size) continue
                    val dstOffToSrc = LinkedHashMap<Long, PlatformBytecode.Member>()
                    var allProved = true
                    for (pi in srcFields.indices) {
                        val dstMem = dstPutfields[pi]
                        if (dstMem == null) { allProved = false; break }
                        val dstOff = lookupOffset(dstMem.owner, dstMem.name)
                        if (dstOff == null) { allProved = false; break }
                        if (storageWidth(dstMem.descriptor) != storageWidth(srcFields[pi].descriptor)) { allProved = false; break }
                        if (dstOffToSrc.put(dstOff, srcFields[pi]) != null) { allProved = false; break }
                    }
                    if (allProved && dstOffToSrc.size == srcFields.size) {
                        specs.add(CopySpec(targetCls, dstOffToSrc))
                    }
                }
            }
            if (specs.isEmpty()) return
            val mapping = binary.svmMapping()
            val nextAddr = mapping.getNextMethodAddr(addr)
            if (nextAddr > addr && (nextAddr - addr) > 4096L) return
            val flow = NativeStaticInitialization.graph(binary, addr, true) ?: return
            val ssa = try { SsaBuilder(flow, TargetAbi.of(binary)) { mapping.getMethodName(it) }.build() } catch (_: Throwable) { return }
            val roots = ExpressionRoots()
            val objSize = hubs.instanceSize(cls)?.toLong() ?: 4096L

            fun unwrapVal(e0: Expr): Expr {
                var e = roots.resolve(e0)
                while (true) {
                    e = when (e) {
                        is Expr.Trunc -> roots.resolve(e.a)
                        is Expr.Ext -> roots.resolve(e.a)
                        else -> return e
                    }
                }
            }

            for (spec in specs) {
                val targetHubOff = hubs.hub(spec.targetCls)?.offset ?: continue
                val expectedHubTag = (targetHubOff shl 2) and 0xFFFF_FFFFL
                // Identify base expressions initialized with Target's hub tag at offset 0 (TLAB alloc)
                // or returned by slowPathNewInstance(Target).
                val targetBases = LinkedHashSet<Expr>()
                for (b in ssa.blocks.values) {
                    for (st in b.stmts) {
                        if (st is Stmt.Store && st.width == 4) {
                            val (base, off) = addConst(st.target, roots)
                            if (off == 0L) {
                                // Hub tag expression: `((r14 + targetHubOff) - r14) << 2` or constant `expectedHubTag`.
                                val v = unwrapVal(st.value)
                                val tag = when {
                                    v is Expr.Const -> v.value and 0xFFFF_FFFFL
                                    v is Expr.Binary && v.op == BinOp.SHL && (roots.resolve(v.b) as? Expr.Const)?.value == 2L -> {
                                        val inner = roots.resolve(v.a)
                                        if (inner is Expr.Binary && inner.op == BinOp.SUB &&
                                            roots.resolve(inner.b) == Expr.Entry(TargetAbi.current().heapBaseLoc, 8)
                                        ) {
                                            val (hb, hoff) = addConst(inner.a, roots)
                                            if (hb == Expr.Entry(TargetAbi.current().heapBaseLoc, 8)) (hoff shl 2) and 0xFFFF_FFFFL else null
                                        } else null
                                    }
                                    else -> null
                                }
                                if (tag == expectedHubTag) targetBases.add(roots.resolve(base))
                            }
                        }
                    }
                }
                // Expand `targetBases` through TLAB/slow-path merge Phis (e.g. `v53 = phi(v175_tlab, v_slowpath)`).
                var grew = true
                while (grew) {
                    grew = false
                    for (b in ssa.blocks.values) {
                        for (p in b.phis) {
                            val u = Expr.Use(p)
                            if (u in targetBases) continue
                            val ins = p.phiInputs?.values ?: continue
                            if (ins.any { roots.resolve(it) in targetBases }) {
                                targetBases.add(u)
                                grew = true
                            }
                        }
                    }
                }
                for (dstBase in targetBases) {
                    val matchedSrcOffsets = LinkedHashMap<PlatformBytecode.Member, MutableSet<Long>>()
                    for (b in ssa.blocks.values) {
                        for (st in b.stmts) {
                            if (st !is Stmt.Store) continue
                            val (sb, soff) = addConst(st.target, roots)
                            if (roots.resolve(sb) != dstBase) continue
                            val srcField = spec.dstOffToSrcField[soff] ?: continue
                            val w = storageWidth(srcField.descriptor) ?: continue
                            if (st.width != w) continue
                            val ld = unwrapVal(st.value) as? Expr.Load ?: continue
                            if (ld.width != w) continue
                            val (lb, loff) = addConst(ld.address, roots)
                            if (sameEntryRdi(lb, roots, TargetAbi.of(binary)) && loff >= 4L && loff + w <= objSize) {
                                matchedSrcOffsets.getOrPut(srcField) { HashSet() }.add(loff)
                            }
                        }
                    }
                    if (matchedSrcOffsets.size == spec.dstOffToSrcField.size &&
                        matchedSrcOffsets.values.all { it.size == 1 } &&
                        matchedSrcOffsets.values.map { it.single() }.distinct().size == matchedSrcOffsets.size
                    ) {
                        for ((srcField, offs) in matchedSrcOffsets) {
                            val w = storageWidth(srcField.descriptor) ?: continue
                            record(offs.single(), FieldLayout(srcField.owner, srcField.name, srcField.descriptor, w))
                        }
                    }
                }
            }
        }

        private fun proveInlinedStaticFactoryCallers(
            binary: BinaryFile,
            cls: String,
            methodsByClass: Map<String, List<io.vlinx.image.analyzer.meta.svm.SVMMethodMapping.MethodInfo>>,
            hubs: Hubs,
            alreadyCollected: Set<Pair<String, String>>,
            record: (Long, FieldLayout) -> Unit
        ) {
            val bcMethods = RuntimeDependencies.methods(binary, cls) ?: return
            val chain = hubs.superChain(cls).toSet()
            // Collect static factory methods on `cls` that directly forward factory parameter `fi` into a constructor `putfield`.
            val factoryParamToField = LinkedHashMap<Pair<String, String>, Map<Int, PlatformBytecode.Member>>()
            for (fm in bcMethods) {
                if ((fm.access and 0x0008) == 0 || fm.hasExceptionHandlers) continue
                val (fParams, fRet) = parseMethodDescriptor(fm.descriptor) ?: continue
                if (fRet != cls || fParams.isEmpty()) continue
                val stack = ArrayList<BytecodeStackVal>()
                var ok = true
                for (cur in fm.instructions) {
                    when (cur.opcode) {
                        1 -> stack.add(BytecodeStackVal.Other)
                        in 2..15, 16, 17, 18, 19, 20 -> stack.add(BytecodeStackVal.Other)
                        in 21..25, in 26..29, in 30..33, in 34..37, in 38..41, in 42..45 -> {
                            val p = isParamLoad(cur, fParams, isStatic = true)
                            stack.add(if (p != null) BytecodeStackVal.Param(p) else BytecodeStackVal.Other)
                        }
                        89 -> {
                            val topVal = stack.lastOrNull()
                            if (topVal == null) { ok = false; break }
                            stack.add(topVal)
                        }
                        187 -> stack.add(BytecodeStackVal.UninitAlloc(0))
                        183 -> {
                            val mem = cur.member
                            if (mem == null) { ok = false; break }
                            val desc = parseMethodDescriptor(mem.descriptor)
                            if (desc == null) { ok = false; break }
                            val (cp, _) = desc
                            if (mem.name != "<init>" || stack.size < cp.size + 1) { ok = false; break }
                            val cArgs = (0 until cp.size).map { stack.removeAt(stack.lastIndex) }.asReversed()
                            val recv = stack.removeAt(stack.lastIndex)
                            if (recv is BytecodeStackVal.UninitAlloc) {
                                val constructed = BytecodeStackVal.ConstructedAlloc(mem.owner, mem.descriptor, cArgs)
                                if (stack.lastOrNull() == recv) stack[stack.lastIndex] = constructed else stack.add(constructed)
                            }
                        }
                        184, 186 -> {
                            val mem = cur.member
                            if (mem == null) { ok = false; break }
                            val desc = parseMethodDescriptor(mem.descriptor)
                            if (desc == null) { ok = false; break }
                            val (cp, cret) = desc
                            if (stack.size < cp.size) { ok = false; break }
                            repeat(cp.size) { stack.removeAt(stack.lastIndex) }
                            if (cret != "void") stack.add(BytecodeStackVal.Other)
                        }
                        176 -> break
                        else -> { ok = false; break }
                    }
                }
                if (!ok) continue
                val top = stack.lastOrNull() as? BytecodeStackVal.ConstructedAlloc ?: continue
                if (top.cls != cls) continue
                val ctor = bcMethods.singleOrNull { it.name == "<init>" && it.descriptor == top.ctorDesc } ?: continue
                val putfields = traceCtorPutfields(binary, cls, ctor) ?: continue
                val map = LinkedHashMap<Int, PlatformBytecode.Member>()
                for ((ci, arg) in top.args.withIndex()) {
                    val pIdx = (arg as? BytecodeStackVal.Param)?.index ?: continue
                    val fieldMem = putfields[ci] ?: continue
                    if (fieldMem.owner !in chain) continue
                    if ((fieldMem.owner to fieldMem.name) in alreadyCollected) continue
                    map[pIdx] = fieldMem
                }
                if (map.isNotEmpty()) factoryParamToField[fm.name to fm.descriptor] = map
            }
            if (factoryParamToField.isEmpty()) return

            val pkg = cls.substringBeforeLast('.', "")
            val abi = TargetAbi.of(binary)
            val mapping = binary.svmMapping()
            for (callerCls in RuntimeDependencies.classesInPackage(binary, pkg)) {
                val callerInfos = methodsByClass[callerCls].orEmpty()
                if (callerInfos.isEmpty()) continue
                val callerMethods = RuntimeDependencies.methods(binary, callerCls).orEmpty()
                for (callerInfo in callerInfos) {
                    val callerCandidates = callerMethods.filter { it.name == callerInfo.methodName && !it.hasExceptionHandlers }
                    val callerM = callerCandidates.singleOrNull() ?: continue
                    val (cParams, cRet) = parseMethodDescriptor(callerM.descriptor) ?: continue
                    val isStaticCaller = (callerM.access and 0x0008) != 0
                    // Quick check: does callerM invoke any of the target static factories?
                    val invIdx = callerM.instructions.indexOfFirst { ins ->
                        ins.opcode == 184 && ins.member != null && ins.member.owner == cls &&
                            (ins.member.name to ins.member.descriptor) in factoryParamToField
                    }
                    if (invIdx < 0) continue
                    val invMem = callerM.instructions[invIdx].member!!
                    val fMap = factoryParamToField[invMem.name to invMem.descriptor] ?: continue
                    val (fParams, _) = parseMethodDescriptor(invMem.descriptor) ?: continue
                    // Verify caller pushes each argument cleanly right before the invokestatic call.
                    val startIdx = invIdx - fParams.size
                    if (startIdx < 0) continue
                    val callerArgSlots = ArrayList<Int?>(fParams.size)
                    for (k in 0 until fParams.size) {
                        val ins = callerM.instructions[startIdx + k]
                        val slot = when (ins.opcode) {
                            42 -> if (!isStaticCaller) 0 else isParamLoad(ins, cParams, isStatic = true)
                            in 21..25, in 26..29, in 30..33, in 34..37, in 38..41, in 43..45 -> {
                                val p = isParamLoad(ins, cParams, isStatic = isStaticCaller)
                                if (p != null) (if (isStaticCaller) p else p + 1) else null
                            }
                            else -> null
                        }
                        callerArgSlots.add(slot)
                    }
                    val slotCounts = callerArgSlots.filterNotNull().groupingBy { it }.eachCount()
                    val callerParamToField = LinkedHashMap<Int, PlatformBytecode.Member>()
                    for ((fi, fieldMem) in fMap) {
                        val cSlot = callerArgSlots.getOrNull(fi) ?: continue
                        if (slotCounts[cSlot] == 1) callerParamToField[cSlot] = fieldMem
                    }
                    if (callerParamToField.isEmpty()) continue

                    val nextAddr = mapping.getNextMethodAddr(callerInfo.address)
                    if (nextAddr > callerInfo.address && (nextAddr - callerInfo.address) > 4096L) continue
                    val flow = NativeStaticInitialization.graph(binary, callerInfo.address, true) ?: continue
                    val ssa = try { SsaBuilder(flow, abi) { mapping.getMethodName(it) }.build() } catch (_: Throwable) { continue }
                    val roots = ExpressionRoots()
                    val matcher = findAllocMatcher(ssa, binary, cls, hubs, roots) ?: continue
                    val callerParamLocs = CoreSignature(callerCls, callerM.name, cParams, cRet, isStatic = isStaticCaller, isPublic = true)
                        .locations(abi).map { it.first }
                    val matchedOffs = LinkedHashMap<PlatformBytecode.Member, MutableSet<Long>>()
                    for (b in ssa.blocks.values) {
                        for (st in b.stmts) {
                            if (st !is Stmt.Store) continue
                            val off = matcher.storeFieldOffset(st.target) ?: continue
                            val srcLoc = entryCompressedSource(st.value, st.width, roots) ?: continue
                            val cSlot = callerParamLocs.indexOf(srcLoc)
                            if (cSlot < 0) continue
                            val fieldMem = callerParamToField[cSlot] ?: continue
                            val w = storageWidth(fieldMem.descriptor) ?: continue
                            if (st.width == w) matchedOffs.getOrPut(fieldMem) { LinkedHashSet() }.add(off)
                        }
                    }
                    for ((fieldMem, offs) in matchedOffs) {
                        val off = offs.singleOrNull() ?: continue
                        val w = storageWidth(fieldMem.descriptor) ?: continue
                        record(off, FieldLayout(fieldMem.owner, fieldMem.name, fieldMem.descriptor, w))
                    }
                }
            }
        }

        private fun proveStaticFactoryLayouts(
            binary: BinaryFile,
            cls: String,
            m: PlatformBytecode.Method,
            addr: Long,
            ctorLayouts: MutableMap<String, ConstructorLayout>,
            record: (Long, FieldLayout) -> Unit
        ) {
            if ((m.access and 0x0008) == 0 || m.hasExceptionHandlers) return
            val (params, ret) = parseMethodDescriptor(m.descriptor) ?: return
            if (ret != cls) return
            val stack = ArrayList<BytecodeStackVal>()
            val ins = m.instructions
            var idx = 0
            while (idx < ins.size) {
                val cur = ins[idx]
                when (cur.opcode) {
                    1 -> { stack.add(BytecodeStackVal.Other); idx++ }
                    in 2..15, 16, 17, 18, 19, 20 -> { stack.add(BytecodeStackVal.Other); idx++ }
                    in 21..25, in 26..29, in 30..33, in 34..37, in 38..41, in 42..45 -> {
                        val p = isParamLoad(cur, params, isStatic = true)
                        stack.add(if (p != null) BytecodeStackVal.Param(p) else BytecodeStackVal.Other)
                        idx++
                    }
                    89 -> { stack.add(stack.lastOrNull() ?: return); idx++ }
                    187 -> { stack.add(BytecodeStackVal.UninitAlloc(idx)); idx++ }
                    183 -> {
                        val mem = cur.member ?: return
                        val (cp, _) = parseMethodDescriptor(mem.descriptor) ?: return
                        if (mem.name != "<init>" || stack.size < cp.size + 1) return
                        val cArgs = (0 until cp.size).map { stack.removeAt(stack.lastIndex) }.asReversed()
                        val recv = stack.removeAt(stack.lastIndex)
                        if (recv is BytecodeStackVal.UninitAlloc) {
                            val constructed = BytecodeStackVal.ConstructedAlloc(mem.owner, mem.descriptor, cArgs)
                            // If `new; dup` preceded `invokespecial`, replace the duplicated `UninitAlloc` slot underneath.
                            if (stack.lastOrNull() == recv) stack[stack.lastIndex] = constructed
                            else stack.add(constructed)
                        }
                        idx++
                    }
                    184, 186 -> {
                        val mem = cur.member ?: return
                        val (cp, cret) = parseMethodDescriptor(mem.descriptor) ?: return
                        if (stack.size < cp.size) return
                        val sArgs = (0 until cp.size).map { stack.removeAt(stack.lastIndex) }.asReversed()
                        var pushed: BytecodeStackVal? = null
                        if (cur.opcode == 184 && mem.owner == cls && cret == cls) {
                            val delM = RuntimeDependencies.methods(binary, cls).orEmpty().firstOrNull {
                                it.name == mem.name && it.descriptor == mem.descriptor && (it.access and 0x0008) != 0 && !it.hasExceptionHandlers
                            }
                            if (delM != null && delM.instructions.size == cp.size + 4 &&
                                delM.instructions[0].opcode == 187 && delM.instructions[1].opcode == 89 &&
                                delM.instructions[2 + cp.size].opcode == 183 &&
                                delM.instructions[2 + cp.size].member?.let { it.owner == cls && it.name == "<init>" } == true &&
                                delM.instructions[3 + cp.size].opcode == 176
                            ) {
                                val mappedArgs = (0 until cp.size).map { pi ->
                                    val lp = isParamLoad(delM.instructions[2 + pi], cp, isStatic = true)
                                    if (lp != null && lp in sArgs.indices) sArgs[lp] else BytecodeStackVal.Other
                                }
                                pushed = BytecodeStackVal.ConstructedAlloc(cls, delM.instructions[2 + cp.size].member!!.descriptor, mappedArgs)
                            }
                        }
                        if (pushed != null) stack.add(pushed)
                        else if (cret != "void") stack.add(BytecodeStackVal.Other)
                        idx++
                    }
                    176 -> break
                    else -> return
                }
            }
            val top = stack.lastOrNull() as? BytecodeStackVal.ConstructedAlloc ?: return
            if (top.cls != cls) return

            val hubs = Hubs.of(binary)
            val paramLocs = CoreSignature(cls, m.name, params, ret, isStatic = true, isPublic = true).locations(TargetAbi.of(binary)).map { it.first }
            val flow = NativeStaticInitialization.graph(binary, addr, true) ?: return
            val ssa = try { SsaBuilder(flow, TargetAbi.of(binary)) { binary.svmMapping().getMethodName(it) }.build() } catch (_: Throwable) { return }
            val roots = ExpressionRoots()

            val outerMethods = RuntimeDependencies.methods(binary, cls).orEmpty()
            val outerCtor = outerMethods.singleOrNull { it.name == "<init>" && it.descriptor == top.ctorDesc } ?: return
            val outerPutfields = traceCtorPutfields(binary, cls, outerCtor) ?: return
            val outerMatcher = findAllocMatcher(ssa, binary, cls, hubs, roots) ?: return

            fun compressedRefMatcher(valExpr: Expr, targetMatcher: (Expr) -> Boolean): Boolean {
                var cur = roots.resolve(valExpr)
                if (cur is Expr.Trunc && cur.width == 4) cur = roots.resolve(cur.a)
                if (cur is Expr.Binary && cur.op == BinOp.SHR && (roots.resolve(cur.b) as? Expr.Const)?.value == 3L) {
                    val sub = roots.resolve(cur.a) as? Expr.Binary ?: return false
                    if (sub.op == BinOp.SUB && roots.resolve(sub.b) == Expr.Entry(TargetAbi.current().heapBaseLoc, 8)) {
                        return targetMatcher(sub.a)
                    }
                }
                return false
            }

            fun recordCtorForAlloc(
                targetCls: String,
                ctorDesc: String,
                ctorArgs: List<BytecodeStackVal>,
                putfields: Map<Int, PlatformBytecode.Member>,
                matcher: AllocMatcher,
                nestedMatchers: Map<Int, Pair<String, (Expr) -> Boolean>>
            ) {
                val chain = hubs.superChain(targetCls)
                val pOffsets = HashMap<Int, Long>()
                val pFields = HashMap<Int, FieldLayout>()
                for (b in ssa.blocks.values) {
                    for (st in b.stmts) {
                        if (st !is Stmt.Store) continue
                        val off = matcher.storeFieldOffset(st.target) ?: continue
                        val entryLoc = entryCompressedSource(st.value, st.width, roots)
                        if (entryLoc != null) {
                            val pIdx = paramLocs.indexOfFirst { it == entryLoc }
                            if (pIdx >= 0) {
                                for ((ci, cArg) in ctorArgs.withIndex()) {
                                    if (cArg == BytecodeStackVal.Param(pIdx)) {
                                        val mem = putfields[ci] ?: continue
                                        val w = storageWidth(mem.descriptor) ?: continue
                                        if (st.width == w && mem.owner in chain) {
                                            val fl = FieldLayout(mem.owner, mem.name, mem.descriptor, w)
                                            record(off, fl)
                                            pOffsets[ci] = off
                                            pFields[ci] = fl
                                        }
                                    }
                                }
                            }
                        }
                        if (st.width == 4) {
                            for ((ci, np) in nestedMatchers) {
                                if (compressedRefMatcher(st.value, np.second)) {
                                    val mem = putfields[ci] ?: continue
                                    val w = storageWidth(mem.descriptor) ?: continue
                                    if (w == 4 && mem.owner == targetCls) {
                                        record(off, FieldLayout(targetCls, mem.name, mem.descriptor, 4))
                                        pOffsets[ci] = off
                                        pFields[ci] = FieldLayout(targetCls, mem.name, mem.descriptor, 4)
                                    }
                                }
                            }
                        }
                    }
                }
                if (pOffsets.isNotEmpty() && "$targetCls.$ctorDesc" !in ctorLayouts) {
                    val targetCtor = RuntimeDependencies.methods(binary, targetCls).orEmpty()
                        .firstOrNull { it.name == "<init>" && it.descriptor == ctorDesc }
                    ctorLayouts["$targetCls.$ctorDesc"] = ConstructorLayout(
                        targetCls, ctorDesc, matcher.size, pOffsets, pFields, emptySet(),
                        targetCtor?.let { detectSuperLogInterface(binary, targetCls, it) }
                    )
                }
            }

            val nestedMatchers = HashMap<Int, Pair<String, (Expr) -> Boolean>>()
            for ((ci, cArg) in top.args.withIndex()) {
                if (cArg is BytecodeStackVal.ConstructedAlloc) {
                    val innerMethods = RuntimeDependencies.methods(binary, cArg.cls).orEmpty()
                    val innerCtor = innerMethods.singleOrNull { it.name == "<init>" && it.descriptor == cArg.ctorDesc } ?: continue
                    val innerPutfields = traceCtorPutfields(binary, cArg.cls, innerCtor) ?: continue
                    val innerMatcher = findAllocMatcher(ssa, binary, cArg.cls, hubs, roots) ?: continue
                    recordCtorForAlloc(cArg.cls, cArg.ctorDesc, cArg.args, innerPutfields, innerMatcher, emptyMap())
                    nestedMatchers[ci] = cArg.cls to innerMatcher.isObject
                }
            }
            recordCtorForAlloc(cls, top.ctorDesc, top.args, outerPutfields, outerMatcher, nestedMatchers)
        }

        private fun deriveConstructorLayoutsFromFields(
            binary: BinaryFile,
            depClasses: Set<String>,
            validFieldOffsets: Map<Pair<String, String>, Set<Long>>,
            cleanByOffset: Map<Pair<String, Long>, FieldLayout>,
            ctorLayouts: MutableMap<String, ConstructorLayout>
        ) {
            val hubs = Hubs.of(binary)
            for (cls in depClasses) {
                val size = hubs.instanceSize(cls) ?: continue
                for (ctor in RuntimeDependencies.methods(binary, cls).orEmpty()) {
                    if (ctor.name != "<init>") continue
                    val key = "$cls.${ctor.descriptor}"
                    if (key in ctorLayouts) continue
                    val putfields = traceCtorPutfields(binary, cls, ctor) ?: continue
                    val pOffsets = HashMap<Int, Long>()
                    val pFields = HashMap<Int, FieldLayout>()
                    for ((ci, mem) in putfields) {
                        val off = validFieldOffsets[mem.owner to mem.name]?.singleOrNull() ?: continue
                        val fieldLayout = cleanByOffset[mem.owner to off] ?: continue
                        pOffsets[ci] = off
                        pFields[ci] = fieldLayout
                    }
                    if (pOffsets.isNotEmpty()) {
                        ctorLayouts[key] = ConstructorLayout(
                            cls, ctor.descriptor, size.toLong(), pOffsets, pFields, emptySet(),
                            detectSuperLogInterface(binary, cls, ctor)
                        )
                    }
                }
            }
        }

        private fun proveFactoryConstructor(
            binary: BinaryFile,
            cls: String,
            bcCtor: PlatformBytecode.Method,
            addr: Long
        ): ConstructorLayout? {
            val (params, _) = parseMethodDescriptor(bcCtor.descriptor) ?: return null
            val putfields = traceCtorPutfields(binary, cls, bcCtor) ?: return null
            val flow = NativeStaticInitialization.graph(binary, addr, true) ?: return null
            val ssa = try { SsaBuilder(flow, TargetAbi.of(binary)) { binary.svmMapping().getMethodName(it) }.build() } catch (_: Throwable) { return null }
            val roots = ExpressionRoots()
            val argRegs = TargetAbi.of(binary).javaIntParamLocs.take(params.size)
            val paramOffsets = HashMap<Int, Long>()
            val paramFields = HashMap<Int, FieldLayout>()
            val hubs = Hubs.of(binary)
            val matcher = findAllocMatcher(ssa, binary, cls, hubs, roots) ?: return null
            val chain = hubs.superChain(cls)

            for (b in ssa.blocks.values) {
                for (st in b.stmts) {
                    if (st is Stmt.Store) {
                        val off = matcher.storeFieldOffset(st.target) ?: continue
                        // Check if stored value encodes entry argument register `argRegs[pi]`
                        val entryReg = entryCompressedSource(st.value, st.width, roots) ?: continue
                        val pIdx = argRegs.indexOfFirst { it == entryReg }
                        if (pIdx < 0) continue
                        val mem = putfields[pIdx] ?: continue
                        val w = storageWidth(mem.descriptor) ?: continue
                        if (st.width != w || mem.owner !in chain) continue
                        paramOffsets[pIdx] = off
                        paramFields[pIdx] = FieldLayout(mem.owner, mem.name, mem.descriptor, w)
                    }
                }
            }
            if (paramOffsets.isEmpty()) return null
            return ConstructorLayout(
                cls, bcCtor.descriptor, matcher.size, paramOffsets, paramFields, emptySet(),
                detectSuperLogInterface(binary, cls, bcCtor)
            )
        }

        private fun proveDirectInitPutfields(
            binary: BinaryFile,
            cls: String,
            bcCtor: PlatformBytecode.Method,
            addr: Long
        ): ConstructorLayout? {
            val (params, _) = parseMethodDescriptor(bcCtor.descriptor) ?: return null
            if (params.isEmpty()) return null
            val putfields = traceCtorPutfields(binary, cls, bcCtor) ?: return null
            val flow = NativeStaticInitialization.graph(binary, addr, true) ?: return null
            val ssa = try { SsaBuilder(flow, TargetAbi.of(binary)) { binary.svmMapping().getMethodName(it) }.build() } catch (_: Throwable) { return null }
            val roots = ExpressionRoots()
            val hubs = Hubs.of(binary)
            val size = hubs.instanceSize(cls)?.toLong() ?: return null
            val chain = hubs.superChain(cls)
            val thisReg = Expr.Entry(TargetAbi.of(binary).intArg(0), 8)
            val argRegs = TargetAbi.of(binary).javaIntParamLocs.drop(1).take(params.size)
            val paramOffsets = HashMap<Int, Long>()
            val paramFields = HashMap<Int, FieldLayout>()

            for (b in ssa.blocks.values) {
                for (st in b.stmts) {
                    if (st !is Stmt.Store) continue
                    val (tb, to) = addConst(st.target, roots)
                    if (roots.resolve(tb) != thisReg || to < 4L || to >= size) continue
                    val entryReg = entryCompressedSource(st.value, st.width, roots) ?: continue
                    val pIdx = argRegs.indexOfFirst { it == entryReg }
                    if (pIdx < 0) continue
                    val mem = putfields[pIdx] ?: continue
                    val w = storageWidth(mem.descriptor) ?: continue
                    if (st.width != w || mem.owner !in chain) continue
                    paramOffsets[pIdx] = to
                    paramFields[pIdx] = FieldLayout(mem.owner, mem.name, mem.descriptor, w)
                }
            }
            if (paramOffsets.isEmpty()) return null
            return ConstructorLayout(
                cls, bcCtor.descriptor, size, paramOffsets, paramFields, emptySet(),
                detectSuperLogInterface(binary, cls, bcCtor)
            )
        }

        private fun factoryHubTagConst(e: Expr, roots: ExpressionRoots, seen: MutableSet<SsaValue> = HashSet()): Long? {
            var cur = roots.resolve(e)
            if (cur is Expr.Trunc && cur.width == 4) cur = roots.resolve(cur.a)
            if (cur is Expr.Const) return cur.value
            if (cur is Expr.Use) {
                if (!seen.add(cur.value)) return null
                if (cur.value.isPhi) {
                    return cur.value.phiInputs?.values?.mapNotNull { factoryHubTagConst(it, roots, HashSet(seen)) }?.distinct()?.singleOrNull()
                }
                return cur.value.def?.let { factoryHubTagConst(it, roots, seen) }
            }
            if (cur is Expr.Binary && cur.op == BinOp.SHL && roots.resolve(cur.b) == Expr.Const(2, 8)) {
                val sub = roots.resolve(cur.a) as? Expr.Binary ?: return null
                val r14 = Expr.Entry(TargetAbi.current().heapBaseLoc, 8)
                if (sub.op == BinOp.SUB && roots.resolve(sub.b) == r14) {
                    fun r14ConstOff(x: Expr, s2: MutableSet<SsaValue> = HashSet()): Long? {
                        val (b2, off2) = addConst(x, roots)
                        if (b2 == r14) return off2
                        val u = roots.resolve(x) as? Expr.Use ?: return null
                        if (!s2.add(u.value)) return null
                        if (u.value.isPhi) {
                            return u.value.phiInputs?.values?.mapNotNull { r14ConstOff(it, HashSet(s2)) }?.distinct()?.singleOrNull()
                        }
                        return u.value.def?.let { r14ConstOff(it, s2) }
                    }
                    r14ConstOff(sub.a)?.let { return it shl 2 }
                }
            }
            return null
        }

        private fun entryCompressedSource(e: Expr, width: Int, roots: ExpressionRoots): Loc? {
            fun resolveEntryLoc(x0: Expr, seen: MutableSet<SsaValue>): Loc? {
                var node = roots.resolve(x0)
                while (true) {
                    node = when (val c = node) {
                        is Expr.Trunc -> roots.resolve(c.a)
                        is Expr.Ext -> roots.resolve(c.a)
                        else -> break
                    }
                }
                return when (val c = node) {
                    is Expr.Entry -> c.loc
                    is Expr.Use -> if (c.value.isPhi && seen.add(c.value)) {
                        val ins = c.value.phiInputs?.values.orEmpty()
                        if (ins.isEmpty()) null
                        else ins.map { resolveEntryLoc(it, HashSet(seen)) ?: return null }.distinct().singleOrNull()
                    } else null
                    else -> null
                }
            }
            val r0 = roots.resolve(e)
            val base = if (r0 is Expr.Trunc && r0.width == width) roots.resolve(r0.a) else r0
            if (base is Expr.Binary && base.op == BinOp.SHR && (roots.resolve(base.b) as? Expr.Const)?.value == 3L) {
                val sub = roots.resolve(base.a) as? Expr.Binary ?: return null
                if (sub.op == BinOp.SUB && roots.resolve(sub.b) == Expr.Entry(TargetAbi.current().heapBaseLoc, 8)) {
                    return resolveEntryLoc(sub.a, HashSet())
                }
            }
            return resolveEntryLoc(base, HashSet())
        }

        private fun extractThisFieldLoad(e: Expr, expectedWidth: Int, roots: ExpressionRoots, abi: TargetAbi = TargetAbi.current()): Long? {
            val load = peelLoad(e, expectedWidth, roots) ?: return null
            val (base, off) = addConst(load.address, roots)
            return if (sameEntryRdi(base, roots, abi) && off >= 4) off else null
        }

        private fun peelLoad(e: Expr, width: Int, roots: ExpressionRoots): Expr.Load? {
            var cur = roots.resolve(e)
            for (_step in 0 until 12) {
                when (val node = cur) {
                    is Expr.Load -> return if (node.width == width) node else null
                    is Expr.Trunc -> cur = roots.resolve(node.a)
                    is Expr.Ext -> cur = roots.resolve(node.a)
                    is Expr.Binary -> {
                        if (node.op == BinOp.ADD && node.width == 8) {
                            val r14 = Expr.Entry(TargetAbi.current().heapBaseLoc, 8)
                            val scaled = when {
                                roots.resolve(node.a) == r14 -> roots.resolve(node.b)
                                roots.resolve(node.b) == r14 -> roots.resolve(node.a)
                                else -> return null
                            } as? Expr.Binary ?: return null
                            if (scaled.op == BinOp.MUL && roots.resolve(scaled.b) == Expr.Const(8, 8)) {
                                cur = roots.resolve(scaled.a)
                            } else return null
                        } else return null
                    }
                    else -> return null
                }
            }
            return null
        }

        private fun addConst(e: Expr, roots: ExpressionRoots): Pair<Expr, Long> =
            flattenAdd(e, roots, preserveRawLeaf = false)

        private fun addConstRaw(e: Expr, roots: ExpressionRoots): Pair<Expr, Long> =
            flattenAdd(e, roots, preserveRawLeaf = true)

        private fun flattenAdd(e: Expr, roots: ExpressionRoots, preserveRawLeaf: Boolean): Pair<Expr, Long> {
            val nonConst = ArrayList<Expr>()
            var off = 0L
            fun walk(x: Expr) {
                val rx = roots.resolve(x)
                if (rx is Expr.Binary && rx.op == BinOp.ADD && rx.width == 8) {
                    walk(rx.a); walk(rx.b)
                } else if (rx is Expr.Const) {
                    off += rx.value
                } else {
                    nonConst.add(if (preserveRawLeaf) x else rx)
                }
            }
            walk(e)
            if (nonConst.isEmpty()) return Expr.Const(0, 8) to off
            var combined = nonConst[0]
            for (i in 1 until nonConst.size) combined = Expr.Binary(BinOp.ADD, combined, nonConst[i], 8)
            return combined to off
        }

        private fun findNewClassName(ins: List<PlatformBytecode.Instruction>, newIdx: Int): String? {
            val dupPos = newIdx + 1
            var depth = 0
            for (j in dupPos + 1 until ins.size) {
                val insn = ins[j]
                if (insn.opcode == 183 && insn.member?.name == "<init>" && depth == 0) return insn.member.owner
                if (insn.opcode == 187) depth++
                else if (insn.opcode == 183 && insn.member?.name == "<init>" && depth > 0) depth--
            }
            return null
        }

        private data class CtorBytecodeSummary(
            val superOwner: String?,
            val superDesc: String,
            val forwardedArgs: Int,
            val nullBridgedArgs: Int,
            val defaults: List<Pair<PlatformBytecode.Member, DefaultFieldVal>>,
            val pure: Boolean
        )

        private sealed interface CtorStackVal {
            data object ThisRef : CtorStackVal
            data object ThisClass : CtorStackVal
            data object ClassLoaderSelf : CtorStackVal
            data object NullConst : CtorStackVal
            data object Other : CtorStackVal
            data class PrimConst(val width: Int, val bits: Long) : CtorStackVal
            data class StrLit(val text: String) : CtorStackVal
            data class ClassLit(val cls: String) : CtorStackVal
            data class StaticType(val type: String) : CtorStackVal
            data class UninitNew(val cls: String) : CtorStackVal
            data class EmptyNew(val cls: String) : CtorStackVal
            data class LogOfSelf(val iface: String) : CtorStackVal
            data class ArrayVal(val elemType: String, val length: Int, val stringElems: MutableMap<Int, String> = HashMap(), var nonStringElem: Boolean = false) : CtorStackVal
            data class FactoryVal(val owner: String, val name: String, val descriptor: String, val returnType: String, val longArg: Long? = null, val intArg: Int? = null, val strArg: String? = null) : CtorStackVal
            data class SelfLambda(val owner: String) : CtorStackVal
        }

        private fun jdkMethodsFor(binary: BinaryFile, cls: String): List<PlatformBytecode.Method>? {
            val home = PlatformJdk.homeFor(binary) ?: return null
            return PlatformBytecode.methodsFromJdk(cls, home)
        }

        private fun jdkFieldsFor(binary: BinaryFile, cls: String): List<PlatformBytecode.Field>? {
            val home = PlatformJdk.homeFor(binary) ?: return null
            return PlatformBytecode.fieldsFromJdk(cls, home)
        }

        /** Verifies from JDK bytecode that `HashSet(int >= 0)` delegates strictly to `AbstractSet() + HashMap(int)` with pure defaults. */
        private fun isPureHashSetCapacityInit(binary: BinaryFile, cap: Long): Boolean {
            if (cap < 0L) return false
            val hs = jdkMethodsFor(binary, "java.util.HashSet") ?: return false
            val hsInit = hs.firstOrNull { it.name == "<init>" && it.descriptor == "(I)V" } ?: return false
            val hsIns = hsInit.instructions
            if (hsIns.size != 9 ||
                hsIns[0].opcode != 42 || hsIns[1].opcode != 183 ||
                hsIns[2].opcode != 42 || hsIns[3].opcode != 187 || hsIns[4].opcode != 89 ||
                !isLoadLocal1(hsIns[5]) || hsIns[6].opcode != 183 ||
                hsIns[7].opcode != 181 || hsIns[8].opcode != 177) return false
            // Verify HashSet.<init>(I) puts new HashMap(int) into map field
            val hsInitFull = hs.firstOrNull { it.name == "<init>" && it.descriptor == "(I)V" } ?: return false
            if (hsInitFull.hasExceptionHandlers) return false
            val hm = jdkMethodsFor(binary, "java.util.HashMap") ?: return false
            val hmI = hm.firstOrNull { it.name == "<init>" && it.descriptor == "(I)V" } ?: return false
            val hmIF = hm.firstOrNull { it.name == "<init>" && it.descriptor == "(IF)V" } ?: return false
            return !hmI.hasExceptionHandlers && hmI.instructions.any {
                it.opcode == 183 && it.member?.owner == "java.util.HashMap" && it.member.descriptor == "(IF)V"
            } && hmIF.instructions.any { it.opcode == 181 && it.member?.name == "loadFactor" }
        }

        /** Proves from JVM/JDK bytecode that `cls.<init>()V` only delegates to `super.<init>()V` and writes pure default fields. */
        private fun isEmptyPureInitClass(binary: BinaryFile, cls: String, depth: Int = 0): Boolean {
            if (cls == "java.lang.Object") return true
            if (depth > 8) return false
            val methods = RuntimeDependencies.methods(binary, cls) ?: jdkMethodsFor(binary, cls) ?: return false
            val ctor = methods.firstOrNull { it.name == "<init>" && it.descriptor == "()V" } ?: return false
            val summary = parseCtorBytecode(binary, cls, ctor, depth + 1, followThisDelegation = true) ?: return false
            return summary.pure && summary.superOwner != null &&
                (summary.superDesc == "()V" || isPureSuperChain(binary, summary.superOwner, summary.superDesc, depth + 1)) &&
                (summary.superDesc != "()V" || isEmptyPureInitClass(binary, summary.superOwner, depth + 1))
        }

        private fun isPureSuperChain(binary: BinaryFile, cls: String, desc: String, depth: Int): Boolean {
            if (cls == "java.lang.Object") return desc == "()V"
            if (depth > 8) return false
            val methods = RuntimeDependencies.methods(binary, cls) ?: jdkMethodsFor(binary, cls) ?: return false
            val ctor = methods.firstOrNull { it.name == "<init>" && it.descriptor == desc } ?: return false
            val (ps, _) = parseMethodDescriptor(desc) ?: return false
            val bound = HashMap<Int, CtorStackVal>()
            var slot = 1
            for (p in ps) {
                bound[slot] = CtorStackVal.Other
                slot += if (p == "long" || p == "double") 2 else 1
            }
            val summary = parseCtorBytecode(binary, cls, ctor, depth + 1, followThisDelegation = true, boundLocals = bound) ?: return false
            return summary.pure && summary.superOwner != null &&
                (if (summary.superDesc == "()V") isEmptyPureInitClass(binary, summary.superOwner, depth + 1)
                else isPureSuperChain(binary, summary.superOwner, summary.superDesc, depth + 1))
        }

        /** Verifies from bytecode whether `cls.methodName(desc)` is a pure single-field setter `this.f = arg1; return;`. */
        private fun findPureSingleFieldSetter(
            binary: BinaryFile,
            startCls: String,
            name: String,
            descriptor: String
        ): PlatformBytecode.Member? {
            var cur: String? = startCls
            var hops = 0
            while (cur != null && cur != "java.lang.Object" && hops++ < 16) {
                val methods = RuntimeDependencies.methods(binary, cur) ?: jdkMethodsFor(binary, cur)
                val m = methods?.firstOrNull { it.name == name && it.descriptor == descriptor }
                if (m != null) {
                    if (m.hasExceptionHandlers) return null
                    val ins = m.instructions
                    if (ins.size == 4 && ins[0].opcode == 42 && ins[1].local == 1 && ins[2].opcode == 181 && ins[3].opcode == 177) {
                        return ins[2].member
                    }
                    return null
                }
                cur = Hubs.of(binary).hub(cur)?.superName ?: RuntimeDependencies.superClass(binary, cur)
            }
            return null
        }

        private fun detectSuperLogInterface(binary: BinaryFile, cls: String, ctor: PlatformBytecode.Method): String? {
            if (ctor.name != "<init>" || ctor.hasExceptionHandlers) return null
            val ins = ctor.instructions
            if (ins.size < 2 || ins[0].opcode != 42 || ins[1].opcode != 183) return null
            val superCall = ins[1].member ?: return null
            if (superCall.name != "<init>" || superCall.descriptor != "()V") return null
            var curCls: String? = superCall.owner
            var hops = 0
            while (curCls != null && curCls != "java.lang.Object" && hops++ < 8) {
                val supCtor = RuntimeDependencies.methods(binary, curCls).orEmpty()
                    .firstOrNull { it.name == "<init>" && it.descriptor == "()V" } ?: break
                val sIns = supCtor.instructions
                // Exact bytecode of AutowiredElementResolver.<init>(): super.<init>(); this.logger = LogFactory.getLog(getClass()); return;
                if (sIns.size == 8 && !supCtor.hasExceptionHandlers &&
                    sIns[0].opcode == 42 && sIns[1].opcode == 183 &&
                    sIns[2].opcode == 42 && sIns[3].opcode == 42 &&
                    sIns[4].opcode == 182 && sIns[4].member?.name == "getClass" &&
                    sIns[5].opcode == 184 && sIns[5].member?.let {
                        it.owner == "org.apache.commons.logging.LogFactory" && it.name == "getLog"
                    } == true &&
                    sIns[6].opcode == 181 && sIns[6].member?.descriptor == "Lorg/apache/commons/logging/Log;" &&
                    sIns[7].opcode == 177
                ) {
                    return "org.apache.commons.logging.Log"
                }
                if (sIns.size >= 2 && sIns[0].opcode == 42 && sIns[1].opcode == 183 && sIns[1].member?.name == "<init>") {
                    curCls = sIns[1].member?.owner
                } else break
            }
            return null
        }

        private fun parseCtorBytecode(
            binary: BinaryFile,
            cls: String,
            ctor: PlatformBytecode.Method,
            depth: Int = 0,
            followThisDelegation: Boolean = false,
            boundLocals: Map<Int, CtorStackVal> = emptyMap(),
            bindUnknownParams: Boolean = false
        ): CtorBytecodeSummary? {
            if (depth > 8 || ctor.name != "<init>" || ctor.hasExceptionHandlers || (ctor.access and 0x0408) != 0) return null
            val (ctorParams, _) = parseMethodDescriptor(ctor.descriptor) ?: return null
            val effectiveBound: Map<Int, CtorStackVal> = if (bindUnknownParams && boundLocals.isEmpty() && ctorParams.isNotEmpty()) {
                HashMap<Int, CtorStackVal>().apply {
                    var slot = 1
                    for (p in ctorParams) {
                        put(slot, CtorStackVal.Other)
                        slot += if (p == "long" || p == "double") 2 else 1
                    }
                }
            } else boundLocals
            val ins = ctor.instructions
            if (ins.size < 2 || ins[0].opcode != 42) return null

            val defaults = ArrayList<Pair<PlatformBytecode.Member, DefaultFieldVal>>()
            val stack = ArrayList<CtorStackVal>()
            val indexByOffset = HashMap<Int, Int>(ins.size * 2).apply {
                for (i in ins.indices) put(ins[i].offset, i)
            }

            fun forwardTarget(cur: PlatformBytecode.Instruction): Int? {
                val target = cur.branchTarget ?: return null
                if (target <= cur.offset) return null
                return indexByOffset[target]
            }

            fun isKnownNonNull(v: CtorStackVal): Boolean =
                v is CtorStackVal.EmptyNew || v is CtorStackVal.StrLit || v is CtorStackVal.ClassLit ||
                    v is CtorStackVal.ArrayVal || v is CtorStackVal.SelfLambda ||
                    v === CtorStackVal.ThisRef || v === CtorStackVal.ThisClass

            fun stepCommonInsn(idx: Int): Int? {
                val cur = ins[idx]
                when (cur.opcode) {
                    42 -> { stack.add(CtorStackVal.ThisRef); return idx + 1 }
                    1 -> { stack.add(CtorStackVal.NullConst); return idx + 1 }
                    in 2..8 -> { stack.add(CtorStackVal.PrimConst(4, (cur.opcode - 3).toLong())); return idx + 1 }
                    9, 10 -> { stack.add(CtorStackVal.PrimConst(8, (cur.opcode - 9).toLong())); return idx + 1 }
                    11, 12, 13 -> {
                        stack.add(CtorStackVal.PrimConst(4, (cur.opcode - 11).toFloat().toRawBits().toLong())); return idx + 1
                    }
                    14, 15 -> {
                        stack.add(CtorStackVal.PrimConst(8, (cur.opcode - 14).toDouble().toRawBits())); return idx + 1
                    }
                    16, 17 -> {
                        val v = cur.intConstant ?: return null
                        stack.add(CtorStackVal.PrimConst(4, v.toLong())); return idx + 1
                    }
                    18, 19 -> {
                        val v = cur.intConstant ?: cur.floatBits
                        when {
                            v != null -> stack.add(CtorStackVal.PrimConst(4, v.toLong()))
                            cur.literal != null -> stack.add(CtorStackVal.StrLit(cur.literal))
                            cur.classConstant != null -> stack.add(CtorStackVal.ClassLit(cur.classConstant!!))
                            else -> return null
                        }
                        return idx + 1
                    }
                    20 -> {
                        val lv = cur.longConstant
                        if (lv != null) stack.add(CtorStackVal.PrimConst(8, lv)) else stack.add(CtorStackVal.Other)
                        return idx + 1
                    }
                    in 21..25, in 26..41, in 43..45 -> {
                        val loc = cur.local ?: return null
                        val bv = effectiveBound[loc] ?: return null
                        stack.add(bv); return idx + 1
                    }
                    178 -> {
                        val mem = cur.member ?: return null
                        val fMeta = (RuntimeDependencies.fields(binary, mem.owner) ?: jdkFieldsFor(binary, mem.owner))
                            ?.singleOrNull { it.name == mem.name && it.descriptor == mem.descriptor }
                        if (fMeta != null && (fMeta.access and 0x0018) != 0x0018) return null
                        val ft = descriptorType(mem.descriptor) ?: return null
                        stack.add(CtorStackVal.StaticType(ft)); return idx + 1
                    }
                    186 -> {
                        val mem = cur.member ?: return null
                        val (p, _) = parseMethodDescriptor(mem.descriptor) ?: return null
                        if (p.size == 1 && stack.size >= 1 && stack.last() === CtorStackVal.ThisRef && p[0] == cls) {
                            stack.removeLast()
                            stack.add(CtorStackVal.SelfLambda(cls))
                            return idx + 1
                        }
                        return null
                    }
                    188 -> {
                        val len = (stack.removeLastOrNull() as? CtorStackVal.PrimConst)?.bits?.toInt() ?: return null
                        if (len < 0) return null
                        stack.add(CtorStackVal.ArrayVal("primitive", len, nonStringElem = true)); return idx + 1
                    }
                    189 -> {
                        val len = (stack.removeLastOrNull() as? CtorStackVal.PrimConst)?.bits?.toInt() ?: return null
                        if (len < 0) return null
                        val elemCls = cur.classConstant ?: "java.lang.Object"
                        stack.add(CtorStackVal.ArrayVal(elemCls, len)); return idx + 1
                    }
                    83 -> { // aastore
                        if (stack.size < 3) return null
                        val v = stack.removeLast()
                        val arrIdx = stack.removeLast()
                        val arrRef = stack.removeLast()
                        if (arrRef is CtorStackVal.ArrayVal && arrIdx is CtorStackVal.PrimConst) {
                            val ai = arrIdx.bits.toInt()
                            if (v is CtorStackVal.StrLit) arrRef.stringElems[ai] = v.text
                            else arrRef.nonStringElem = true
                        }
                        return idx + 1
                    }
                    89 -> {
                        stack.add(stack.lastOrNull() ?: return null); return idx + 1
                    }
                    182 -> {
                        val mem = cur.member ?: return null
                        val (cp, cret) = parseMethodDescriptor(mem.descriptor) ?: return null
                        if (stack.size < cp.size + 1) return null
                        val mArgs = List(cp.size) { stack.removeLast() }.reversed()
                        val recv = stack.removeLast()
                        if (recv === CtorStackVal.ThisRef && cp.isEmpty() && mem.name == "getClass" && mem.descriptor == "()Ljava/lang/Class;") {
                            stack.add(CtorStackVal.ThisClass)
                        } else if (recv === CtorStackVal.ThisClass && cp.isEmpty() && mem.name == "getClassLoader" && mem.descriptor == "()Ljava/lang/ClassLoader;") {
                            stack.add(CtorStackVal.ClassLoaderSelf)
                        } else if (recv === CtorStackVal.ThisRef && cret == "void" && cp.size == 1) {
                            val fMem = findPureSingleFieldSetter(binary, cls, mem.name, mem.descriptor) ?: return null
                            val w = storageWidth(fMem.descriptor) ?: return null
                            val defVal = when (val a0 = mArgs[0]) {
                                CtorStackVal.NullConst -> DefaultFieldVal.Primitive(w, 0L)
                                is CtorStackVal.PrimConst -> DefaultFieldVal.Primitive(w, a0.bits)
                                is CtorStackVal.StrLit -> DefaultFieldVal.StringLit(a0.text)
                                is CtorStackVal.StaticType -> DefaultFieldVal.StaticSingletonType(a0.type)
                                is CtorStackVal.EmptyNew -> DefaultFieldVal.EmptyAlloc(a0.cls)
                                is CtorStackVal.ArrayVal -> {
                                    val strList = if (!a0.nonStringElem && a0.elemType == "java.lang.String" && a0.stringElems.size == a0.length) {
                                        List(a0.length) { i -> a0.stringElems[i] ?: "" }
                                    } else null
                                    DefaultFieldVal.ArrayAlloc(a0.elemType, a0.length, strList)
                                }
                                is CtorStackVal.FactoryVal -> DefaultFieldVal.FactoryValue(a0.owner, a0.name, a0.descriptor, a0.returnType, a0.longArg, a0.intArg, a0.strArg)
                                else -> return null
                            }
                            defaults.add(fMem to defVal)
                        } else if (recv !== CtorStackVal.ThisRef && cret != "void") {
                            stack.add(CtorStackVal.Other)
                        } else return null
                        return idx + 1
                    }
                    184 -> {
                        val mem = cur.member ?: return null
                        val (cp, cret) = parseMethodDescriptor(mem.descriptor) ?: return null
                        if (stack.size < cp.size) return null
                        val args = List(cp.size) { stack.removeLast() }.reversed()
                        if (args.any { it === CtorStackVal.ThisRef }) return null
                        if (mem.owner == "org.apache.commons.logging.LogFactory" && mem.name == "getLog" &&
                            mem.descriptor == "(Ljava/lang/Class;)Lorg/apache/commons/logging/Log;" &&
                            args.singleOrNull() === CtorStackVal.ThisClass
                        ) {
                            stack.add(CtorStackVal.LogOfSelf("org.apache.commons.logging.Log"))
                        } else if (cret != "void" && !isPrimitive(cret)) {
                            val longArg = (args.singleOrNull() as? CtorStackVal.PrimConst)?.takeIf { it.width == 8 }?.bits
                            val intArg = (args.singleOrNull() as? CtorStackVal.PrimConst)?.takeIf { it.width == 4 }?.bits?.toInt()
                            val strArg = (args.singleOrNull() as? CtorStackVal.StrLit)?.text
                            val allConstOrEmpty = args.all {
                                it is CtorStackVal.PrimConst || it is CtorStackVal.StrLit || it is CtorStackVal.StaticType ||
                                    it is CtorStackVal.ClassLit || it is CtorStackVal.NullConst || it is CtorStackVal.ArrayVal
                            }
                            if (allConstOrEmpty && (RuntimeDependencies.contains(binary, mem.owner) || jdkMethodsFor(binary, mem.owner) != null)) {
                                stack.add(CtorStackVal.FactoryVal(mem.owner, mem.name, mem.descriptor, cret, longArg, intArg, strArg))
                            } else {
                                stack.add(CtorStackVal.Other)
                            }
                        } else if (cret != "void") {
                            stack.add(CtorStackVal.Other)
                        }
                        return idx + 1
                    }
                    187 -> {
                        val nc = cur.classConstant ?: cur.member?.owner ?: findNewClassName(ins, idx) ?: return null
                        stack.add(CtorStackVal.UninitNew(nc)); return idx + 1
                    }
                    183 -> {
                        val mem = cur.member ?: return null
                        if (mem.name != "<init>") return null
                        val (cp, _) = parseMethodDescriptor(mem.descriptor) ?: return null
                        if (stack.size < cp.size + 1) return null
                        val cArgs = List(cp.size) { stack.removeLast() }.reversed()
                        if (cArgs.any { it === CtorStackVal.ThisRef }) return null
                        val recv = stack.removeLastOrNull() as? CtorStackVal.UninitNew ?: return null
                        if (mem.owner != recv.cls) return null
                        val singlePosInt = (cArgs.singleOrNull() as? CtorStackVal.PrimConst)?.takeIf { it.width == 4 && it.bits >= 0L }
                        val pureCapCtors = setOf(
                            "java.util.HashMap", "java.util.LinkedHashMap", "java.util.ArrayList",
                            "java.util.concurrent.ConcurrentHashMap"
                        )
                        val constructed = when {
                            cp.isEmpty() && isEmptyPureInitClass(binary, recv.cls, depth + 1) ->
                                CtorStackVal.EmptyNew(recv.cls)
                            recv.cls == "java.util.HashSet" && mem.descriptor == "(I)V" &&
                                singlePosInt != null && isPureHashSetCapacityInit(binary, singlePosInt.bits) ->
                                CtorStackVal.EmptyNew("java.util.HashSet")
                            recv.cls in pureCapCtors && mem.descriptor == "(I)V" && singlePosInt != null ->
                                CtorStackVal.EmptyNew(recv.cls)
                            recv.cls in setOf("java.util.HashMap", "java.util.LinkedHashMap") && mem.descriptor == "(IF)V" &&
                                cArgs.size == 2 &&
                                (cArgs[0] as? CtorStackVal.PrimConst)?.let { it.width == 4 && it.bits >= 0L } == true &&
                                (cArgs[1] as? CtorStackVal.PrimConst)?.let {
                                    it.width == 4 && java.lang.Float.intBitsToFloat(it.bits.toInt()).let { f -> f.isFinite() && f > 0f }
                                } == true ->
                                CtorStackVal.EmptyNew(recv.cls)
                            recv.cls == "java.util.EnumMap" && mem.descriptor == "(Ljava/lang/Class;)V" &&
                                cArgs.singleOrNull() is CtorStackVal.ClassLit ->
                                CtorStackVal.EmptyNew("java.util.EnumMap")
                            recv.cls == "java.util.ArrayList" && mem.descriptor == "(Ljava/util/Collection;)V" &&
                                (cArgs.singleOrNull() as? CtorStackVal.FactoryVal)?.let { fv ->
                                    fv.owner == "java.util.List" && fv.name == "of" && fv.descriptor == "(Ljava/lang/Object;)Ljava/util/List;" && fv.strArg != null
                                } == true -> {
                                val s = (cArgs.single() as CtorStackVal.FactoryVal).strArg!!
                                defaults.add(PlatformBytecode.Member(recv.cls, "<init>", "Ljava/util/ArrayList;") to DefaultFieldVal.ArrayAlloc("java.lang.Object", 1, listOf(s)))
                                CtorStackVal.EmptyNew("java.util.ArrayList")
                            }
                            depth < 4 && (RuntimeDependencies.contains(binary, recv.cls) || jdkMethodsFor(binary, recv.cls) != null) ->
                                CtorStackVal.Other
                            else -> return null
                        }
                        if (stack.lastOrNull() == recv) stack[stack.lastIndex] = constructed else stack.add(constructed)
                        return idx + 1
                    }
                    167 -> return forwardTarget(cur)
                    in 153..158 -> {
                        val a = (stack.removeLastOrNull() as? CtorStackVal.PrimConst)?.takeIf { it.width == 4 } ?: return null
                        val av = a.bits.toInt()
                        val taken = when (cur.opcode) {
                            153 -> av == 0
                            154 -> av != 0
                            155 -> av < 0
                            156 -> av >= 0
                            157 -> av > 0
                            158 -> av <= 0
                            else -> return null
                        }
                        return if (taken) forwardTarget(cur) else idx + 1
                    }
                    in 159..164 -> {
                        if (stack.size < 2) return null
                        val b = (stack.removeLast() as? CtorStackVal.PrimConst)?.takeIf { it.width == 4 } ?: return null
                        val a = (stack.removeLast() as? CtorStackVal.PrimConst)?.takeIf { it.width == 4 } ?: return null
                        val av = a.bits.toInt(); val bv = b.bits.toInt()
                        val taken = when (cur.opcode) {
                            159 -> av == bv
                            160 -> av != bv
                            161 -> av < bv
                            162 -> av >= bv
                            163 -> av > bv
                            164 -> av <= bv
                            else -> return null
                        }
                        return if (taken) forwardTarget(cur) else idx + 1
                    }
                    165, 166 -> {
                        if (stack.size < 2) return null
                        val b = stack.removeLast()
                        val a = stack.removeLast()
                        val eq = when {
                            a === CtorStackVal.NullConst && b === CtorStackVal.NullConst -> true
                            a === CtorStackVal.ThisRef && b === CtorStackVal.ThisRef -> true
                            (a === CtorStackVal.NullConst && isKnownNonNull(b)) || (b === CtorStackVal.NullConst && isKnownNonNull(a)) -> false
                            else -> return null
                        }
                        val taken = if (cur.opcode == 165) eq else !eq
                        return if (taken) forwardTarget(cur) else idx + 1
                    }
                    198, 199 -> {
                        val a = stack.removeLastOrNull() ?: return null
                        val isNull = when {
                            a === CtorStackVal.NullConst -> true
                            isKnownNonNull(a) -> false
                            else -> return null
                        }
                        val taken = if (cur.opcode == 198) isNull else !isNull
                        return if (taken) forwardTarget(cur) else idx + 1
                    }
                    else -> return null
                }
            }

            var idx = 1
            var forwarded = 0
            var nullBridged = 0
            var superMem: PlatformBytecode.Member? = null
            var superArgs: List<CtorStackVal> = emptyList()
            if (!followThisDelegation) {
                while (idx < ins.size && ins[idx].opcode != 183) {
                    val cur = ins[idx]
                    when {
                        cur.opcode == 1 -> { nullBridged++; idx++ }
                        forwarded < ctorParams.size && isParamLoad(cur, ctorParams, isStatic = false) == forwarded -> {
                            forwarded++; idx++
                        }
                        else -> return null
                    }
                }
                val superInsn = ins.getOrNull(idx) ?: return null
                if (superInsn.opcode != 183) return null
                val sm = superInsn.member ?: return null
                if (sm.name != "<init>") return null
                val (superParams, _) = parseMethodDescriptor(sm.descriptor) ?: return null
                if (nullBridged > 0 && (forwarded != 0 || ctorParams.isNotEmpty() || superParams.size != nullBridged)) return null
                if (nullBridged == 0 && forwarded != superParams.size) return null
                superMem = sm
                idx++
            } else {
                stack.add(CtorStackVal.ThisRef)
                while (idx < ins.size) {
                    val cur = ins[idx]
                    if (cur.opcode == 183) {
                        val sm = cur.member ?: return null
                        val (sp, _) = parseMethodDescriptor(sm.descriptor) ?: return null
                        if (sm.name == "<init>" && stack.size >= sp.size + 1 && stack[stack.size - 1 - sp.size] === CtorStackVal.ThisRef) {
                            superArgs = List(sp.size) { stack.removeLast() }.reversed()
                            stack.removeLast() // ThisRef
                            superMem = sm
                            idx++
                            break
                        }
                    }
                    idx = stepCommonInsn(idx) ?: return null
                }
                if (superMem == null || stack.isNotEmpty()) return null
            }

            var resolvedSuperOwner = superMem.owner
            var resolvedSuperDesc = superMem.descriptor
            if (followThisDelegation && (superMem.owner == cls ||
                    (superMem.owner != "java.lang.Object" && superMem.descriptor != "()V" && superArgs.isNotEmpty()))
            ) {
                val targetOwner = superMem.owner
                val methods = RuntimeDependencies.methods(binary, targetOwner) ?: jdkMethodsFor(binary, targetOwner) ?: return null
                val targetCtor = methods.firstOrNull { it.name == "<init>" && it.descriptor == superMem.descriptor } ?: return null
                val (sp, _) = parseMethodDescriptor(superMem.descriptor) ?: return null
                val childBound = HashMap<Int, CtorStackVal>()
                var slot = 1
                for ((pi, pt) in sp.withIndex()) {
                    childBound[slot] = superArgs[pi]
                    slot += if (pt == "long" || pt == "double") 2 else 1
                }
                val sub = parseCtorBytecode(binary, targetOwner, targetCtor, depth + 1, followThisDelegation = true, boundLocals = childBound) ?: return null
                if (!sub.pure) return null
                defaults.addAll(sub.defaults)
                resolvedSuperOwner = sub.superOwner ?: resolvedSuperOwner
                resolvedSuperDesc = sub.superDesc
            }

            while (idx < ins.size) {
                val cur = ins[idx]
                when (cur.opcode) {
                    181 -> {
                        val mem = cur.member ?: return null
                        if (stack.size < 2) return null
                        val v = stack.removeLast()
                        val recv = stack.removeLast()
                        if (recv !== CtorStackVal.ThisRef) return null
                        val w = storageWidth(mem.descriptor) ?: return null
                        val defVal = when (v) {
                            CtorStackVal.NullConst -> DefaultFieldVal.Primitive(w, 0L)
                            is CtorStackVal.PrimConst -> DefaultFieldVal.Primitive(w, v.bits)
                            is CtorStackVal.StrLit -> DefaultFieldVal.StringLit(v.text)
                            is CtorStackVal.StaticType -> DefaultFieldVal.StaticSingletonType(v.type)
                            is CtorStackVal.EmptyNew -> DefaultFieldVal.EmptyAlloc(v.cls)
                            is CtorStackVal.LogOfSelf -> DefaultFieldVal.LogOfSelf(v.iface)
                            CtorStackVal.ClassLoaderSelf -> DefaultFieldVal.ClassLoaderOfSelf
                            is CtorStackVal.ArrayVal -> {
                                val strList = if (!v.nonStringElem && v.elemType == "java.lang.String" && v.stringElems.size == v.length) {
                                    List(v.length) { i -> v.stringElems[i] ?: "" }
                                } else null
                                DefaultFieldVal.ArrayAlloc(v.elemType, v.length, strList)
                            }
                            is CtorStackVal.FactoryVal -> DefaultFieldVal.FactoryValue(v.owner, v.name, v.descriptor, v.returnType, v.longArg, v.intArg, v.strArg)
                            is CtorStackVal.SelfLambda -> DefaultFieldVal.SelfLambda(v.owner)
                            CtorStackVal.Other, is CtorStackVal.ClassLit -> null
                            else -> return null
                        }
                        if (defVal != null) defaults.add(mem to defVal)
                        idx++
                    }
                    177 -> {
                        if (idx + 1 != ins.size || stack.isNotEmpty()) return null
                        return CtorBytecodeSummary(resolvedSuperOwner, resolvedSuperDesc, forwarded, nullBridged, defaults, pure = true)
                    }
                    else -> {
                        idx = stepCommonInsn(idx) ?: return null
                    }
                }
            }
            return null
        }
    }
}
