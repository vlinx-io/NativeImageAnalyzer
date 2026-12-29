package io.vlinx.image.analyzer.core

import io.vlinx.image.analyzer.binfile.BinaryFile

/**
 * 跨方法的类型事实。一个方法里看得到的只是局部：调用用户方法时传了什么类型的实参、
 * 返回了什么类型、往对象的哪个偏移写了什么类型的值。镜像里没有用户方法的签名和字段表，
 * 这些类型只能把全部用户方法各走一遍、汇总起来得到。
 *
 * 核心在正式输出前先对全部用户方法跑几轮(ProgramAnalyzer 里)，每轮登记事实，
 * 直到没有新事实为止；正式输出时按汇总结果定签名与字段类型。
 * 事实只来自类型推断已经确定的值，不猜。
 */
internal class ProgramFacts private constructor(private val binary: BinaryFile) {
    /** 用户方法 → 实参位置(含接收者，按 locations 顺序) → 各调用处实参的类型 */
    private val args = HashMap<Long, HashMap<Int, MutableSet<String>>>()
    private val argSources = HashMap<Pair<Long, Int>, MutableSet<Pair<Long, Int>>>()
    private val argProducers = HashMap<Pair<Long, Int>, MutableSet<Long>>()
    private val argFieldUses = HashMap<Pair<Long, Int>, MutableSet<Pair<String, Long>>>()
    private val returns = HashMap<Long, MutableSet<String>>()
    private val returnParameters = HashMap<Long, MutableSet<Int>>()
    private val floatingReturnUses = HashMap<Long, MutableSet<String>>()
    /** Static reference slots are shared across methods, including copy/swap cycles. */
    private val staticReferences = HashMap<Long, MutableSet<String>>()
    private val staticReferenceCopies = HashMap<Long, MutableSet<Long>>()
    private val staticFloatingWidths = HashMap<Long, MutableSet<Int>>()
    @Synchronized fun recordStaticFloating(offset: Long, width: Int) {
        if (width in setOf(4, 8)) staticFloatingWidths.getOrPut(offset) { HashSet() }.note(width)
    }
    @Synchronized fun staticFloatingWidths(offset: Long): Set<Int> = staticFloatingWidths[offset].orEmpty().toSet()
    @Synchronized fun recordStaticReference(offset: Long, type: String) {
        if (type in PRIMITIVE || type in setOf("?", "ref?", "any", "const", "null", "void")) return
        staticReferences.getOrPut(offset) { HashSet() }.note(type)
    }
    @Synchronized fun recordStaticReferenceCopy(target: Long, source: Long) {
        staticReferenceCopies.getOrPut(target) { HashSet() }.note(source)
    }
    @Synchronized fun staticReferenceTypes(offset: Long): Set<String> =
        ArgumentFlow.observed(offset, { staticReferences[it].orEmpty() }, { staticReferenceCopies[it].orEmpty() })
    /** Entry registers forwarded unchanged into resolved call parameters, by consumed ABI width. */
    private val forwardedEntries = HashMap<Long, HashMap<String, MutableSet<Int>>>()
    @Synchronized fun recordForwardedEntry(target: Long, register: String, width: Int) {
        forwardedEntries.getOrPut(target) { HashMap() }.getOrPut(register) { HashSet() }.note(width)
    }
    @Synchronized fun forwardedEntries(target: Long): Map<String, Set<Int>> =
        forwardedEntries[target].orEmpty().mapValues { it.value.toSet() }
    @Synchronized fun recordFloatingReturnUse(target: Long, type: String) {
        require(type == "float" || type == "double")
        floatingReturnUses.getOrPut(target) { HashSet() }.note(type)
    }
    @Synchronized fun floatingReturnUses(target: Long): Set<String> = floatingReturnUses[target].orEmpty().toSet()
    /** (接收者静态类型, 偏移) → 写入值的类型 */
    private val fieldStores = HashMap<Pair<String, Long>, MutableSet<String>>()
    private val fieldParameterSources = HashMap<Pair<String, Long>, MutableSet<Pair<Long, Int>>>()
    private fun storedParameterTypes(field: Pair<String, Long>): Set<String> =
        fieldParameterSources[field].orEmpty().flatMapTo(hashSetOf()) { source ->
            ArgumentFlow.observed(source, { (method, slot) -> args[method]?.get(slot).orEmpty() },
                { argSources[it].orEmpty() })
        }
    /** An unchanged reference parameter is a source edge, not its declaration bound. */
    @Synchronized fun recordFieldParameterStore(owner: String, offset: Long, method: Long, index: Int) {
        recordFieldStore(owner, offset, 4, "ref?")
        fieldParameterSources.getOrPut(owner to offset) { HashSet() }.note(method to index)
    }
    private val allocations = HashMap<Long, MutableSet<String>>()
    /** Native allocation sites, retained even when emitting their caller fails. */
    @Synchronized fun recordAllocation(method: Long, type: String) {
        if (method != 0L && Signatures.isUserClass(binary, type))
            allocations.getOrPut(method) { HashSet() }.note(type)
    }
    @Synchronized fun allocatedTypes(methods: Set<Long>): Set<String> =
        methods.flatMapTo(hashSetOf()) { allocations[it].orEmpty() }

    /** Discovery only: declaration bounds and guessed field types are not stores. */
    @Synchronized fun ownersStoring(types: Set<String>): Set<String> =
        fieldStores.asSequence().filter { (field, stored) ->
            (stored + storedParameterTypes(field)).any { it in types }
        }
            .map { it.key.first }.filter { Signatures.isUserClass(binary, it) }.toSet()
    private val fieldStoreSources = HashMap<Pair<String, Long>, MutableSet<Pair<String, Long>>>()
    private val fieldQueries = AcyclicQueries<Pair<String, Long>, Pair<String, String>?>(null)
    private val structural = StructuralFields()
    private val structuralTypes = linkedMapOf<String, List<Pair<String, Long>>>()
    private val entryStorage = linkedMapOf<Pair<Long, Int>, String>()
    @Synchronized fun recordEntryStorage(target: Long, index: Int, owner: String, slots: List<StructuralFields.Slot>?) {
        val key = "entry:$target" to index.toLong()
        if (slots == null) { if (structural.block(key)) changed = true; return }
        val name = "$owner\$nia\$arg_${target.toString(16)}_$index"
        if (Hubs.of(binary).hub(name) != null || slots.any { it.getter in nativeMethodNames }) return
        for (slot in slots) if (structural.read(key, slot.offset, slot.width,
                if (slot.type in setOf("float", "double")) setOf("fp") else emptySet())) changed = true
        structuralTypes[name] = listOf(key)
        entryStorage[target to index] = name
    }
    @Synchronized fun entryStorageType(target: Long, index: Int): String? =
        entryStorage[target to index]
    private val factoryThrowTemplates = HashMap<Long, String>()
    @Synchronized fun recordFactoryThrowTemplate(target: Long, exprTemplate: String) {
        if (factoryThrowTemplates.put(target, exprTemplate) != exprTemplate) changed = true
    }
    @Synchronized fun factoryThrowTemplate(target: Long): String? = factoryThrowTemplates[target]?.takeIf { structuralSlots(it) != null }
    private val nativeMethodNames by lazy { binary.svmMapping().getMappedMethods().values.mapTo(hashSetOf()) { it.methodName } }
    @Synchronized fun recordStructuralRead(owner: String, field: Long, offset: Long, width: Int, kinds: Set<String>) {
        if (structural.read(owner to field, offset, width, kinds)) changed = true
    }
    @Synchronized fun blockStructural(owner: String, offset: Long) {
        if (structural.block(owner to offset)) changed = true
    }
    @Synchronized fun structuralSlots(type: String): List<StructuralFields.Slot>? =
        structuralTypes[type]?.let(structural::slots)
    @Synchronized fun structuralTypeNames(): Set<String> = (fieldDeclarations().values.flatMap { it.values } + entryStorage.values)
        .filterTo(linkedSetOf()) { structuralSlots(it) != null }
    @Synchronized fun structuralGetters(owner: String): List<StructuralFields.Slot> = structuralTypeNames()
        .flatMap { structuralSlots(it).orEmpty() }.distinct().filter {
            field(owner, it.offset) == (owner to it.type) && widthAt(owner, it.offset) == it.width
        }

    /** Known objects implement storage contracts directly, preserving identity and aliasing. */
    @Synchronized fun structuralImplementations(owner: String): Map<String, List<StructuralFields.Slot>> {
        val active = structuralTypeNames()
        return structuralTypes.keys.toList().filter { it in active }.mapNotNull { type ->
            val slots = structuralSlots(type) ?: return@mapNotNull null
            if (slots.all { field(owner, it.offset)?.second == it.type && widthAt(owner, it.offset) == it.width }) type to slots else null
        }.toMap()
    }
    /** (接收者静态类型, 偏移) → 字段宽度 */
    private val fieldWidths = HashMap<Pair<String, Long>, Int>()
    /** (接收者静态类型, 偏移) → 读取方式：sext/zext(窄字段的扩展)、ref(读出后当压缩引用解码)、plain */
    private val fieldLoads = HashMap<Pair<String, Long>, MutableSet<String>>()
    /** 用户方法 → 各调用处是否用到了返回值 */
    private val resultUses = HashMap<Long, MutableSet<Boolean>>()
    private val resultForwardedTo = HashMap<Long, MutableSet<Long>>()
    private val discardedResults = HashSet<Long>()
    @Synchronized fun recordResultUse(target: Long, used: Boolean) {
        if (debug) io.vlinx.logging.Logger.INFO("fact result-use ${binary.svmMapping().getMethodName(target)} $used")
        resultUses.getOrPut(target) { HashSet() }.note(used)
    }
    /** 见过调用处，且没有一处用到返回值 */
    @Synchronized fun recordResultForward(target: Long, caller: Long) {
        resultForwardedTo.getOrPut(target) { HashSet() }.note(caller)
    }
    @Synchronized fun recordResultDiscard(target: Long) { discardedResults.note(target) }
    @Synchronized fun resultNeverUsed(target: Long): Boolean =
        ResultUses.unused(target, { resultUses[it].orEmpty() }, { resultForwardedTo[it].orEmpty() },
            { it in discardedResults })

    /** (类, 偏移) → 读出的引用被传给的形参类型(字段值必须能赋给它们) */
    private val fieldUses = HashMap<Pair<String, Long>, MutableSet<String>>()
    @Synchronized fun recordFieldUse(owner: String, offset: Long, type: String) { fieldUses.getOrPut(owner to offset) { HashSet() }.note(type) }

    /** 镜像堆里有字段的用户对象(构建时创建、由静态字段持有)：堆偏移 → 类。main 所在类里生成一个方法按堆里的字段值重建它 */
    private val heapObjects = LinkedHashMap<Long, String>()
    @Synchronized fun recordHeapObject(offset: Long, owner: String) { if (heapObjects.put(offset, owner) == null) changed = true }
    @Synchronized fun heapObjects(): Map<Long, String> = LinkedHashMap(heapObjects)

    /** 代码里访问过的、属于 cls(或其父类)的字段：(偏移, 宽度, 是否当引用读) */
    @Synchronized fun accessedFields(cls: String): List<Triple<Long, Int, Boolean>> {
        val hubs = Hubs.of(binary)
        return (fieldWidths.entries.filter { (k, _) -> hubs.isSubtype(cls, k.first) }.map { (k, w) -> Triple(k.second, w, "ref" in fieldLoads[k].orEmpty()) } +
            guessedWidths.entries.filter { (k, _) -> hubs.isSubtype(cls, k.first) && k !in fieldWidths }.map { (k, w) -> Triple(k.second, w, false) })
            .distinctBy { it.first }
    }

    @Synchronized fun accessedFieldOwners(): Set<String> = fieldWidths.keys.mapTo(linkedSetOf()) { it.first }

    /** Fieldless image objects retain identity by heap offset, even within one class. */
    private val singletons = LinkedHashMap<Long, String>()
    private val singletonCallers = HashSet<Pair<String, String>>()
    @Synchronized fun recordSingleton(owner: String, offset: Long, caller: String = owner) {
        if (singletons.put(offset, owner) == null) changed = true
        if (owner.substringBeforeLast('.', "") != caller.substringBeforeLast('.', "") &&
            singletonCallers.add(owner to caller)) changed = true
    }
    @Synchronized fun singletonOffsets(owner: String) = singletons.filterValues { it == owner }.keys.toList()
    @Synchronized fun singletonTypes() = singletons.values.toSet()
    @Synchronized fun singletonAccess(owner: String): String =
        if (singletonCallers.any { it.first == owner }) "public " else ""

    /** Binary user-class callees whose signatures remain incomplete for a caller. */
    private val signatureDependencies = linkedSetOf<Long>()
    @Synchronized fun recordSignatureDependency(target: Long) {
        if (signatureDependencies.add(target)) changed = true
    }
    @Synchronized fun signatureDependencies(): Set<Long> = signatureDependencies.toSet()

    /** 类 → 需要声明的抽象方法(签名文本) */
    private val abstracts = HashMap<String, MutableSet<String>>()
    private val virtualAbstracts = VirtualDeclarations()
    /** 需要显式无参构造方法的类(代码里有 new X()) */
    private val noArgNew = HashSet<String>()

    @Volatile var changed = false
        private set

    fun beginRound() { changed = false }

    private val debug = System.getenv("NIA_FACTS_DEBUG") == "1"
    private val nullArgs = HashSet<Pair<Long, Int>>()
    private fun <T> MutableSet<T>.note(v: T) { if (add(v)) { changed = true; if (debug) io.vlinx.logging.Logger.INFO("fact + $v (${Throwable().stackTrace[1].methodName})") } }

    @Synchronized fun recordArg(target: Long, index: Int, type: String) {
        if (type == "null") { nullArgs.note(target to index); return }
        if (type == "?" || type == "any" || type == "const" || type == "void") return
        if (debug) io.vlinx.logging.Logger.INFO("fact arg ${binary.svmMapping().getMethodName(target)}#$index $type")
        args.getOrPut(target) { HashMap() }.getOrPut(index) { HashSet() }.note(type)
    }

    @Synchronized fun recordReturn(target: Long, type: String) {
        if (type == "?" || type == "any" || type == "const" || type == "void" || type == "null") return
        returns.getOrPut(target) { HashSet() }.note(type)
    }

    /** Preserve the source of an unchanged parameter, not its provisional ABI
     * width. Otherwise an initial long guess survives later reference facts. */
    @Synchronized fun recordReturnParameter(target: Long, index: Int) {
        returnParameters.getOrPut(target) { HashSet() }.note(index)
    }

    @Synchronized fun returnParameterIndices(target: Long): Set<Int> =
        returnParameters[target]?.toSet().orEmpty()

    @Synchronized fun recordArgSource(target: Long, index: Int, source: Long, sourceIndex: Int) {
        argSources.getOrPut(target to index) { HashSet() }.note(source to sourceIndex)
    }

    /** Discovery evidence only: a native call result contributes to this
     * argument. It does not assert a return type or a concrete argument type. */
    @Synchronized fun recordArgProducer(target: Long, index: Int, producer: Long) {
        argProducers.getOrPut(target to index) { HashSet() }.note(producer)
    }

    @Synchronized fun argumentProducers(targets: Set<Long>): Set<Long> =
        (argProducers.keys + argSources.keys).filter { it.first in targets }.flatMapTo(hashSetOf()) { key ->
            ArgumentFlow.observed(key, { argProducers[it].orEmpty() }, { argSources[it].orEmpty() })
        }

    /** Select bodies receiving a callback through actual argument observations.
     * Declared parameter bounds alone cannot establish this discovery edge. */
    @Synchronized fun callbackConsumers(types: Set<String>): Set<Long> =
        (args.flatMap { (target, values) -> values.keys.map { target to it } } + argSources.keys)
            .filter { key -> ArgumentFlow.observed(key,
                { args[it.first]?.get(it.second).orEmpty() }, { argSources[it].orEmpty() })
                .any { it in types } }.mapTo(hashSetOf()) { it.first }

    /** A directly forwarded reference parameter must fit the field receiving it. */
    @Synchronized fun recordArgFieldUse(target: Long, index: Int, owner: String, offset: Long) {
        argFieldUses.getOrPut(target to index) { HashSet() }.note(owner to offset)
    }

    /** 宽度是猜出来的写入(拆分常量写入得到的)：只在字段没有别的读写记录时才用 */
    private val guessedWidths = HashMap<Pair<String, Long>, Int>()
    private val guessedStores = HashMap<Pair<String, Long>, MutableSet<String>>()
    @Synchronized fun recordGuessedFieldStore(owner: String, offset: Long, width: Int, type: String) {
        val key = owner to offset
        if (debug) io.vlinx.logging.Logger.INFO("fact guessed-store $owner+$offset w$width $type")
        if (width > 8) return
        if (guessedWidths[key] == null) { guessedWidths[key] = width; changed = true }
        guessedStores.getOrPut(key) { HashSet() }.note(type)
    }

    @Synchronized fun recordFieldStore(owner: String, offset: Long, width: Int, type: String) {
        val key = owner to offset
        if (debug) io.vlinx.logging.Logger.INFO("fact store $owner+$offset w$width $type")
        // 向量写入(一次写几个字段，16/32 字节)不定字段宽度
        if (width > 8) return
        if (fieldWidths[key] == null) { fieldWidths[key] = width; changed = true }
        // "const"：写入常量(0 可能是 null 也可能是数)；"?"：写入值的类型推断不了
        fieldStores.getOrPut(key) { HashSet() }.note(type)
    }

    /** A word copied from another field keeps its origin, not its provisional type. */
    @Synchronized fun recordFieldCopy(owner: String, offset: Long, sourceOwner: String, sourceOffset: Long) {
        // Copying the same declared slot between objects introduces no type
        // constraint. Recording an unknown store here would make its own type
        // depend on itself and discard independent load evidence (including
        // primitive reads and reference decodes).
        if (owner == sourceOwner && offset == sourceOffset) return
        recordFieldStore(owner, offset, 4, "?")
        fieldStoreSources.getOrPut(owner to offset) { HashSet() }.note(sourceOwner to sourceOffset)
    }

    private val fieldReferenceTypes = HashMap<Pair<String, Long>, MutableSet<String>>()

    /** Positive hub tests on a loaded reference prove possible field values, not stores. */
    @Synchronized fun recordFieldReferenceType(owner: String, offset: Long, type: String) {
        fieldReferenceTypes.getOrPut(owner to offset) { HashSet() }.note(type)
    }

    @Synchronized fun recordFieldLoad(owner: String, offset: Long, width: Int, kind: String) {
        val key = owner to offset
        if (debug) io.vlinx.logging.Logger.INFO("fact load $owner+$offset w$width $kind")
        if (fieldWidths[key] == null) { fieldWidths[key] = width; changed = true }
        fieldLoads.getOrPut(key) { HashSet() }.note(kind)
    }

    @Synchronized fun recordAbstract(owner: String, declaration: String) { abstracts.getOrPut(owner) { HashSet() }.note(declaration) }
    @Synchronized fun recordVirtualAbstract(owner: String, slot: Long, declaration: String) {
        if (virtualAbstracts.record(owner, slot, declaration)) {
            changed = true
            if (debug) io.vlinx.logging.Logger.INFO("fact virtual $owner+$slot $declaration")
        }
    }
    /** 类 → 构造方法声明(从工厂方法还原) */
    /** 类 → 工厂方法 → 构造方法声明：同一个工厂以最后一轮推断的为准(前几轮的形参类型可能还没定) */
    data class AutowiredFieldWrite(val argIndex: Int, val fieldOffset: Long, val width: Int, val valueType: String)
    data class AutowiredLambdaEffect(val targetOwner: String, val writes: List<AutowiredFieldWrite>)
    data class InlinedBeanFactory(
        val targetOwner: String,
        val methodName: String,
        val allocClass: String,
        val thisFieldOffset: Long?,
        val argWrites: List<AutowiredFieldWrite> = emptyList()
    )

    private val autowiredMethodLambdas = HashMap<String, MutableSet<String>>()
    private val autowiredLambdaEffects = HashMap<String, AutowiredLambdaEffect?>()
    private val inlinedBeanFactories = HashMap<Pair<String, String>, InlinedBeanFactory?>()
    private val beanFactoryGenerators = HashMap<String, Pair<String, String>?>()

    @Synchronized fun recordBeanFactoryGenerator(lambdaClass: String, targetOwner: String, methodName: String) {
        val pair = targetOwner to methodName
        if (beanFactoryGenerators.containsKey(lambdaClass)) {
            val prev = beanFactoryGenerators[lambdaClass]
            if (prev != pair) {
                beanFactoryGenerators[lambdaClass] = null
                if (prev != null) changed = true
            }
            return
        }
        beanFactoryGenerators[lambdaClass] = pair
        changed = true
    }

    @Synchronized fun beanFactoryGeneratorMethod(lambdaClass: String, targetOwner: String): String? =
        beanFactoryGenerators[lambdaClass]?.takeIf { it.first == targetOwner }?.second

    @Synchronized fun recordInlinedBeanFactory(
        targetOwner: String,
        methodName: String,
        allocClass: String,
        thisFieldOffset: Long?,
        argWrites: List<AutowiredFieldWrite> = emptyList()
    ) {
        val key = targetOwner to methodName
        val rec = InlinedBeanFactory(targetOwner, methodName, allocClass, thisFieldOffset, argWrites)
        if (inlinedBeanFactories.containsKey(key)) {
            val prev = inlinedBeanFactories[key]
            if (prev != rec) {
                inlinedBeanFactories[key] = null
                if (prev != null) changed = true
            }
            return
        }
        inlinedBeanFactories[key] = rec
        changed = true
    }

    @Synchronized fun inlinedBeanFactory(targetOwner: String, methodName: String): InlinedBeanFactory? =
        inlinedBeanFactories[targetOwner to methodName]

    @Synchronized fun recordAutowiredMethodLambda(methodName: String, lambdaClass: String) {
        if (autowiredMethodLambdas.getOrPut(methodName) { LinkedHashSet() }.add(lambdaClass)) changed = true
    }

    @Synchronized fun recordAutowiredLambdaEffect(lambdaClass: String, effect: AutowiredLambdaEffect?) {
        if (autowiredLambdaEffects.containsKey(lambdaClass)) {
            val existing = autowiredLambdaEffects[lambdaClass]
            if (existing != effect) {
                autowiredLambdaEffects[lambdaClass] = null
                if (existing != null) changed = true
            }
            return
        }
        autowiredLambdaEffects[lambdaClass] = effect
        if (effect != null) changed = true
    }

    @Synchronized fun autowiredMethodLambdas(methodName: String): Set<String> =
        autowiredMethodLambdas[methodName]?.toSet().orEmpty()

    @Synchronized fun autowiredMethodsForLambda(lambdaClass: String): Set<String> =
        autowiredMethodLambdas.entries.filter { lambdaClass in it.value }.mapTo(LinkedHashSet()) { it.key }

    @Synchronized fun autowiredLambdaEffect(lambdaClass: String): AutowiredLambdaEffect? =
        autowiredLambdaEffects[lambdaClass]

    private val constructors = ConstructorDeclarations()
    @Synchronized fun recordConstructor(owner: String, factory: Long, declaration: String, fromFullPipeline: Boolean = false, parameters: List<String> = emptyList()) {
        val previous = constructors.get(owner, factory)
        if (constructors.record(owner, factory, declaration, fromFullPipeline, parameters)) {
            changed = true
            if (debug) io.vlinx.logging.Logger.INFO("fact constructor $owner@$factory ${previous?.hashCode()} -> ${declaration.hashCode()}")
        }
    }
    @Synchronized fun constructorDeclarations(owner: String): Set<String> =
        constructors.forOwner(owner) { memberAccess.constructorModifier(owner, it) }
    private val constructorPrefixes = HashMap<String, HashSet<ConstructorPrefixes.Template>>()
    @Synchronized fun recordConstructorPrefix(owner: String, template: ConstructorPrefixes.Template) {
        if (constructorPrefixes.getOrPut(owner) { HashSet() }.add(template)) changed = true
    }
    @Synchronized fun constructorPrefixes(owner: String): Set<ConstructorPrefixes.Template> =
        constructorPrefixes[owner].orEmpty().toSet()
    private val callerBridges = CallerSensitiveBridges.Members()
    @Synchronized fun recordCallerBridge(owner: String, api: CoreSignature) {
        if (callerBridges.record(owner, api)) changed = true
    }
    @Synchronized fun callerBridgeMembers(owner: String): List<String> = callerBridges.forOwner(owner)
    private val constructorBridges = HashMap<String, String?>()
    @Synchronized fun recordConstructorBridge(owner: String, next: String?) {
        if (!constructorBridges.containsKey(owner)) { constructorBridges[owner] = next; changed = true }
        else check(constructorBridges[owner] == next)
    }
    @Synchronized fun constructorBridgeMembers(owner: String): List<String> =
        (if (constructorBridges.containsKey(owner)) ConstructorSuperChain.members(owner, constructorBridges[owner]) else emptyList()) +
            delegatedConstructors.members(owner)
    private val delegatedConstructors = ConstructorDelegation.Bridges()
    @Synchronized fun recordDelegatedConstructor(owner: String, target: Long, next: String, parent: String, params: List<String>) {
        if (delegatedConstructors.record(owner, target, next, parent, params)) changed = true
    }
    /** 要由核心流水线整体输出成构造方法的工厂方法 → 类 */
    private val coreConstructors = HashMap<Long, String>()
    @Synchronized fun recordCoreConstructor(factory: Long, owner: String, requiresFullBody: Boolean = true) {
        if (coreConstructors.put(factory, owner) == null) changed = true
        // Discovery for an unresolved ABI is provisional. Only a native body
        // that exceeds the simple model invalidates that model. This promotion
        // must still happen if the factory was already discovered provisionally.
        if (requiresFullBody && constructors.requireFull(owner, factory)) changed = true
    }
    @Synchronized fun coreConstructorOwner(factory: Long): String? = coreConstructors[factory]
    @Synchronized fun isConstructorTarget(owner: String, target: Long): Boolean =
        coreConstructors[target] == owner || constructors.get(owner, target) != null
    @Synchronized fun coreConstructorFactories(): Set<Long> = coreConstructors.keys.toSet()
    // Access belongs to the reconstructed native operation, not the original
    // Java visibility (inlining can move an operation across package boundaries).
    private val memberAccess = ReconstructedMemberAccess()
    @Synchronized fun recordMethodAccess(target: Long, owner: String, caller: String) {
        if (memberAccess.method(target, owner, caller)) changed = true
    }
    @Synchronized fun methodAccess(target: Long): String = memberAccess.methodModifier(target)
    @Synchronized fun recordConstructorAccess(owner: String, parameters: List<String>, caller: String) {
        if (memberAccess.constructor(owner, parameters, caller)) changed = true
    }
    @Synchronized fun constructorAccess(owner: String, parameters: List<String>): String =
        memberAccess.constructorModifier(owner, parameters)
    @Synchronized fun recordFieldAccess(receiver: String, offset: Long, caller: String) {
        if (memberAccess.field(receiver, offset, caller)) changed = true
    }
    @Synchronized fun fieldAccess(owner: String, offset: Long): String =
        memberAccess.fieldModifier(owner, offset) { receiver, off -> field(receiver, off)?.first }
    @Synchronized fun allocationAccess(owner: String): String =
        memberAccess.allocationModifier(owner) { child, parent -> Hubs.of(binary).isSubtype(child, parent) }
    @Synchronized fun recordNoArgNew(owner: String, caller: String = owner) {
        if (noArgNew.add(owner)) changed = true
        if (memberAccess.allocation(owner, caller)) changed = true
    }

    private fun common(ts: Collection<String>): String? = common(binary, ts)

    /** Null proves reference use, but supplies no concrete class for field access. */
    @Synchronized fun hasNullArgument(target: Long, index: Int): Boolean = ArgumentFlow.observed(target to index,
        { key -> if (key in nullArgs) setOf("null") else emptySet() }, { argSources[it].orEmpty() }).isNotEmpty()

    /** 实参位置 index 上所有调用处实参类型的公共父类型 */
    @Synchronized fun observedArgType(target: Long, index: Int): String? = common(ArgumentFlow.observed(target to index,
        { (method, slot) -> args[method]?.get(slot).orEmpty() }, { argSources[it].orEmpty() }))

    @Synchronized fun argType(target: Long, index: Int): String? {
        val observed = ArgumentFlow.observed(target to index,
            { (method, slot) -> args[method]?.get(slot).orEmpty() }, { argSources[it].orEmpty() })
        if (observed.isNotEmpty()) return common(observed)
        // Null-only callers supply no concrete type. Independently established field
        // declarations constrain a forwarded parameter without inventing an observation.
        val bounds = ArgumentFlow.observed(target to index,
            { key -> argFieldUses[key].orEmpty().mapNotNull { (owner, offset) -> field(owner, offset)?.second }
                .filter { it !in PRIMITIVE && it !in setOf("?", "ref?", "null", "const", "any") } },
            { argSources[it].orEmpty() })
        if (bounds.isNotEmpty()) return ArgumentFlow.constrainedType(bounds) { a, b -> Hubs.of(binary).isSubtype(a, b) }
        val declared = ArgumentFlow.declaredReferences(target to index,
            { (method, slot) -> Signatures.declaredReferenceParameter(binary, method, slot) },
            { argSources[it].orEmpty() }) ?: return null
        return common(declared)
    }
    @Synchronized fun returnType(target: Long): String? {
        val forwarded = returnParameters[target].orEmpty().map { index ->
            val type = argType(target, index)
            if (hasNullArgument(target, index) && type in PRIMITIVE) return null
            type ?: if (hasNullArgument(target, index)) "java.lang.Object" else return null
        }
        return common(returns[target].orEmpty() + forwarded)
    }

    /**
     * 字段：沿接收者的父类链找登记过的同一偏移(字段属于链上某个类，所有子类共享同一偏移)。
     * 返回 (声明所在类, 类型)。声明所在类取登记过的最上层接收者类型。
     */
    /** 已知的字段宽度(按类或其父类上的记录) */
    @Synchronized fun widthAt(cls: String, offset: Long): Int? {
        val hubs = Hubs.of(binary)
        return fieldWidths.entries.filter { (k, w) -> k.second == offset && w <= 8 && (hubs.isSubtype(cls, k.first) || hubs.isSubtype(k.first, cls)) }.map { it.value }.distinct().singleOrNull()
    }

    /** 引用写入或读取后的解码证明引用槽；不要求先推导出该引用的具体类。 */
    @Synchronized fun fieldHasReferenceAccess(receiver: String, offset: Long): Boolean {
        val hubs = Hubs.of(binary)
        val keys = fieldWidths.keys.filter { (o, off) -> off == offset && (hubs.isSubtype(receiver, o) || hubs.isSubtype(o, receiver)) }
        return ReferenceFieldTypes.referenceStorage(keys.map { fieldWidths.getValue(it) }.toSet(),
            keys.flatMap { fieldStores[it].orEmpty() }, keys.flatMap { fieldLoads[it].orEmpty() }.toSet())
    }

    @Synchronized fun field(receiver: String, offset: Long): Pair<String, String>? {
        return fieldQueries.resolve(receiver to offset, false) { field0(receiver, offset) }
    }

    private fun field0(receiver: String, offset: Long): Pair<String, String>? {
        val hubs = Hubs.of(binary)
        val real = fieldWidths.keys.filter { (o, off) -> off == offset && (hubs.isSubtype(receiver, o) || hubs.isSubtype(o, receiver)) }
        // 没有真实的读写记录：用拆分常量写入时猜出的记录
        val guessed = real.isEmpty()
        val related = if (!guessed) real else guessedWidths.keys.filter { (o, off) -> off == offset && (hubs.isSubtype(receiver, o) || hubs.isSubtype(o, receiver)) }
        if (related.isEmpty()) {
            // Complete, layout-bound reflection record in DynamicHub$ReflectionMetadata can prove
            // a declared field before any constructor/field store has been analyzed
            // (e.g. `Pet.visits` loaded in `Pet.addVisit` before `Pet_constructor` runs, or
            // `@ConfigurationProperties` record fields instantiated via reflection).
            if (Signatures.isUserClass(binary, receiver)) {
                val enc = EncodedReflectionSignatures.of(binary)
                for (sup in hubs.superChain(receiver)) {
                    if (sup == "java.lang.Object" || !Signatures.isUserClass(binary, sup)) break
                    enc.fieldReferenceType(sup, offset)?.let { return sup to it }
                    for (w in intArrayOf(1, 2, 4, 8)) {
                        enc.fieldPrimitiveType(sup, offset, w)?.let { return sup to it }
                    }
                }
            }
            return null
        }
        val owners = related.map { it.first }
        // 必须有一个已记录的接收者类型是其余接收者的父类，才有共同字段声明的证据。
        val top = owners.firstOrNull { o -> owners.all { hubs.isSubtype(it, o) } } ?: return null
        // 一旦父类上已有这个字段的访问证据，所有子类访问的都是同一声明。
        // 不能只按当前接收者所在的分支定类型，否则两个兄弟类会给父类字段推导出不同声明。
        val keys = (if (guessed) guessedWidths else fieldWidths).keys.filter { (o, off) -> off == offset && hubs.isSubtype(o, top) }
        val width = keys.map { (if (guessed) guessedWidths else fieldWidths).getValue(it) }.distinct().singleOrNull() ?: return null
        val stored = keys.flatMap { (if (guessed) guessedStores[it] else fieldStores[it]).orEmpty() } +
            keys.flatMap { storedParameterTypes(it) } +
            keys.flatMap { fieldStoreSources[it].orEmpty() }.mapNotNull { (owner, off) -> field(owner, off)?.second }
        val possible = keys.flatMap { fieldReferenceTypes[it].orEmpty() }.toSet()
        val loads = keys.flatMap { fieldLoads[it].orEmpty() }.toSet()
        val uses = keys.flatMap { fieldUses[it].orEmpty() }.toSet()
        // A positive branch names one possible value, not all values of the
        // field. A complete reflection declaration bounds both branches; a
        // call parameter observed on only one branch cannot replace it.
        val declared = if (!guessed && width == 4 && ("ref" in loads || stored.any { it !in PRIMITIVE && it !in setOf("?", "const", "ref?") }))
            EncodedReflectionSignatures.of(binary).fieldReferenceType(top, offset) else null
        val declaredPrim = if (!guessed && width in setOf(1, 2, 4, 8) && "ref" !in loads) {
            val enc = EncodedReflectionSignatures.of(binary)
            hubs.superChain(top)
                .takeWhile { it != "java.lang.Object" && Signatures.isUserClass(binary, it) }
                .firstNotNullOfOrNull { sup -> enc.fieldPrimitiveType(sup, offset, width) }
        } else null
        val type = declaredPrim?.takeIf {
                when (it) {
                    // GraalVM may emit `movsx` (`sext`) for 1-byte boolean loads (0/1 sign-extends identically to zero-extend).
                    // Trust layout-bound DynamicHub$ReflectionMetadata unless an explicit non-boolean store contradicts it.
                    "boolean" -> stored.all { s -> s in setOf("?", "const", "int", "boolean") }
                    "byte" -> stored.all { s -> s in setOf("?", "const", "int", "byte") }
                    "char" -> "sext" !in loads && stored.all { s -> s in setOf("?", "const", "int", "char") }
                    "short" -> stored.all { s -> s in setOf("?", "const", "int", "short") }
                    "int" -> "fp" !in loads && stored.all { s -> s in setOf("?", "const", "int") }
                    "float" -> stored.all { s -> s in setOf("?", "const", "float") }
                    "long" -> "fp" !in loads && stored.all { s -> s in setOf("?", "const", "int", "long") }
                    "double" -> stored.all { s -> s in setOf("?", "const", "double") }
                    else -> false
                }
            }
            ?: fieldType(width, stored, loads, uses)
            ?: IntegerFieldUses.fieldType(width, stored, loads, uses)
            ?: declared
            ?: ReferenceFieldTypes.fromUses(width, stored, loads, uses)
            ?: uses.singleOrNull()?.takeIf {
                width == 4 && "ref" in loads && stored.all { s -> s in setOf("?", "const", "ref?") } &&
                    (RuntimeDependencies.contains(binary, it) || hubs.isInterface(it) == true)
            }
            ?: (if (width == 4 && "ref" in loads && possible.isNotEmpty()) "java.lang.Object" else null)
            ?: run {
            // This is an access contract, not evidence of a named runtime class.
            // Do not replace unresolved stores/copies or nominal uses with a shape.
            if (guessed || width != 4 || "ref" !in loads || stored.isNotEmpty() || uses.isNotEmpty() ||
                keys.any { !fieldStoreSources[it].isNullOrEmpty() || !guessedStores[it].isNullOrEmpty() }) return null
            // A native reference read plus a complete, layout-bound reflection
            // record can prove the original class where shape alone cannot.
            EncodedReflectionSignatures.of(binary).fieldReferenceType(top, offset)?.let { return top to it }
            if (RuntimeDependencies.contains(binary, top)) return null
            val slots = structural.slots(keys) ?: return null
            if (slots.any { it.getter in nativeMethodNames }) return null
            val name = StructuralFields.name(top, offset)
            if (hubs.hub(name) != null) return null
            name.also { structuralTypes[it] = keys }
        }
        val bounded = ReferenceFieldTypes.withPossibleValues(type, possible, ::common) ?: return null
        // When a complete layout-bound reflection record declares a supertype (e.g. `java.util.List` / `java.util.Set`
        // for `@OneToMany` / `@ManyToMany` entity collections initialized to `new ArrayList()` / `new LinkedHashSet()`),
        // preserve the binary-proved declared field type so field name, annotations, and generic signature bind cleanly.
        val resolved = if (declared != null && declared != bounded && hubs.isSubtype(bounded, declared)) {
            declared
        } else bounded
        return top to resolved
    }

    /**
     * 字段类型只由写入的值定：没见过类型确定的写入就不定(宁缺勿错)。只写过常量时，
     * 8 字节按 long、4 字节按 int(读出后当引用解码的除外)。窄字段靠写入值的类型，
     * 或读取时的符号扩展(零扩展的读取也可能是 short/byte 与掩码合并后的读取，不单凭它定)。
     * 单字节整数写入可用 byte 保留存储位；这不声称恢复了原始 boolean/byte 声明。
     */
    private fun fieldType(width: Int, stored: List<String>, loads: Set<String>, uses: Set<String> = emptySet()): String? {
        // 类型推断不了的写入("?"，多是依赖参数或字段自身类型的环)：还有类型确定的写入就按那些定，全是不定的则不定
        if ("?" in stored && stored.none { it != "?" && it != "const" && it != "ref?" }) return null
        // 未定类型的引用写入：只要还有类型确定的引用写入，就按那些定；全是未定的则不定
        if ("ref?" in stored && stored.none { it !in PRIMITIVE && it != "const" && it != "ref?" && it != "?" }) return null
        val real = stored.filter { it != "const" && it != "ref?" && it != "?" }
        val refs = real.filter { it !in PRIMITIVE }
        if (refs.isNotEmpty()) return if (width == 4 && refs.size == real.size) common(refs) else null
        if ("ref" in loads) return null
        // 从没被代码写过、只被读：对象都在镜像堆里(构建时创建，比如枚举常量)。4/8 字节按 int/long
        if ("fp" in loads) {
            val t = when (width) { 4 -> "float"; 8 -> "double"; else -> return null }
            return if (real.all { it == t }) t else null
        }
        if (stored.isEmpty() && loads.isNotEmpty()) return when (width) { 4 -> "int"; 8 -> "long"; else -> null }
        if (real.isEmpty() && "const" !in stored) return null
        val prims = real.toSet()
        return when (width) {
            8 -> if (prims.isEmpty() || prims.all { it == "long" || it == "int" }) "long" else if (prims == setOf("double")) "double" else null
            4 -> if (prims.isEmpty() || prims.all { it == "int" }) "int" else if (prims == setOf("float")) "float" else null
            // 窄字段：写入值多是 int(Java 写入前的转换)。读取时做了符号扩展的一定是有符号类型(char/boolean 不会被符号扩展)；
            // 读出后传给 char/boolean 形参(包括拼接配方里的 C/Z)的就是那个类型
            2 -> when { prims == setOf("char") -> "char"; prims == setOf("short") -> "short"
                prims.all { it == "int" } && "sext" in loads && "char" !in uses -> "short"
                prims.all { it == "int" } && "sext" !in loads && uses == setOf("char") -> "char"; else -> null }
            1 -> when { prims == setOf("boolean") -> "boolean"; prims == setOf("byte") -> "byte"
                prims.all { it == "int" } && "sext" in loads && "boolean" !in uses -> "byte"
                prims.all { it == "int" } && "sext" !in loads && uses == setOf("boolean") -> "boolean"
                // A byte retains the low eight bits of integer and constant
                // one-byte stores. Read extensions retain their signed/unsigned
                // meaning; constants 0/1 alone do not prove a boolean declaration.
                stored.isNotEmpty() && stored.all { it == "const" || it == "int" } && "boolean" !in uses -> "byte"
                else -> null }
            else -> null
        }
    }

    /** 全部字段声明：类 → (偏移 → 类型) */
    @Synchronized fun fieldDeclarations(): Map<String, Map<Long, String>> {
        val out = HashMap<String, HashMap<Long, String>>()
        for ((owner, off) in fieldWidths.keys + guessedWidths.keys) {
            val (decl, type) = field(owner, off) ?: continue
            out.getOrPut(decl) { HashMap() }[off] = type
        }
        return out
    }

    /** 以 owner 或其父类为接收者访问过这个偏移 */
    @Synchronized fun hasField(owner: String, offset: Long): Boolean {
        val hubs = Hubs.of(binary)
        return (fieldWidths.keys + guessedWidths.keys).any { (o, off) -> off == offset && hubs.isSubtype(owner, o) }
    }

    @Synchronized fun abstractDeclarations(owner: String): Set<String> = abstracts[owner].orEmpty() + virtualAbstracts.forOwner(owner)
    private val samArgTypes = HashMap<Pair<String, String>, List<String>>()
    @Synchronized fun recordSamArgTypes(owner: String, methodName: String, argTypes: List<String>) {
        if (argTypes.isEmpty() || argTypes.all { it == "java.lang.Object" }) return
        val key = owner to methodName
        val prev = samArgTypes[key]
        if (prev == argTypes) return
        val merged = if (prev == null || prev.size != argTypes.size) argTypes else prev.zip(argTypes).map { (a, b) ->
            when {
                a == b -> a
                a == "java.lang.Object" -> b
                b == "java.lang.Object" -> a
                else -> common(binary, listOf(a, b)) ?: "java.lang.Object"
            }
        }
        if (merged != prev) { samArgTypes[key] = merged; changed = true }
    }
    @Synchronized fun samArgTypes(owner: String, methodName: String): List<String>? = samArgTypes[owner to methodName]

    @Synchronized fun needsNoArgConstructor(owner: String): Boolean {
        val hubs = Hubs.of(binary)
        return noArgNew.any { hubs.isSubtype(it, owner) }
    }

    companion object {
        val PRIMITIVE = setOf("int", "long", "short", "byte", "char", "boolean", "double", "float")
        private val cache = java.util.WeakHashMap<BinaryFile, ProgramFacts>()
        fun of(binary: BinaryFile): ProgramFacts = synchronized(cache) { cache.getOrPut(binary) { ProgramFacts(binary) } }
        fun fieldName(offset: Long) = "f_" + offset.toString(16)

        /** 一组类型的公共类型：基本类型只接受 int 并入 long；引用取最近公共父类型 */
        fun common(binary: BinaryFile, ts: Collection<String>): String? {
            val set = ts.toSet()
            if (set.isEmpty()) return null
            if (set.size == 1) return set.single()
            if (set.all { it in PRIMITIVE }) return if (set == setOf("int", "long")) "long" else null
            if (set.any { it in PRIMITIVE }) return null
            // 引用数组：元素类型的公共父类型(Java 数组协变)
            if (set.all { it.endsWith("[]") && it.removeSuffix("[]") !in PRIMITIVE && !it.removeSuffix("[]").endsWith("[]") })
                return common(binary, set.map { it.removeSuffix("[]") })?.let { "$it[]" }
            if (set.any { it.endsWith("[]") }) return null
            return Hubs.of(binary).commonSupertype(set)
        }
    }
}
