package io.vlinx.image.analyzer.core

import io.vlinx.image.analyzer.binfile.BinaryFile
import io.vlinx.image.analyzer.meta.svm.SVMMethodMapping
import io.vlinx.logging.Logger

/**
 * 正式输出之前，对全部用户方法跑核心流水线(结果丢弃)，让每个方法登记它看得到的类型事实
 * (ProgramFacts)。一轮里有新事实就再跑一轮，直到不再变化(最多 MAX_ROUNDS 轮)。
 */
internal object CoreProgram {
    private const val MAX_ROUNDS = 6

    /** 正在分析的程序(类声明输出时查 hub 与字段事实) */
    @Volatile var active: BinaryFile? = null
        private set
    /** CLI 模式（如 --auto-classpath / --runtime-classpath / --spring-boot / --emit-project）可自动开启核心流水线，无需手动设置 NIA_CORE_EMIT=1 */
    @Volatile var cliEnabled: Boolean = false
    fun isEnabled(): Boolean = System.getenv("NIA_CORE_EMIT") == "1" || (cliEnabled && System.getenv("NIA_CORE_EMIT") != "0")
    private val enumBodies = HashMap<String, List<String>>()
    private val enumStaticBodies = HashMap<String, List<String>>()
    private val enumStaticNames = HashMap<String, List<String>>()
    private val cachedEmissions = java.util.WeakHashMap<BinaryFile, HashMap<Long, String>>()

    fun cachedEmission(binary: BinaryFile, address: Long): String? =
        synchronized(cachedEmissions) { cachedEmissions[binary]?.get(address) }

    fun prepare(binary: BinaryFile, methods: List<SVMMethodMapping.MethodInfo>) =
        TargetAbi.withAbi(TargetAbi.of(binary)) { prepareInternal(binary, methods) }

    private fun prepareInternal(binary: BinaryFile, methods: List<SVMMethodMapping.MethodInfo>) {
        active = binary
        enumBodies.clear(); enumStaticBodies.clear(); enumStaticNames.clear()
        synchronized(cachedEmissions) { cachedEmissions.remove(binary) }
        val facts = ProgramFacts.of(binary)
        val hubs = Hubs.of(binary)
        val selected = methods.mapTo(hashSetOf()) { it.address }
        val unresolvedVirtual = methods.filter { it.address in hubs.virtualMethods &&
            Signatures.at(binary, it.address)?.params?.any { type -> type == "?" } == true
        }.mapTo(hashSetOf()) { it.address }
        // A selected implementation can be invoked through an independently
        // typed interface method inherited by the same image object. Analyze
        // those native bodies for facts, even when the output filter excludes
        // their classes. Sharing a holder is only a discovery rule: arguments
        // transfer solely through the actual calls proved by the core pipeline.
        val contexts = if (unresolvedVirtual.isEmpty()) emptyList() else hubs.allHubs().asSequence()
            .map { hubs.vtable(it).values }.filter { table -> table.any { it in unresolvedVirtual } }
            .flatten().distinct().filter { it !in selected }.filter { address ->
                Signatures.declaredSignature(binary, address)?.params?.any {
                    it !in ProgramFacts.PRIMITIVE && it !in setOf("?", "void")
                } == true
            }.mapNotNull { binary.svmMapping().getMethodInfo(it) }.toList()
        if (contexts.isNotEmpty()) Logger.INFO("core declaration contexts: ${contexts.size} native interface methods")
        val factMethods = (methods + contexts).distinctBy { it.address }.toMutableList()
        val contextAddresses = factMethods.mapTo(hashSetOf()) { it.address }
        val callbackTypes = methods.filter { it.address in unresolvedVirtual }.mapTo(hashSetOf()) { it.className }
        val mappedByOwner by lazy { binary.svmMapping().getMappedMethods().values
            .filter { Signatures.isUserClass(binary, it.className) }.groupBy { it.className } }
        val reflected = ReflectedConstructorBodies.of(binary)
        for (cls in hubs.allHubs().asSequence().map { it.name }.filter { Signatures.isUserClass(binary, it) }.distinct()) {
            reflected.registerInto(cls, facts)
        }
        for (round in 1..MAX_ROUNDS) {
            facts.beginRound()
            var emitted = 0
            val roundEmissions = HashMap<Long, String>(factMethods.size * 2)
            for (info in factMethods) {
                val method = binary.getCoreMethod(info.address, info.qualifiedName)
                method.name = info.qualifiedName
                if (info.methodName == "main" && !info.className.startsWith("com.oracle.svm.") && !info.className.startsWith("org.graalvm.")) method.javaMain = true
                val code = CorePipeline(method, quiet = true).emit()
                if (code != null) {
                    emitted++
                    roundEmissions[info.address] = code
                }
            }
            // 构造方法体有运算的用户类构造工厂：按构造方法输出，结果登记到类声明
            for (factory in facts.coreConstructorFactories()) {
                val method = binary.getCoreMethod(factory)
                binary.svmMapping().getMethodInfo(factory)?.let { method.name = it.qualifiedName }
                CorePipeline(method, quiet = true).emit()
            }
            // Image-held references can name classes with no surviving methods.
            // Discover them before ProgramAnalyzer closes the type dependencies
            // and before any class declaration is emitted.
            val enums = Enums.of(binary)
            val hubs = Hubs.of(binary)
            // A reference field need not have a runtime store: enum instances
            // and their arrays can already exist in the image. Read only slots
            // independently proven to be compressed references by native uses.
            for (owner in facts.accessedFieldOwners().mapNotNull(enums::declarationOf).distinct())
                for (constant in enums.info(owner)?.takeUnless { it.runtime }?.constants.orEmpty())
                    recordImageReferenceFields(binary, constant.offset, constant.runtimeType)
            val fields = facts.fieldDeclarations()
            for (owner in fields.keys.mapNotNull(enums::declarationOf).distinct()) {
                for (constant in enums.info(owner)?.takeUnless { it.runtime }?.constants.orEmpty()) {
                    for (cls in hubs.superChain(constant.runtimeType))
                        for ((off, type) in fields[cls].orEmpty()) heapLiteral(binary, constant.offset + off, type)
                }
            }
            // Follow image object fields to a fixed point before collecting
            // output class dependencies. A cycle is one identity, not recursion.
            val visited = HashSet<Long>()
            while (visited.size < 4096) {
                val (obj, cls) = facts.heapObjects().entries.firstOrNull { it.key !in visited } ?: break
                visited.add(obj)
                recordImageReferenceFields(binary, obj, cls)
                val currentFields = facts.fieldDeclarations()
                val home = StaticFields.mainOwner(binary) ?: cls
                facts.recordNoArgNew(cls, home)
                for (owner in hubs.superChain(cls))
                    for ((off, type) in currentFields[owner].orEmpty()) {
                        facts.recordFieldAccess(owner, off, home)
                        heapLiteral(binary, obj + off, type)
                    }
            }
            // An object storing a selected callback can supply its invocation
            // arguments outside the output scope. Also inspect objects actually
            // allocated by that holder's methods which capture the holder. Do
            // not recursively walk every reverse field edge into the framework.
            // These edges select native bodies only; they never assert an ABI
            // type or transfer arguments without a proved call.
            val holders = facts.ownersStoring(callbackTypes)
            val holderMethods = holders.flatMap { mappedByOwner[it].orEmpty() }
            val allocated = facts.allocatedTypes(holderMethods.mapTo(hashSetOf()) { it.address })
            val captures = facts.ownersStoring(holders).intersect(allocated)
            // An argument producer need not store the callback anywhere. Follow
            // actual call-result dependencies through unchanged wrapper inputs;
            // only native bodies provide its allocation/field/return facts.
            val consumerAddresses = facts.callbackConsumers(callbackTypes)
            // A wrapper can inline the callback rather than issue a surviving
            // call to its standalone body. Its actual argument producers still
            // supply the carrier's native layout evidence.
            val producers = facts.argumentProducers(unresolvedVirtual + consumerAddresses)
                .mapNotNull { binary.svmMapping().getMethodInfo(it) }
                .filter { Signatures.isUserClass(binary, it.className) }
            val consumers = consumerAddresses
                .mapNotNull { binary.svmMapping().getMethodInfo(it) }
                .filter { Signatures.isUserClass(binary, it.className) }
            val signatureDeps = facts.signatureDependencies()
                .mapNotNull { binary.svmMapping().getMethodInfo(it) }
                .filter { Signatures.isUserClass(binary, it.className) && !RuntimeDependencies.contains(binary, it.className) }
            val addedDeps = signatureDeps.distinctBy { it.address }.sortedBy { it.address }
                .filter { contextAddresses.add(it.address) }
            val added = (holderMethods + captures.flatMap { mappedByOwner[it].orEmpty() } + producers + consumers)
                .distinctBy { it.address }.sortedBy { it.address }
                .filter { contextAddresses.add(it.address) }
            if (addedDeps.isNotEmpty()) {
                factMethods.addAll(0, addedDeps)
                Logger.INFO("core signature dependencies: ${addedDeps.size} native methods from ${addedDeps.map { it.className }.distinct()}")
            }
            if (added.isNotEmpty()) {
                factMethods.addAll(added)
                Logger.INFO("core callback contexts: ${added.size} native methods from ${added.map { it.className }.distinct()}")
            }
            Logger.INFO("core facts round $round: ${factMethods.size} methods, $emitted emitted, ${if (facts.changed || added.isNotEmpty() || addedDeps.isNotEmpty()) "new facts" else "stable"}")
            if (!facts.changed && added.isEmpty() && addedDeps.isEmpty()) {
                synchronized(cachedEmissions) { cachedEmissions[binary] = roundEmissions }
                break
            }
        }
        // 构造方法没有单独的输出位置：最后再跑一遍，把退回原因记进日志
        for (factory in facts.coreConstructorFactories()) {
            val method = binary.getCoreMethod(factory)
            binary.svmMapping().getMethodInfo(factory)?.let { method.name = it.qualifiedName }
            if (CorePipeline(method).emit() != null) Logger.INFO("  core pipeline emitted constructor ${method.name}")
        }
        registerAotSupplierReflectedConstructors(binary, facts, reflected, factMethods)
    }

    /**
     * Recovers reflected non-empty user constructors whose body was completely inlined into a same-package
     * Spring AOT `*__BeanDefinitions$$Lambda` `ThrowingBiFunction` supplier (e.g. `ReactiveController(MeterRegistry)`
     * creating a Micrometer `Counter` inside `ReactiveController__BeanDefinitions$$Lambda.applyWithException`):
     * emits the reflected constructor signature from `DynamicHub$ReflectionMetadata` delegating directly to
     * the decompiled binary supplier lambda and copying all proved instance fields (zero fabrication).
     */
    private fun registerAotSupplierReflectedConstructors(
        binary: BinaryFile,
        facts: ProgramFacts,
        reflected: ReflectedConstructorBodies,
        factMethods: List<SVMMethodMapping.MethodInfo>
    ) {
        if (!RuntimeDependencies.contains(binary, "org.springframework.beans.factory.aot.AutowiredArguments")) return
        val mapping = binary.svmMapping()
        val hubs = Hubs.of(binary)
        val enums = Enums.of(binary)
        val encoded = EncodedReflectionConstructors.of(binary)
        val emittedAddrs = synchronized(cachedEmissions) { cachedEmissions[binary]?.keys.orEmpty().toSet() }
        val mappedCtorsByClass = mapping.getMappedMethods().values.filter { it.methodName == "<init>" }.groupBy { it.className }
        val supplierLambdas = factMethods.filter { mi ->
            mi.methodName == "applyWithException" &&
                mi.address in emittedAddrs &&
                LambdaNames.hasOwnerSuffixLambda(mi.className, "__BeanDefinitions") &&
                "org.springframework.util.function.ThrowingBiFunction" in hubs.interfacesOf(mi.className)
        }
        if (supplierLambdas.isEmpty()) return
        val fieldsByOwner = facts.fieldDeclarations()
        for (hub in hubs.allHubs()) {
            val cls = hub.name
            if (!Signatures.isUserClass(binary, cls) || RuntimeDependencies.contains(binary, cls)) continue
            if (hubs.isInterface(cls) == true || hubs.isAbstract(cls) == true || enums.info(cls) != null) continue
            if (mappedCtorsByClass[cls]?.isNotEmpty() == true) continue
            if (reflected.constructorsFor(cls).isNotEmpty()) continue
            val rctors = encoded.forClass(cls)?.filter { it.parameters.isNotEmpty() }.orEmpty()
            if (rctors.isEmpty()) continue
            val pkg = cls.substringBeforeLast('.', "")
            val simpleName = cls.substringAfterLast('.')
            val matchingSupplier = supplierLambdas.firstOrNull { sm ->
                sm.className.substringBeforeLast('.', "") == pkg &&
                    LambdaNames.isLambdaOf(sm.className.substringAfterLast('.'), "${simpleName}__BeanDefinitions") &&
                    run {
                        val next = mapping.getNextMethodAddr(sm.address).let { if (it > sm.address) it else sm.address + 4096L }
                        mapping.getInlineStacksForRange(sm.address, next).values.any { stk ->
                            stk.any { f -> f.className == cls && f.methodName == "<init>" }
                        }
                    }
            } ?: continue
            val supplierCls = matchingSupplier.className
            facts.recordNoArgNew(supplierCls, cls)
            val ownFields = fieldsByOwner[cls].orEmpty().keys.sorted()
            for ((idx, rc) in rctors.withIndex()) {
                val paramTypes = rc.parameters.map { it.type }
                val access = if (rc.isPublic) "public " else ""
                facts.recordConstructorAccess(cls, paramTypes, access)
                val pNames = rc.parameters.mapIndexed { i, p -> p.name?.takeIf { it.isNotBlank() } ?: "arg$i" }
                val paramsText = rc.parameters.mapIndexed { i, p ->
                    val anns = if (p.annotations.isEmpty()) "" else p.annotations.joinToString(" ") + " "
                    val pType = p.type.replace('$', '.')
                    "$anns$pType ${pNames[i]}"
                }.joinToString(", ")
                val throwsClause = if (rc.exceptions.isEmpty()) "" else " throws ${rc.exceptions.joinToString(", ") { it.replace('$', '.') }}"
                val annPrefix = if (rc.annotations.isEmpty()) "" else rc.annotations.joinToString("\n") + "\n"
                val argArray = pNames.joinToString(", ")
                val copyLines = ownFields.joinToString("\n") { off ->
                    val fn = enums.fieldName(cls, off)
                    "        this.$fn = __init.$fn;"
                }
                val body = buildString {
                    append(annPrefix)
                    append("$simpleName($paramsText)$throwsClause {\n")
                    append("    try {\n")
                    append("        $cls __init = (($cls) new $supplierCls().applyWithException(null, org.springframework.beans.factory.aot.AutowiredArguments.of(new java.lang.Object[]{$argArray})));\n")
                    if (copyLines.isNotEmpty()) append("$copyLines\n")
                    append("    } catch (java.lang.Throwable __t) {\n")
                    append("        throw new java.lang.RuntimeException(__t);\n")
                    append("    }\n")
                    append("}")
                }
                val syntheticTarget = -0x530000L - (cls.hashCode().toLong() and 0xFFFFFL) * 16L - idx
                facts.recordConstructor(cls, syntheticTarget, body, fromFullPipeline = true, parameters = paramTypes)
                Logger.INFO("AotSupplierReflectedConstructor recovered $cls(${paramTypes.joinToString()}) via $supplierCls")
            }
        }
    }

    private fun recordImageReferenceFields(binary: BinaryFile, obj: Long, cls: String) {
        val facts = ProgramFacts.of(binary)
        val statics = StaticFields.of(binary)
        for ((off, width, reference) in facts.accessedFields(cls)) {
            if (!reference || width != 4) continue
            val slot = obj + off
            val target = try { (binary.readIntFromHeap(slot).toLong() and 0xffffffffL) * 8 }
                catch (t: Throwable) { continue }
            if (target == 0L) continue // Null supplies no concrete reference type.
            val field = StaticFields.Field(slot, StaticFields.Kind.OBJECT, "")
            val type = statics.initialType(field)?.takeUnless { it == "?" }
                ?: binary.heapObjectClassName(target)?.takeIf { Hubs.of(binary).isUser(it) }
                ?: continue
            facts.recordFieldStore(cls, off, width, type)
        }
    }

    /** 将枚举常量匿名类的已还原方法放回常量体，不能生成一个 extends Enum 的普通类。 */
    fun collectEnumBodies(results: List<io.vlinx.image.analyzer.ProgramAnalyzer.ClassResult>): Set<String> {
        val binary = active ?: return emptySet()
        val enums = Enums.of(binary)
        enumBodies.clear(); enumStaticBodies.clear(); enumStaticNames.clear()
        for (r in results) {
            val owner = enums.declarationOf(r.className)?.takeIf { it != r.className } ?: continue
            val info = enums.info(owner) ?: continue
            if (info.constants.none { it.runtimeType == r.className }) continue
            val methods = r.methods.filter { it.info.methodName !in setOf("<init>", "<clinit>") }
            if (methods.any { it.result?.fromCore != true })
                throw CorePipeline.Unsupported("enum constant methods not fully recovered: ${r.className}")
            if (info.runtime) {
                val statics = r.methods.filter { it.info.methodName == "<clinit>" ||
                    it.info.methodName != "<init>" && Signatures.at(binary, it.info.address)?.isStatic == true }
                if (statics.any { it.result?.fromCore != true })
                    throw CorePipeline.Unsupported("enum subclass static methods not fully recovered: ${r.className}")
                enumStaticBodies[r.className] = statics.map { it.result!!.javaCode }
                enumStaticNames[r.className] = statics.filter { it.info.methodName != "<clinit>" }.map { it.info.methodName }
                enumBodies[r.className] = methods.filter { it !in statics }.map { it.result!!.javaCode }
            } else enumBodies[r.className] = methods.map { it.result!!.javaCode }
        }
        // Devirtualization can remove every vtable call. The constant bodies
        // still prove their shared contract, which calls through the enum's
        // nameable declaration need even when resolveVirtual never ran.
        val byClass = results.associateBy { it.className }
        val facts = ProgramFacts.of(binary)
        for (owner in enumBodies.keys.mapNotNull(enums::declarationOf).distinct()) {
            val info = enums.info(owner) ?: continue
            val implementations = info.constants.map { constant ->
                byClass[constant.runtimeType]?.methods.orEmpty()
                    .filter { it.result?.fromCore == true && it.info.methodName !in setOf("<init>", "<clinit>") }
                    .mapNotNull { Signatures.at(binary, it.info.address) }.filter { !it.isStatic }
            }
            fun same(a: CoreSignature, b: CoreSignature) =
                a.name == b.name && a.params == b.params && a.returnType == b.returnType
            val inherited = Hubs.of(binary).superChain(owner).flatMap { type ->
                byClass[type]?.methods.orEmpty().mapNotNull { Signatures.at(binary, it.info.address) }
            }
            for (sig in implementations.firstOrNull().orEmpty()) {
                if (implementations.any { methods -> methods.none { same(sig, it) } } || inherited.any { same(sig, it) }) continue
                if (sig.returnType == "?" || "?" in sig.params) continue
                facts.recordAbstract(owner, "public abstract ${sig.returnType} ${sig.name}(${sig.params.mapIndexed { i, t -> "$t arg${i + 1}" }.joinToString()});")
            }
        }
        return enumBodies.keys.toSet()
    }

    fun runtimeEnum(className: String): Boolean = active?.let { Enums.of(it).info(className)?.runtime } == true
    fun enumSource(code: String): String {
        val binary = active ?: return code
        val enums = Enums.of(binary)
        val aliases = enums.aliases().toMutableMap()
        for ((child, parent) in enums.runtimeAliases()) {
            val holder = "$parent.${enums.initializerHolder(child)}"
            for (name in enumStaticNames[child].orEmpty() + "nia\$ensureInitialized")
                aliases["$child.$name"] = "$holder.$name"
        }
        return RuntimeEnumSource.lower(code, aliases)
    }

    /** 用户类型的声明形式："interface"、"abstract class" 或 "class"；不是用户类型返回 null */
    fun kind(className: String): String? {
        val binary = active ?: return null
        if (ProgramFacts.of(binary).structuralSlots(className) != null) return "interface"
        val hubs = Hubs.of(binary)
        if (!hubs.isUser(className)) return null
        return when {
            Enums.of(binary).info(className) != null -> "enum"
            hubs.isInterface(className) == true -> "interface"
            hubs.isAbstract(className) == true -> "abstract class"
            else -> "class"
        }
    }

    /** 类里要声明的成员：实例字段、抽象方法、(有 new C() 时)空的无参构造方法 */
    fun members(className: String, simpleName: String, hasNoArgConstructor: Boolean): List<String> {
        val binary = active ?: return emptyList()
        val facts = ProgramFacts.of(binary)
        ClassInitializationAbsence.of(binary).validateGenerated(className)
        facts.structuralSlots(className)?.let { slots ->
            return listOf("// Native field access contract; original reference class is unknown.") +
                slots.map { "${it.type} ${it.getter}();" }
        }
        if (!Hubs.of(binary).isUser(className)) return emptyList()
        val out = ArrayList<String>()
        out.addAll(facts.callerBridgeMembers(className))
        for (slot in facts.structuralGetters(className))
            out.add(slot.bridge(Enums.of(binary).fieldName(className, slot.offset)))
        if (ClassInitialization.of(binary).required(className)) out.add("public static void nia\$ensureInitialized() {}")
        val fields = facts.fieldDeclarations()[className]?.toSortedMap().orEmpty()
        Enums.of(binary).info(className)?.let { info ->
            if (info.runtime) {
                val enums = Enums.of(binary)
                // Anonymous storage is private to each concrete layout. Hoist
                // it under unique names so native stores can name it through
                // the enum declaration without illegal anonymous-class casts.
                out.add(0, info.constants.joinToString(", ") { c ->
                    if (c.runtimeType == info.type) c.name else c.name + " {\n" +
                        enumBodies[c.runtimeType].orEmpty().joinToString("\n") + "\n}"
                } + ";")
                for (owner in (listOf(className) + info.constants.map { it.runtimeType }).distinct())
                    for ((off, type) in facts.fieldDeclarations()[owner].orEmpty().toSortedMap())
                        if (off != info.nameOffset && off != info.ordinalOffset)
                            out.add("$type ${enums.fieldName(owner, off)};")
                if (!ClassInitialization.of(binary).required(className)) out.add("public static void nia\$ensureInitialized() {}")
                for (child in info.constants.map { it.runtimeType }.distinct().filter { it != className })
                    out.add(RuntimeEnumInitialization.holder(enums.initializerHolder(child), className,
                        enumStaticBodies[child].orEmpty()))
                out.addAll(facts.abstractDeclarations(className).sorted())
                return out
            }
            // Constructor arguments must not initialize an array/object holder
            // that reads back these not-yet-published enum constants. Allocate
            // all identities first, then wire their recovered image fields.
            val initializers = ArrayList<EnumImageInitialization.Constant>()
            val ownDeclarations = linkedSetOf<String>()
            val consts = info.constants.map { c ->
                val values = fields.map { (off, t) -> ProgramFacts.fieldName(off) to
                    (heapLiteral(binary, c.offset + off, t) ?: return emptyList()) }.toMap()
                if (c.runtimeType == info.type) {
                    initializers.add(EnumImageInitialization.Constant(c.name, values))
                    c.name
                } else {
                    val methods = enumBodies[c.runtimeType] ?: run {
                        // Entirely inlined constant methods have no callable native body.
                        // Keep an anonymous constant class, but never omit a mapped method
                        // or an abstract contract that generated calls still require.
                        val mapped = binary.svmMapping().methodsOfClass(c.runtimeType).any {
                            it.methodName !in setOf("<init>", "<clinit>")
                        }
                        val required = Hubs.of(binary).superChain(c.runtimeType).any {
                            facts.abstractDeclarations(it).isNotEmpty()
                        }
                        if (mapped || required) throw CorePipeline.Unsupported("missing enum constant body: ${c.runtimeType}")
                        emptyList()
                    }
                    val ownValues = LinkedHashMap<String, String>()
                    for ((off, t) in facts.fieldDeclarations()[c.runtimeType].orEmpty().toSortedMap()) {
                        val value = heapLiteral(binary, c.offset + off, t)
                            ?: throw CorePipeline.Unsupported("enum constant field initializer: ${c.runtimeType}+$off")
                        val name = Enums.of(binary).fieldName(c.runtimeType, off)
                        ownValues[name] = value
                        // Inlined native methods can access this storage from
                        // the parent. Anonymous Java classes cannot be named;
                        // keep each concrete layout's fields on the enum under
                        // distinct names, just as for runtime-created enums.
                        ownDeclarations.add("$t $name;")
                    }
                    initializers.add(EnumImageInitialization.Constant(c.name, values, ownValues))
                    "${c.name} {\n" + (methods + listOfNotNull(EnumImageInitialization.ownInitializer(ownValues)))
                        .joinToString("\n") { text -> text.prependIndent("    ").trimEnd() } + "\n}"
                }
            }
            out.add(0, consts.joinToString(", ") + ";")
            out.addAll(ownDeclarations)
            fields.forEach { (off, t) -> out.add("${facts.fieldAccess(className, off)}$t ${ProgramFacts.fieldName(off)};") }
            out.addAll(EnumImageInitialization.members(initializers))
            out.addAll(facts.abstractDeclarations(className).sorted())
            return out
        }
        fun fieldSourceType(t: String): String {
            var base = t
            var suffix = ""
            while (base.endsWith("[]")) { base = base.dropLast(2); suffix += "[]" }
            val resolved = if (RuntimeDependencies.contains(binary, base)) RuntimeDependencies.sourceTypeName(binary, base) else LambdaNames.toJavaIdentifier(base)
            return resolved + suffix
        }
        val recordComps = Records.components(binary, className)
        val recordComponentOffsets = recordComps?.mapTo(HashSet()) { it.offset }.orEmpty()
        fields.forEach { (off, t) ->
            if (off in recordComponentOffsets) return@forEach
            val enc = EncodedReflectionSignatures.of(binary)
            enc.fieldAnnotations(className, off, t)?.let(out::addAll)
            val genFieldType = enc.fieldGenericSignature(className, off, t)
                ?.let { io.vlinx.image.analyzer.ClassCodeGenerator.parseFieldGenericJavaType(it) }
                ?.takeIf { g ->
                    // Only emit concrete parameterized field types (no bare class type-variables like `T` unless declared).
                    '<' in g && !Regex("(?<![A-Za-z0-9_$.])[A-Z](?![A-Za-z0-9_$])").containsMatchIn(g)
                }
            val emittedType = genFieldType ?: fieldSourceType(t)
            out.add("${facts.fieldAccess(className, off)}$emittedType ${Enums.of(binary).fieldName(className, off, t)};")
        }
        for (offset in facts.singletonOffsets(className)) {
            out.add("${facts.singletonAccess(className)}static final $simpleName INSTANCE_${offset.toString(16)} = new $simpleName();")
            facts.recordNoArgNew(className)
        }
        out.addAll(uncompiledInterfaceMethods(binary, className))
        // 构建时建好、由静态字段持有的用户对象：按堆里的字段值重建(静态字段统一声明在 main 所在的类)
        if (className == StaticFields.mainOwner(binary) && facts.heapObjects().isNotEmpty()) {
            out.add(heapObjectDeclaration(binary, facts))
            for ((obj, cls) in facts.heapObjects())
                out.add("private static ${LambdaNames.toJavaIdentifier(cls)} nia\$obj_${obj.toString(16)}() { return nia\$ObjectHeap.${HeapObjectGraph.name(obj)}; }")
        }
        val reflectedAbstracts = if (Hubs.of(binary).isInterface(className) == true) {
            val mappedNames = binary.svmMapping().methodsOfClass(className)
                .filterNot { isSyntheticInterfaceBridge(binary, className, it.methodName) }
                .map { it.methodName }.toSet()
            EncodedReflectionSignatures.of(binary).declaredMethods(className)
                .filter { (it.modifiers and 0x0400) != 0 && (it.modifiers and 0x1048) == 0 && it.name !in mappedNames }
                .sortedWith(compareBy<EncodedReflectionSignatures.ReflectedMethod> { it.name }.thenBy { it.params.size })
        } else emptyList()
        val reflectedAbstractNames = reflectedAbstracts.map { it.name }.toSet()
        for (rm in reflectedAbstracts) {
            val gen = rm.genericSignature?.let { io.vlinx.image.analyzer.ClassCodeGenerator.parseMethodGenericJavaTypes(it) }
                ?.takeIf { it.first.size == rm.params.size }
            val retStr = gen?.second ?: fieldSourceType(rm.returnType)
            val paramList = rm.params.indices.joinToString(", ") { idx ->
                val pAnns = rm.parameterAnnotations.getOrNull(idx).orEmpty().joinToString(" ")
                val pType = gen?.first?.get(idx) ?: fieldSourceType(rm.params[idx])
                if (pAnns.isNotEmpty()) "$pAnns $pType arg$idx" else "$pType arg$idx"
            }
            val annPrefix = if (rm.annotations.isNotEmpty()) rm.annotations.joinToString("\n") + "\n" else ""
            out.add("${annPrefix}public abstract $retStr ${rm.name}($paramList);")
        }
        out.addAll(facts.abstractDeclarations(className).filter { decl ->
            reflectedAbstractNames.none { nm -> decl.contains(" $nm(") }
        }.sorted())
        out.addAll(facts.constructorDeclarations(className).filterNot { decl ->
            recordComps != null && decl.contains("$simpleName(")
        }.sorted())
        out.addAll(inlinedReflectedMethods(binary, className, facts, ::fieldSourceType))
        out.addAll(facts.constructorBridgeMembers(className))
        val alreadyHasNoArg = hasNoArgConstructor || facts.constructorDeclarations(className).any {
            it.contains("$simpleName()")
        }
        if (recordComps == null && !alreadyHasNoArg && facts.needsNoArgConstructor(className) && kind(className) != "interface") out.add("${facts.allocationAccess(className)}$simpleName() {}")
        return out
    }

    /**
     * Returns true when [className] is an interface whose reflected metadata proves [methodName]
     * is declared strictly as an abstract method (no concrete non-synthetic default implementation),
     * meaning any compiled native body under [className].[methodName] is a synthetic javac bridge.
     */
    fun isSyntheticInterfaceBridge(binary: BinaryFile, className: String, methodName: String): Boolean {
        if (Hubs.of(binary).isInterface(className) != true) return false
        val decls = EncodedReflectionSignatures.of(binary).declaredMethods(className)
            .filter { it.name == methodName && (it.modifiers and 0x0008) == 0 }
        if (decls.isEmpty()) return false
        val hasRealAbstract = decls.any { (it.modifiers and 0x0400) != 0 && (it.modifiers and 0x1040) == 0 }
        val hasRealConcrete = decls.any { (it.modifiers and 0x0400) == 0 && (it.modifiers and 0x1040) == 0 }
        return hasRealAbstract && !hasRealConcrete
    }

    /** 镜像堆里 off 处按类型 t 读出的 Java 字面量；认不出返回 null */
    private fun heapLiteral(binary: BinaryFile, off: Long, t: String): String? = try {
        val b = binary.readHeapBytes(off, when (t) { "long", "double" -> 8; "short", "char" -> 2; "byte", "boolean" -> 1; else -> 4 })
        var v = 0L
        for (i in b.indices) v = v or ((b[i].toLong() and 0xff) shl (8 * i))
        when (t) {
            "int" -> v.toInt().toString()
            "long" -> "${v}L"
            "short" -> "(short) ${v.toShort()}"
            "byte" -> "(byte) ${v.toByte()}"
            "char" -> "(char) ${v.toInt() and 0xffff}"
            "boolean" -> if (v != 0L) "true" else "false"
            "double" -> java.lang.Double.longBitsToDouble(v).takeIf { it.isFinite() }?.let { "$it" }
            "float" -> java.lang.Float.intBitsToFloat(v.toInt()).takeIf { it.isFinite() }?.let { "${it}f" }
            else -> {
                val target = (v and 0xffffffffL) * 8
                if (target == 0L) "null" else when (val obj = binary.getInstanceFromHeap(target)?.value) {
                    is io.vlinx.image.analyzer.ir0.analysis.data.instance.StringInstanceInfo -> "\"" + obj.value.replace("\\", "\\\\").replace("\"", "\\\"") + "\""
                    else -> Enums.of(binary).constantAt(target)?.let { (type, c) -> "$type.${c.name}" }
                        ?: StaticFields.of(binary).arrayLiteral(target)
                        ?: fieldlessHeapReference(binary, target, t)
                        ?: heapObjectReference(binary, target, t)
                }
            }
        }
    } catch (t: Throwable) { null }

    private fun fieldlessHeapReference(binary: BinaryFile, offset: Long, type: String): String? {
        val cls = binary.heapObjectClassName(offset) ?: return null
        val hubs = Hubs.of(binary)
        if (!hubs.isUser(cls) || !hubs.isSubtype(cls, type) || hubs.isInterface(cls) == true || hubs.isAbstract(cls) == true)
            return null
        val size = hubs.instanceSize(cls) ?: return null
        if (size != hubs.instanceSize("java.lang.Object")) return null
        val facts = ProgramFacts.of(binary)
        facts.recordSingleton(cls, offset)
        facts.recordNoArgNew(cls)
        return "${LambdaNames.toJavaIdentifier(cls)}.INSTANCE_${offset.toString(16)}"
    }

    private fun heapObjectReference(binary: BinaryFile, offset: Long, type: String): String? {
        val cls = binary.heapObjectClassName(offset) ?: return null
        val hubs = Hubs.of(binary)
        if (RuntimeDependencies.contains(binary, cls) || !hubs.isUser(cls) || !hubs.isSubtype(cls, type) || hubs.isInterface(cls) == true ||
            hubs.isAbstract(cls) == true || hubs.instanceSize(cls) == null || Enums.of(binary).info(cls) != null) return null
        val home = StaticFields.mainOwner(binary) ?: return null
        val facts = ProgramFacts.of(binary)
        facts.recordHeapObject(offset, cls)
        facts.recordNoArgNew(cls, home)
        return "$home.nia\$ObjectHeap.${HeapObjectGraph.name(offset)}"
    }

    /**
     * Recovers inlined reflected methods (e.g. Spring `@Autowired` setter methods with `accessor == -1`)
     * strictly when both the complete reflected signature/annotations and the exact field-store body
     * are binary-proved by `DynamicHub$ReflectionMetadata` and `AutowiredMethodArgumentsResolver` lambdas.
     */
    private fun inlinedReflectedMethods(
        binary: BinaryFile,
        className: String,
        facts: ProgramFacts,
        sourceType: (String) -> String
    ): List<String> {
        val hubs = Hubs.of(binary)
        if (hubs.isInterface(className) == true || hubs.isAbstract(className) == true) return emptyList()
        val mapping = binary.svmMapping()
        val mapped = mapping.methodsOfClass(className)
        val fields = facts.fieldDeclarations()[className].orEmpty()
        val enums = Enums.of(binary)
        val out = ArrayList<String>()
        for (rm in EncodedReflectionSignatures.of(binary).declaredMethods(className)) {
            if (rm.hasAccessor) continue
            if ((rm.modifiers and 0x0008) != 0 || (rm.modifiers and 0x0400) != 0) continue // static or abstract
            val alreadyCompiled = mapped.any { mi ->
                mi.methodName == rm.name && Signatures.at(binary, mi.address)?.params == rm.params
            }
            if (alreadyCompiled) continue
            if (rm.returnType != "void") {
                val bf = facts.inlinedBeanFactory(className, rm.name)
                if (bf != null && hubs.isSubtype(bf.allocClass, rm.returnType) &&
                    bf.argWrites.map { it.argIndex }.toSet() == rm.params.indices.toSet()
                ) {
                    val allocFields = facts.fieldDeclarations()[bf.allocClass].orEmpty()
                    val argWritesOk = bf.argWrites.all { w ->
                        val ft = allocFields[w.fieldOffset] ?: return@all false
                        val pt = rm.params[w.argIndex]
                        if (ft in ProgramFacts.PRIMITIVE || pt in ProgramFacts.PRIMITIVE) {
                            ft == pt && RuntimeDependencyFields.storageWidth(
                                when (ft) {
                                    "boolean" -> "Z"; "byte" -> "B"; "char" -> "C"; "short" -> "S"
                                    "int" -> "I"; "long" -> "J"; "float" -> "F"; "double" -> "D"
                                    else -> ""
                                }
                            ) == w.width
                        } else {
                            w.width == 4 && hubs.isSubtype(pt, ft) &&
                                (w.valueType == pt || hubs.isSubtype(w.valueType, pt) || hubs.isSubtype(pt, w.valueType))
                        }
                    }
                    if (argWritesOk) {
                        val mod = when {
                            (rm.modifiers and 0x0001) != 0 -> "public "
                            (rm.modifiers and 0x0004) != 0 -> "protected "
                            else -> ""
                        }
                        val annPrefix = if (rm.annotations.isEmpty()) "" else rm.annotations.joinToString("\n") + "\n"
                        val allocType = sourceType(bf.allocClass)
                        val retType = sourceType(rm.returnType)
                        val paramsText = rm.params.mapIndexed { i, pt ->
                            val pAnns = rm.parameterAnnotations.getOrNull(i).orEmpty()
                            val prefix = if (pAnns.isEmpty()) "" else pAnns.joinToString(" ") + " "
                            "$prefix${sourceType(pt)} arg$i"
                        }.joinToString(", ")
                        val assignLines = ArrayList<String>()
                        bf.thisFieldOffset?.let { off ->
                            val ft = allocFields[off] ?: className
                            val fname = enums.fieldName(bf.allocClass, off, ft)
                            assignLines.add("    v.$fname = this;")
                        }
                        for (w in bf.argWrites) {
                            val ft = allocFields.getValue(w.fieldOffset)
                            val fname = enums.fieldName(bf.allocClass, w.fieldOffset, ft)
                            assignLines.add("    v.$fname = arg${w.argIndex};")
                        }
                        val assignBlock = if (assignLines.isEmpty()) "" else "\n" + assignLines.joinToString("\n")
                        Logger.INFO("CoreProgram recovered inlined @Bean factory method $className.${rm.name}(${rm.params.joinToString(",")}) -> new ${bf.allocClass}")
                        out.add("${annPrefix}${mod}$retType ${rm.name}($paramsText) {\n    $allocType v = new $allocType();$assignBlock\n    return v;\n}")
                    }
                }
                continue
            }
            if (fields.isEmpty() || rm.returnType != "void" || rm.params.isEmpty()) continue
            val lambdas = facts.autowiredMethodLambdas(rm.name)
            if (lambdas.isEmpty()) continue
            val matchingEffects = lambdas.mapNotNull { lc ->
                val eff = facts.autowiredLambdaEffect(lc) ?: return@mapNotNull null
                if (eff.targetOwner != className) return@mapNotNull null
                if (eff.writes.map { it.argIndex }.toSet() != rm.params.indices.toSet()) return@mapNotNull null
                val ok = eff.writes.all { w ->
                    val ft = fields[w.fieldOffset] ?: return@all false
                    val pt = rm.params[w.argIndex]
                    if (ft in ProgramFacts.PRIMITIVE || pt in ProgramFacts.PRIMITIVE) {
                        ft == pt && RuntimeDependencyFields.storageWidth(
                            when (ft) {
                                "boolean" -> "Z"; "byte" -> "B"; "char" -> "C"; "short" -> "S"
                                "int" -> "I"; "long" -> "J"; "float" -> "F"; "double" -> "D"
                                else -> ""
                            }
                        ) == w.width
                    } else {
                        w.width == 4 && hubs.isSubtype(pt, ft) &&
                            (w.valueType == pt || hubs.isSubtype(w.valueType, pt) || hubs.isSubtype(pt, w.valueType))
                    }
                }
                if (ok) eff.writes else null
            }.distinct()
            val writes = matchingEffects.singleOrNull() ?: continue
            val mod = when {
                (rm.modifiers and 0x0001) != 0 -> "public "
                (rm.modifiers and 0x0004) != 0 -> "protected "
                else -> ""
            }
            val paramsText = rm.params.mapIndexed { i, pt ->
                val pAnns = rm.parameterAnnotations.getOrNull(i).orEmpty()
                val prefix = if (pAnns.isEmpty()) "" else pAnns.joinToString(" ") + " "
                "$prefix${sourceType(pt)} arg$i"
            }.joinToString(", ")
            val bodyLines = writes.map { w ->
                val ft = fields.getValue(w.fieldOffset)
                val fname = enums.fieldName(className, w.fieldOffset, ft)
                "    this.$fname = arg${w.argIndex};"
            }.joinToString("\n")
            val annPrefix = if (rm.annotations.isEmpty()) "" else rm.annotations.joinToString("\n") + "\n"
            Logger.INFO("CoreProgram recovered inlined reflected method $className.${rm.name}(${rm.params.joinToString()})")
            out.add("${annPrefix}${mod}void ${rm.name}($paramsText) {\n$bodyLines\n}")
        }
        return out
    }

    /**
     * 实现 JDK 接口、但接口的抽象方法在镜像里没有编译出来的类(比如 lambda 的方法在每个调用处都按类型分派内联了)：
     * 封闭世界里没有任何地方会虚调用它，补一个抛错的方法体让类能编译。
     */
    private fun uncompiledInterfaceMethods(binary: BinaryFile, className: String): List<String> {
        val hubs = Hubs.of(binary)
        if (hubs.isInterface(className) == true || hubs.isAbstract(className) == true) return emptyList()
        val mapping = binary.svmMapping()
        val chain = hubs.superChain(className).filter { Hubs.of(binary).isUser(it) }
        val compiled = chain.flatMap { mapping.methodsOfClass(it) }.mapTo(HashSet()) { it.methodName }
        // A concrete interface default is not in the class's superclass chain.
        // The receiver's actual vtable can nevertheless select its native body.
        // Do not hide that inherited implementation behind an "uncompiled"
        // assertion stub. Require an independently declared matching contract;
        // a same-name method at another slot or with other parameters is not
        // evidence that this abstract method has an implementation.
        val defaults = hubs.hub(className)?.let { hubs.vtable(it).values }.orEmpty().distinct().mapNotNull { target ->
            val method = mapping.getMethodInfo(target) ?: return@mapNotNull null
            if (method.address != target || hubs.isInterface(method.className) != true ||
                !hubs.isSubtype(className, method.className)) return@mapNotNull null
            Signatures.declaredSignature(binary, target)?.takeIf { !it.isStatic && it.isPublic }
        }
        val ifaces = hubs.interfacesOf(className).mapNotNull { hubs.hub(it) }.filter { h ->
            !hubs.isUser(h.name) || RuntimeDependencies.contains(binary, h.name)
        }
        val out = ArrayList<String>()
        val jdk = PlatformJdk.homeFor(binary)
        val facts = ProgramFacts.of(binary)
        val enums = Enums.of(binary)
        val lambdaHost = if (LambdaNames.isLambda(className)) LambdaNames.hostOf(className).takeIf { hubs.isUser(it) } else null
        val capturedFields = if (lambdaHost != null) facts.fieldDeclarations()[className]?.toSortedMap().orEmpty().entries.toList() else emptyList()
        val hostLambdas = if (lambdaHost != null) {
            mapping.methodsOfClass(lambdaHost).filter { it.methodName.startsWith("lambda\$") }
        } else emptyList()
        fun isCompatibleArg(actual: String, expected: String): Boolean =
            actual == expected ||
                (actual !in ProgramFacts.PRIMITIVE && expected !in ProgramFacts.PRIMITIVE &&
                    (hubs.isSubtype(actual, expected) || hubs.isSubtype(expected, actual)))
        for (i in ifaces) {
            val jdkShapes = jdk?.let { io.vlinx.image.analyzer.codegen.PlatformMethodLines.methodsFromJdk(i.name, it) }
                ?: io.vlinx.image.analyzer.codegen.PlatformMethodLines.methods(i.name)
            val depShapes = if (jdkShapes.isEmpty() && RuntimeDependencies.contains(binary, i.name)) {
                RuntimeDependencies.methods(binary, i.name).orEmpty()
                    .filter { (it.access and 0x0400) != 0 && (it.access and 0x0008) == 0 }
                    .map { m -> Triple(m.name, m.descriptor, true) }
            } else {
                jdkShapes.map { s -> Triple(s.name, s.descriptor, s.isAbstract) }
            }
            for ((mName, mDesc, isAbs) in depShapes) {
                if (!isAbs || mName in compiled) continue
                if ((mName == "equals" && mDesc == "(Ljava/lang/Object;)Z") ||
                    (mName == "hashCode" && mDesc == "()I") ||
                    (mName == "toString" && mDesc == "()Ljava/lang/String;")) continue
                val sig = Signatures.fromDescriptor(i.name, mName, mDesc, false, true)
                if (defaults.any { it.name == sig.name && it.params == sig.params &&
                        (it.returnType == sig.returnType || it.returnType !in ProgramFacts.PRIMITIVE &&
                            sig.returnType !in ProgramFacts.PRIMITIVE && hubs.isSubtype(it.returnType, sig.returnType)) }) continue
                val paramDecl = sig.params.mapIndexed { n, t -> "$t arg$n" }.joinToString()
                // If this is a devirtualized user lambda (`Host$$Lambda$...`), prove its exact forwarding call:
                // 1. Prefer direct binary proof from compressed inline stacks / direct call sites inside the image.
                // 2. Otherwise fall back to the unique compiled `Host.lambda$...` method matching `(capturedFields..., samParams...) -> samReturn`.
                fun castType(t: String): String {
                    val idx = t.indexOf('[')
                    val base = if (idx >= 0) t.substring(0, idx) else t
                    val dims = if (idx >= 0) t.substring(idx) else ""
                    val resolved = if (RuntimeDependencies.contains(binary, base)) RuntimeDependencies.sourceTypeName(binary, base) else LambdaNames.toJavaIdentifier(base)
                    return resolved + dims
                }
                val matchedBody = if (lambdaHost != null) {
                    val provedTargets = mapping.inlinedLambdaTargets(className, mName)
                        .filter { it.first == lambdaHost }
                        .flatMap { (_, tm) -> mapping.methodsOf(lambdaHost, tm) }
                        .distinctBy { it.address }
                    val candidates = if (provedTargets.isNotEmpty()) provedTargets else hostLambdas
                    val matches = candidates.mapNotNull { lm ->
                        val lsig = Signatures.at(binary, lm.address) ?: return@mapNotNull null
                        val retOk = lsig.returnType == sig.returnType ||
                            (lsig.returnType !in ProgramFacts.PRIMITIVE && sig.returnType !in ProgramFacts.PRIMITIVE &&
                                hubs.isSubtype(lsig.returnType, sig.returnType))
                        if (!retOk) return@mapNotNull null
                        if (lsig.isStatic) {
                            if (lsig.params.size != capturedFields.size + sig.params.size) return@mapNotNull null
                            val capOk = capturedFields.indices.all { ci ->
                                isCompatibleArg(capturedFields[ci].value, lsig.params[ci])
                            }
                            val samOk = sig.params.indices.all { si ->
                                isCompatibleArg(sig.params[si], lsig.params[capturedFields.size + si])
                            }
                            if (capOk && samOk) Triple(lm, lsig, false) else null
                        } else if (capturedFields.isNotEmpty() && isCompatibleArg(capturedFields[0].value, lambdaHost) &&
                            lsig.params.size == (capturedFields.size - 1) + sig.params.size
                        ) {
                            val capOk = (1 until capturedFields.size).all { ci ->
                                isCompatibleArg(capturedFields[ci].value, lsig.params[ci - 1])
                            }
                            val samOk = sig.params.indices.all { si ->
                                isCompatibleArg(sig.params[si], lsig.params[(capturedFields.size - 1) + si])
                            }
                            if (capOk && samOk) Triple(lm, lsig, true) else null
                        } else null
                    }
                    matches.singleOrNull()?.let { (lm, lsig, hasRecv) ->
                        val argStart = if (hasRecv) 1 else 0
                        val capArgs = (argStart until capturedFields.size).map { ci ->
                            val (off, ft) = capturedFields[ci]
                            val fname = enums.fieldName(className, off, ft)
                            val targetType = lsig.params[ci - argStart]
                            if (ft != targetType && targetType !in ProgramFacts.PRIMITIVE) "((${castType(targetType)}) this.$fname)" else "this.$fname"
                        }
                        val samArgs = sig.params.indices.map { si ->
                            val targetType = lsig.params[(capturedFields.size - argStart) + si]
                            if (sig.params[si] != targetType && targetType !in ProgramFacts.PRIMITIVE) "((${castType(targetType)}) arg$si)" else "arg$si"
                        }
                        val recvExpr = if (hasRecv) {
                            val (off, ft) = capturedFields[0]
                            val fname = enums.fieldName(className, off, ft)
                            if (ft != lambdaHost) "(($lambdaHost) this.$fname)" else "this.$fname"
                        } else lambdaHost
                        val callExpr = "$recvExpr.${lm.methodName}(${(capArgs + samArgs).joinToString()})"
                        if (sig.returnType == "void") "$callExpr;" else "return $callExpr;"
                    } ?: run {
                        // When GraalVM polymorphically inlines BOTH the lambda SAM method AND its synthetic
                        // `Host.lambda$...` body (e.g. inside `ThrowingConsumer.accept`), recover the body when
                        // compressed inline stacks prove a unique `this.f_4.<targetMethod>(((T) ((AutowiredArguments) arg0).get(0)))`.
                        if (sig.returnType == "void" && sig.params.size == 1 && capturedFields.size == 1) {
                            val (capOff, capType) = capturedFields.single()
                            val innerCalls = mapping.inlinedLambdaInnerCalls(className, mName)
                            if (innerCalls.isNotEmpty()) {
                                val awPrefix = "org.springframework.beans.factory.aot.AutowiredArguments"
                                fun isAwGet(p: Pair<String, String>) =
                                    p.second == "get" && (p.first == awPrefix || p.first.startsWith("$awPrefix\$"))
                                fun isImplicitHelper(p: Pair<String, String>) =
                                    p.first.startsWith("com.oracle.svm.") || p.first.startsWith("java.lang.")
                                val hasAwGet = innerCalls.any(::isAwGet)
                                val targetCalls = innerCalls.filter { (c, _) ->
                                    RuntimeDependencies.contains(binary, c) && hubs.isSubtype(capType, c)
                                }
                                val allAccounted = innerCalls.all { p -> isAwGet(p) || p in targetCalls || isImplicitHelper(p) }
                                if (hasAwGet && allAccounted && targetCalls.size == 1) {
                                    val (tCls, tMethod) = targetCalls.single()
                                    val matchingDep = RuntimeDependencies.methods(binary, tCls).orEmpty().mapNotNull { dm ->
                                        if (dm.name != tMethod || (dm.access and 0x0008) != 0) return@mapNotNull null
                                        if (!RuntimeDependencies.isMethodAccessible(binary, className, tCls, dm.name, dm.descriptor)) return@mapNotNull null
                                        val (pTypes, _) = RuntimeDependencyFields.parseMethodDescriptor(dm.descriptor) ?: return@mapNotNull null
                                        if (pTypes.size != 1) return@mapNotNull null
                                        dm to pTypes[0]
                                    }.singleOrNull()
                                    if (matchingDep != null) {
                                        val (_, p0) = matchingDep
                                        val capField = enums.fieldName(className, capOff, capType)
                                        "this.$capField.$tMethod(((${castType(p0)}) ((org.springframework.beans.factory.aot.AutowiredArguments) arg0).get(0)));"
                                    } else null
                                } else null
                            } else null
                        } else null
                    }
                } else null
                val body = matchedBody ?: "throw new AssertionError(\"not compiled into the native image\");"
                out.add("public ${sig.returnType} $mName($paramDecl) { $body }")
            }
        }
        return out.distinct()
    }

    private fun heapObjectDeclaration(binary: BinaryFile, facts: ProgramFacts): String {
        val hubs = Hubs.of(binary)
        val decls = facts.fieldDeclarations()
        val nodes = LinkedHashMap<Long, HeapObjectGraph.Node>()
        val objects = facts.heapObjects()
        if (objects.size > 4096) throw CorePipeline.Unsupported("image object graph too large")
        for ((obj, cls) in objects) {
            val fields = hubs.superChain(cls).flatMap { c -> decls[c].orEmpty().entries }.sortedBy { it.key }
            val values = fields.associate { (off, t) -> off to (heapLiteral(binary, obj + off, t)
                ?: throw CorePipeline.Unsupported("field +$off of image heap object not recovered")) }
            nodes[obj] = HeapObjectGraph.Node(cls, values)
        }
        if (facts.heapObjects() != objects) throw CorePipeline.Unsupported("image object graph not closed")
        return HeapObjectGraph.declaration(nodes) { cls, off -> Enums.of(binary).fieldName(cls, off) }
    }
}
