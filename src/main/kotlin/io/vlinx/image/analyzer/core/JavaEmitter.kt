package io.vlinx.image.analyzer.core

import io.vlinx.image.analyzer.binfile.BinaryFile
import io.vlinx.image.analyzer.ir0.analysis.data.instance.StringInstanceInfo
import io.vlinx.image.analyzer.core.CorePipeline.Unsupported

/**
 * L5：把剥离了运行时代码的 SSA 翻译成 Java。
 *
 * 类型只从事实推出：写入宽度(32 位写入零扩展、movsxd 符号扩展)、调用签名、
 * main 的形参、镜像堆对象、数组布局。值是否落成局部变量按使用情况决定，
 * 纯运算且只在本块用一次的值直接内联。
 */
internal class JavaEmitter(
    private val ssa: SsaFunction,
    private val reachable: Set<Long>,
    private val forced: Map<Long, Long>,
    callsIn: Map<CallSite, CorePipeline.ResolvedCall>,
    private val succ: (Long) -> List<Long>,
    private val binary: BinaryFile,
    private val self: CoreSignature,
    private val selfAddress: Long = 0L,
    /** 构造工厂按构造方法输出时：所构造的类(分配出的对象就是 this) */
    private val ctorOwner: String? = null,
    private val removedBranches: Map<Long, Stmt.Branch> = emptyMap(),
    private val inlineReceiverTypes: List<InlineReceivers.Proof> = emptyList(),
    private val wrappedMainArguments: Long? = null,
) {
    private val abi = ssa.abi
    private val callSize: Long = abi.defaultCallInsnSize.toLong()
    /** 虚调用在接收者类型定下来之后换成具体的调用 */
    private val calls = LinkedHashMap(callsIn)
    private val isMain = self.name == "main" && self.params == listOf("java.lang.String[]")
    private val argumentRegisters: Set<Loc> = abi.argLocSet
    /** 形参：入口寄存器 → (名字, 类型)；实例方法的接收者叫 this */
    private val parameterLocations = if (self.locations(abi.defaultStackParamBase, abi).any { it.first is Loc.Slot }) {
        val frame = binary.svmMapping().getTotalFrameSize(selfAddress) ?: throw Unsupported("missing frame size for incoming stack parameters")
        self.locations(frame + 8L, abi)
    } else self.locations(abi.defaultStackParamBase, abi)
    private val reflectedAnnotations: EncodedReflectionSignatures.Annotations? =
        if (ctorOwner == null && self.name !in setOf("<init>", "<clinit>"))
            EncodedReflectionSignatures.of(binary).annotations(selfAddress, self) else null
    private val params: Map<Loc, Pair<String, String>> = run {
        val used = HashSet<String>().apply { add("this") }
        val rNames = reflectedAnnotations?.parameterNames.orEmpty()
        var pIdx = 0
        parameterLocations.mapIndexed { i, (loc, t) ->
            val nm = if (isMain) "args"
            else if (!self.isStatic && i == 0) "this"
            else {
                val cand = rNames.getOrNull(pIdx++)
                if (cand != null && cand !in used && !cand.startsWith("nia\$") && !Regex("^(v|t)\\d+$").matches(cand)) {
                    used.add(cand); cand
                } else {
                    val fb = "arg$i"
                    used.add(fb); fb
                }
            }
            loc to (nm to t)
        }.toMap()
    }
    private val facts = ProgramFacts.of(binary)
    private val hubs = Hubs.of(binary)
    private val live = ssa.values.filter { it.live && it.block in reachable }
    private val useCount = HashMap<SsaValue, Int>()
    private val useBlocks = HashMap<SsaValue, MutableSet<Long>>()
    private val names = LinkedHashMap<SsaValue, String>()
    private val types = HashMap<SsaValue, String>()
    private var materializedHubValues: Set<Expr> = emptySet()
    private var temp = 0
    private var outlinedReceiver = false
    private fun parameterName(name: String) = if (outlinedReceiver && name == "this") "nia\$receiver" else name
    private val sourceTypeCache = HashMap<String, String>()
    private fun sourceType(type: String): String = sourceTypeCache.getOrPut(type) {
        if (type.startsWith("[")) {
            val dims = type.takeWhile { it == '[' }.length
            val rest = type.substring(dims)
            val base = when {
                rest.startsWith('L') && rest.endsWith(';') -> rest.substring(1, rest.length - 1).replace('/', '.')
                rest == "Z" -> "boolean"
                rest == "B" -> "byte"
                rest == "C" -> "char"
                rest == "S" -> "short"
                rest == "I" -> "int"
                rest == "J" -> "long"
                rest == "F" -> "float"
                rest == "D" -> "double"
                else -> rest
            }
            return@getOrPut sourceType(base + "[]".repeat(dims))
        }
        val elem = type.removeSuffix("[]".repeat((type.length - type.removeSuffix("[]").length) / 2)).let {
            var e = type
            while (e.endsWith("[]")) e = e.dropLast(2)
            e
        }
        if (elem.isEmpty() || elem in ProgramFacts.PRIMITIVE || elem in setOf("void", "?", "?u", "null", "const", "any", "ref?")) {
            return@getOrPut type
        }
        val dims = "[]".repeat((type.length - elem.length) / 2)
        if ("\$\$SpringCGLIB\$\$" in elem) {
            val sup = hubs.hub(elem)?.superName
            if (sup != null && "\$\$SpringCGLIB\$\$" !in sup) return@getOrPut sourceType(sup) + dims
        }
        if (LambdaNames.isLambda(elem)) {
            val outer = LambdaNames.hostOf(elem)
            if (RuntimeDependencies.contains(binary, outer) || !Signatures.isUserClass(binary, elem)) {
                val ifc = hubs.interfacesOf(elem).firstOrNull { !LambdaNames.isLambda(it) }
                if (ifc != null) return@getOrPut sourceType(ifc) + dims
            }
        }
        val sourceElem = when {
            RuntimeDependencies.contains(binary, elem) -> RuntimeDependencies.sourceTypeName(binary, elem)
            !Signatures.isUserClass(binary, elem) ->
                runCatching { Class.forName(elem, false, ClassLoader.getPlatformClassLoader())?.canonicalName }.getOrNull() ?: LambdaNames.toJavaIdentifier(elem)
            else -> LambdaNames.toJavaIdentifier(elem)
        }
        sourceElem + dims
    }
    private fun accessibleClassName(elem: String): String? = when {
        "\$\$SpringCGLIB\$\$" in elem ->
            hubs.hub(elem)?.superName?.takeIf { "\$\$SpringCGLIB\$\$" !in it }?.let(::accessibleClassName)
        RuntimeDependencies.contains(binary, elem) ->
            if (RuntimeDependencies.isSourceAccessible(binary, ctorOwner ?: self.owner, elem)) sourceType(elem) else null
        Signatures.isUserClass(binary, elem) -> elem.takeIf {
            javax.lang.model.SourceVersion.isName(it) && Enums.of(binary).declarationOf(it)?.let { owner -> owner != it } != true
        }
        else -> runCatching { Class.forName(elem, false, ClassLoader.getPlatformClassLoader()) }.getOrNull()?.let { cls ->
            // Binary names of platform member classes need their Java
            // spelling. Do not emit inaccessible internal/private types.
            val owners = generateSequence(cls) { it.declaringClass }.toList()
            cls.canonicalName?.takeIf { owners.all { java.lang.reflect.Modifier.isPublic(it.modifiers) } &&
                (!cls.module.isNamed || cls.module.isExported(cls.packageName)) }
        }
    }
    private fun classExpr(name: String): String {
        if (!name.startsWith("[") && "\$\$SpringCGLIB\$\$" in name) {
            val sup = hubs.hub(name)?.superName?.takeIf { "\$\$SpringCGLIB\$\$" !in it }
            val supExpr = sup?.let(::accessibleClassName)
            val ifaces = hubs.interfacesOf(name)
            val isEnhancedConfig =
                "org.springframework.context.annotation.ConfigurationClassEnhancer\$EnhancedConfiguration" in ifaces ||
                    "org.springframework.beans.factory.BeanFactoryAware" in ifaces
            val ccuCls = "org.springframework.context.annotation.ConfigurationClassUtils"
            val hasCcu = RuntimeDependencies.contains(binary, ccuCls) &&
                RuntimeDependencies.methods(binary, ccuCls).orEmpty().any {
                    it.name == "initializeConfigurationClass" &&
                        it.descriptor == "(Ljava/lang/Class;)Ljava/lang/Class;" &&
                        (it.access and 0x0009) == 0x0009
                }
            if (supExpr != null && isEnhancedConfig && hasCcu) {
                return "$ccuCls.initializeConfigurationClass($supExpr.class)"
            }
        }
        ClassLiterals.expression(name, ::accessibleClassName)?.let { return it }
        val rest = name.dropWhile { it == '[' }
        val elem = if (rest.startsWith('L') && rest.endsWith(';')) rest.substring(1, rest.length - 1).replace('/', '.') else rest
        if (RuntimeDependencies.contains(binary, elem)) {
            return RuntimeDependencies.classLookupCall(binary, ctorOwner ?: self.owner, name.replace('/', '.'))
        }
        throw Unsupported("unnameable image Class constant $name")
    }

    /** 值实际被需要的字节宽度。只要低 32 位的 64 位值按 int 处理。 */
    private val demand = HashMap<SsaValue, Int>()

    private fun computeDemand() {
        val lowBits = setOf(BinOp.ADD, BinOp.SUB, BinOp.MUL, BinOp.AND, BinOp.OR, BinOp.XOR, BinOp.SHL)
        val work = ArrayDeque<SsaValue>()
        fun visit(e: Expr, need: Int) {
            when (e) {
                is Expr.Use -> { val old = demand[e.value] ?: 0; if (need > old) { demand[e.value] = need; work.add(e.value) } }
                is Expr.Trunc -> visit(e.a, minOf(need, e.width))
                is Expr.Ext -> visit(e.a, minOf(need, e.a.width))
                is Expr.Binary -> if (e.op in lowBits) { visit(e.a, need); visit(e.b, if (e.op == BinOp.SHL) 1 else need) }
                    else { visit(e.a, e.width); visit(e.b, e.width) }
                is Expr.Unary -> visit(e.a, need)
                // 只写低位的指令(sete dil)：使用方只要插入的那几个字节时，旧值的高位用不到
                is Expr.Insert -> { if (need > e.b.width) visit(e.a, e.width); visit(e.b, e.b.width) }
                is Expr.Select -> { visit(e.cond, 1); visit(e.yes, need); visit(e.no, need) }
                is Expr.Cond -> visit(e.flags, 1)
                is Expr.Flags -> { visit(e.a, e.operandWidth); visit(e.b, e.operandWidth) }
                is Expr.BoolToInt -> visit(e.cond, 1)
                is Expr.Load -> visit(e.address, 8)
                is Expr.Float -> e.args.forEach { visit(it, it.width) }
                is Expr.Apply -> e.args.forEach { visit(it, 8) }
                is Expr.CallResult -> ssa.values.firstOrNull { v ->
                    (v.def as? Expr.CallResult)?.let { it.call === e.call && it.loc == e.loc } == true
                }?.let { visit(Expr.Use(it), need) }
                else -> {}
            }
        }
        for (b in reachable) for (st in ssa.blocks.getValue(b).stmts) when (st) {
            is Stmt.Branch -> if (b !in forced) visit(st.cond, 1)
            is Stmt.Return -> st.env.values.forEach { visit(it, it.width) }
            is Stmt.Store -> if (!threadMemory(st.target) && !constructionStore(st)) { visit(st.target, 8); visit(st.value, st.width) }
            is Stmt.Call -> calls[st.site]?.let { r ->
                val params = if (r.sig.isStatic) r.sig.params else listOf(r.sig.owner) + r.sig.params
                r.args.zip(params).forEach { (e, t) -> visit(e, when (t) { "long", "double" -> 8; "int", "float" -> 4; "char", "short" -> 2; "byte", "boolean" -> 1; else -> 8 }) }
            }
            else -> {}
        }
        while (work.isNotEmpty()) {
            val v = work.removeLast(); val need = demand.getValue(v)
            v.def?.let { visit(it, need) }
            v.phiInputs?.values?.forEach { visit(it, need) }
        }
    }

    /** 内联装箱/拼接的构造写入：在这里输出的是那次调用，写入本身的操作数不算使用 */
    private fun constructionStore(st: Stmt.Store) = calls.values.any { it.delegation in CONSTRUCTED && it.boxAt === st }
    /** 在某次写入处整体输出结果的内联构造：装箱、拼接缓冲区、短字符串、反射构造函数 */
    private val CONSTRUCTED = setOf("inlined-box", "inlined-concat", "inlined-string", "alloc-reflected")

    /** 64 位位置里只有低 32 位被用到 */
    private fun narrowInt(v: SsaValue) = v.width == 8 && (demand[v] ?: 8) <= 4 && v.loc !is Loc.Slot

    /**
     * 循环里携带的"某个字符串的 value 数组"(String 的 final 字段，编译器把它和字符串本身分开放在两个 phi 里)：
     * phi 的每条入边都是对应入边上字符串 s_k 的 value 读取，同一块里另有 phi 汇合的正是这些 s_k 时，
     * 它就等于汇合后那个字符串的 value。final 字段在哪里读都一样，用到它的地方改成从汇合后的字符串读。
     */
    private fun sinkStringValuePhis() {
        if (!stringLayoutVerified) return
        fun canon(e: Expr): Expr {
            var x = e; var n = 0
            while (n++ < 32) x = when {
                x is Expr.Ext && !x.signed -> x.a
                x is Expr.Trunc && x.width >= 4 -> x.a
                x is Expr.Use -> x.value.def?.takeIf { d -> d is Expr.Use || d is Expr.Ext && !d.signed || d is Expr.Trunc && d.width >= 4 } ?: break
                else -> break
            }
            return x
        }
        // load4[s + 4] 的 s：已解码的引用(压缩=false)，或 r14 + c·8 里的压缩值 c(压缩=true)
        fun valueOwner(e: Expr): Pair<Expr, Boolean>? {
            val l = canon(e).let { if (it is Expr.Ext && !it.signed) canon(it.a) else it } as? Expr.Load ?: return null
            if (l.width != 4) return null
            val terms = ArrayList<Expr>()
            fun flat(t: Expr) { val x = canon(t); if (x is Expr.Binary && x.op == BinOp.ADD) { flat(x.a); flat(x.b) } else terms.add(x) }
            flat(l.address)
            if (terms.filterIsInstance<Expr.Const>().sumOf { it.value } != 4L) return null
            val rest = terms.filter { it !is Expr.Const }
            if (rest.size == 1) return rest.single() to false
            val heap = rest.singleOrNull { it is Expr.Entry && it.loc == abi.heapBaseLoc } ?: return null
            val mul = rest.singleOrNull { it !== heap } as? Expr.Binary ?: return null
            if (rest.size != 2 || mul.op != BinOp.MUL || canon(mul.b) != Expr.Const(8, 8)) return null
            return canon(mul.a) to true
        }
        /** 同上，但保留原来的值(不沿定义展开)：各入边读的是同一个字符串时直接用它 */
        fun rawOwner(e: Expr): Expr? {
            val l = canon(e).let { if (it is Expr.Ext && !it.signed) canon(it.a) else it } as? Expr.Load ?: return null
            val terms = ArrayList<Expr>()
            fun flat(t: Expr) { if (t is Expr.Binary && t.op == BinOp.ADD) { flat(t.a); flat(t.b) } else terms.add(t) }
            flat(l.address)
            val mul = terms.singleOrNull { it is Expr.Binary && it.op == BinOp.MUL } as? Expr.Binary
            return mul?.a ?: terms.singleOrNull { it !is Expr.Const && !(it is Expr.Entry && it.loc == abi.heapBaseLoc) }
        }
        val replace = HashMap<SsaValue, Expr>()
        for (b in reachable) {
            val blk = ssa.blocks.getValue(b)
            for (v in blk.phis) {
                val owners = v.phiInputs!!.mapValues { (_, e) -> valueOwner(e) }
                if (owners.values.any { it == null }) continue
                // 各入边读的是同一个字符串(同一个值)：直接从它读
                val raws = v.phiInputs!!.values.map(::rawOwner)
                val same = raws.firstOrNull()?.takeIf { r -> r is Expr.Use && raws.all { it == r } && owners.values.map { it!!.second }.distinct().size == 1 }
                if (same != null) {
                    val sameBase: Expr = if (owners.values.first()!!.second) Expr.Binary(BinOp.ADD, Expr.Entry(abi.heapBaseLoc, 8), Expr.Binary(BinOp.MUL, same, Expr.Const(8, 8), 8), 8) else same
                    val saved = typing; typing = true
                    val t = try { refOf(sameBase)?.second } catch (u: Unsupported) { null } finally { typing = saved }
                    if (t == "java.lang.String") { replace[v] = Expr.Ext(Expr.Load(Expr.Binary(BinOp.ADD, sameBase, Expr.Const(4, 8), 8), 4), false, 8); continue }
                }
                // 统一成(是否压缩值, 值)：r14 + c·8 与压缩值 c 指的是同一个字符串
                fun norm(e: Expr): Pair<Boolean, Expr> {
                    val x = canon(e)
                    val d = (x as? Expr.Use)?.value?.def ?: x
                    if (d is Expr.Binary && d.op == BinOp.ADD) {
                        val (h, m) = canon(d.a).let { a -> if (a is Expr.Entry && a.loc == abi.heapBaseLoc) a to canon(d.b) else canon(d.b) to a }
                        if (h is Expr.Entry && h.loc == abi.heapBaseLoc && m is Expr.Binary && m.op == BinOp.MUL && canon(m.b) == Expr.Const(8, 8)) return true to canon(m.a)
                    }
                    return false to x
                }
                val keys = owners.mapValues { (_, o) -> if (o!!.second) true to o.first else norm(o.first) }
                // 同块里汇合这些字符串的 phi；它带的是压缩值还是解码后的引用，决定怎么重新读
                var holderCompressed = false
                val holder = blk.phis.firstOrNull { p -> p !== v && p.phiInputs!!.keys == v.phiInputs!!.keys &&
                    p.phiInputs!!.all { (k, e) -> val key = keys.getValue(k)
                        norm(e) == key || key.first && canon(e) == key.second } &&
                    p.phiInputs!!.entries.map { (k, e) -> keys.getValue(k).first && canon(e) == keys.getValue(k).second }.distinct().size == 1 } ?: continue
                holderCompressed = holder.phiInputs!!.entries.first().let { (k, e) -> keys.getValue(k).first && canon(e) == keys.getValue(k).second }
                val base: Expr = if (holderCompressed) Expr.Binary(BinOp.ADD, Expr.Entry(abi.heapBaseLoc, 8), Expr.Binary(BinOp.MUL, Expr.Use(holder), Expr.Const(8, 8), 8), 8) else Expr.Use(holder)
                val saved = typing; typing = true
                val t = try { refOf(base)?.second } catch (u: Unsupported) { null } finally { typing = saved }
                if (t != "java.lang.String") continue
                replace[v] = Expr.Ext(Expr.Load(Expr.Binary(BinOp.ADD, base, Expr.Const(4, 8), 8), 4), false, 8)
            }
        }
        if (replace.isEmpty()) return
        fun sub(e: Expr) = SsaBuilder.rewrite(e) { n -> if (n is Expr.Use && n.value in replace) replace.getValue(n.value) else null }
        for (x in ssa.values) { x.def = x.def?.let(::sub); x.phiInputs?.replaceAll { _, e -> sub(e) } }
        for (b in ssa.blocks.values) b.stmts.replaceAll { st -> when (st) {
            is Stmt.Store -> st.copy(target = sub(st.target), value = sub(st.value))
            is Stmt.Branch -> st.copy(cond = sub(st.cond))
            is Stmt.Return -> st.copy(env = st.env.mapValues { sub(it.value) })
            is Stmt.Call -> { st.site.env = st.site.env.mapValues { sub(it.value) }; st }
            else -> st
        } }
        for ((k, r) in calls.entries.toList()) calls[k] = r.copy(args = r.args.map(::sub))
    }
    fun emitMethod(): String {
        sinkStringValuePhis()
        recordFacts()
        calls.values.firstOrNull { it.delegation == "unresolved" }?.let { throw Unsupported(it.sig.name) }
        val hadVirtuals = calls.values.any { virtualOffset(it) != null }
        resolveVirtuals()
        // A method may return an indirect call unchanged. Publish its resolved
        // return type before requiring this method's signature to be complete.
        if (hadVirtuals) recordFacts()
        if ("?" in self.params || self.returnType == "?") throw Unsupported("signature not known yet: ${self.params} -> ${self.returnType}")
        calls.values.firstOrNull { (it.delegation == null || it.delegation in setOf("init", "factory-super")) && ("?" in it.sig.params || it.sig.returnType == "?") }?.let {
            throw Unsupported("callee signature not known yet: ${it.sig.owner}.${it.sig.name}${it.sig.params} -> ${it.sig.returnType}") }
        val statements = reachable.flatMap { ssa.blocks.getValue(it).stmts }
        val hubEscapes = ArrayList<Expr>()
        val hubClassCalls = ArrayList<Expr>()
        for (st in statements) when (st) {
            is Stmt.Store -> { hubEscapes.add(st.target); hubEscapes.add(st.value) }
            is Stmt.Call -> calls[st.site]?.let { r ->
                val paramTypes = if (r.sig.isStatic) r.sig.params else listOf(r.sig.owner) + r.sig.params
                r.args.forEachIndexed { idx, arg ->
                    if (r.delegation !in CONSTRUCTED && paramTypes.getOrNull(idx) == "java.lang.Class") {
                        hubClassCalls.add(arg)
                    } else {
                        hubEscapes.add(arg)
                    }
                }
            }
            is Stmt.Return -> when (self.returnType) {
                "void" -> {}
                "double", "float" -> st.env[abi.fpRetLoc]?.let(hubEscapes::add)
                else -> st.env[abi.intRetLoc]?.let(hubEscapes::add)
            }
            else -> {}
        }
        materializedHubValues = HubIdentityUses.prove(live,
            statements.filterIsInstance<Stmt.Branch>().map { it.cond },
            hubEscapes,
            hubClassCalls) { heapConstant(it) is io.vlinx.image.analyzer.ir0.analysis.data.instance.ClassInstanceInfo }
        computeDemand()
        countUses()
        // 需求分析没有到达的值(只被 Insert 的旧值位置引用等)不需要变量
        fun droppedResult(v: SsaValue) = (v.def as? Expr.CallResult)?.let { d ->
            val r = calls.entries.firstOrNull { it.key === d.call }?.value ?: return@let false
            if (r.delegation == "dropped") return@let true
            // 调用结果只在返回类型对应的寄存器里：整数/引用在 rax，浮点在 xmm0，void 没有结果
            val ret = if ((r.delegation == "init" && r.sig.name == "<init>") || r.delegation == "inlined-box") r.sig.owner else r.sig.returnType
            val expected = when (ret) { "void" -> null; "double", "float" -> abi.fpRetLoc; else -> abi.intRetLoc }
            r.delegation != "alloc-merged" && d.loc != expected && !(r.delegation == "alloc" || r.delegation == "alloc-merged" || r.sig.owner == "<new>") ||
                (r.sig.owner == "<new>" || r.delegation?.startsWith("alloc") == true) && d.loc != abi.intRetLoc
        } == true
        // phi 总要落成变量，先登记：其余值是否落变量要靠它们认出引用(比如字符串的内部字段)
        // 决定落不落变量时只做类型层面的判断，不渲染文本
        typing = true
        for (v in live) if (v.isPhi && (v in demand || v.def is Expr.CallResult) && materialized(v)) names[v] = "v${v.id}"
        for (v in live) if (!v.isPhi && (v in demand || v.def is Expr.CallResult) && !droppedResult(v) && materialized(v)) names[v] = "v${v.id}"
        val reachableCallSites = java.util.Collections.newSetFromMap(java.util.IdentityHashMap<CallSite, Boolean>())
        for (b in reachable) for (st in ssa.blocks.getValue(b).stmts) if (st is Stmt.Call) reachableCallSites.add(st.site)
        for (v in ssa.values) if ((v in demand || (useCount[v] ?: 0) > 0) &&
            (v.block in reachable || (v.def as? Expr.CallResult)?.call in reachableCallSites) &&
            v !in names && !v.isPhi && v.def is Expr.CallResult && !droppedResult(v) && materialized(v)
        ) {
            names[v] = "v${v.id}"
        }
        // 构造方法：工厂里分配出的那个对象就是 this
        if (ctorOwner != null) {
            val allocs = calls.filter { (_, r) -> r.delegation == "alloc" && r.sig.owner == ctorOwner }.keys
            if (!ConstructorAllocations.valid(ssa.blocks, ssa.entry, reachable, allocs, succ))
                throw Unsupported("constructor factory does not return exactly one path-local allocation of $ctorOwner")
            for (v in live) if ((v.def as? Expr.CallResult)?.let { it.call in allocs && it.loc == abi.intRetLoc } == true) names[v] = "this"
        }
        for (v in names.keys) types[v] = typeOf(v, HashSet())
        typing = false
        val succMap = reachable.associateWith { succ(it).filter { s -> s in reachable } }
        val monitors = calls.values.filter { it.delegation in setOf("monitor-enter", "monitor-exit") }
            .associateBy { it.site.address }
        val body = if (monitors.isEmpty()) Structurer(ssa.entry, succMap, Emitter()).run()
            else MonitorRegions.structure(ssa.entry, reachable, Emitter()) { a, b ->
                MonitorIdentity.same(monitors.getValue(a).args.single(), monitors.getValue(b).args.single())
            }
        val access = (if (ctorOwner != null || self.name == "<init>")
            facts.constructorAccess(ctorOwner ?: self.owner, self.params).ifEmpty { facts.methodAccess(selfAddress) }
            else facts.methodAccess(selfAddress)).let { a ->
                if (a == "private " && self.name.startsWith("lambda\$")) "" else a
            }
        val annotations = reflectedAnnotations
        val parsedGenericSig = annotations?.genericSignature
            ?.let { io.vlinx.image.analyzer.ClassCodeGenerator.parseMethodGenericJavaTypes(it) }
        val genericParams = parsedGenericSig?.first?.takeIf { it.size == self.params.size }
        val genericReturn = parsedGenericSig?.second
        fun renderGenericType(rawType: String, genType: String?): String {
            val g = genType ?: return sourceType(rawType)
            if ('<' !in g) return sourceType(rawType)
            if (Regex("(?<![A-Za-z0-9_$.])[A-Z](?![A-Za-z0-9_$])").containsMatchIn(g)) return sourceType(rawType)
            val fixed = Regex("[A-Za-z_][A-Za-z0-9_$.]*").replace(g) { m ->
                val tok = m.value
                if ('$' !in tok) tok
                else if (RuntimeDependencies.contains(binary, tok) || !hubs.isUser(tok)) tok.replace('$', '.')
                else tok
            }
            val erasedBase = fixed.substringBefore('<')
            return if (erasedBase == sourceType(rawType)) fixed else sourceType(rawType)
        }
        fun declaredParameters(): String = params.values.filter { it.first != "this" }.mapIndexed { index, parameter ->
            val prefix = annotations?.parameters?.getOrNull(index).orEmpty().joinToString(" ")
            val pType = renderGenericType(parameter.second, genericParams?.getOrNull(index))
            (if (prefix.isEmpty()) "" else "$prefix ") + "$pType ${parameter.first}"
        }.joinToString()
        val renderedReturn = renderGenericType(self.returnType, genericReturn)
        val header = if (ctorOwner != null) "$access${LambdaNames.toJavaIdentifier(ctorOwner).substringAfterLast('.')}(${params.values.joinToString { "${sourceType(it.second)} ${it.first}" }})"
            else if (self.name == "<clinit>") "private static void nia\$clinit()"
            // 单独编译出来的构造方法
            else if (self.name == "<init>") "$access${LambdaNames.toJavaIdentifier(self.owner).substringAfterLast('.')}(${params.values.filter { it.first != "this" }.joinToString { "${sourceType(it.second)} ${it.first}" }})"
            else if (isMain) "public static void main(String[] args)"
            else if (!self.isStatic) "public $renderedReturn ${self.name}(${declaredParameters()})"
            else "${access}static $renderedReturn ${self.name}(${declaredParameters()})"
        val out = StringBuilder()
        annotations?.method?.forEach { out.append(it).append('\n') }
        out.append("$header {\n")
        val superCalls = calls.values.filter { it.delegation == "factory-super" }
        if (superCalls.isNotEmpty()) {
            val call = superCalls.singleOrNull() ?: throw Unsupported("multiple factory constructor delegations")
            if (ctorOwner != call.sig.owner) throw Unsupported("factory constructor owner mismatch")
            if (call.site.handlers.isNotEmpty()) throw Unsupported("caught factory constructor delegation")
            val site = ssa.blocks.values.flatMap { it.stmts }.filterIsInstance<Stmt.Call>().single { it.site === call.site }
            // Delegation must be the first observable action of the factory,
            // and execute unconditionally before all user initialization.
            var block = ssa.blocks.getValue(ssa.entry)
            val seen = hashSetOf<Long>()
            var found = false
            while (!found) {
                if (!seen.add(block.start)) throw Unsupported("loop before factory constructor delegation")
                for (st in block.stmts) {
                    if (st === site) { found = true; break }
                    when (st) {
                        is Stmt.Call -> if (st.site !== call.allocation) throw Unsupported("call before factory constructor delegation")
                        is Stmt.Assign -> {
                            if (st.value.def?.let(ConstructorDelegation::observable) == true)
                                throw Unsupported("observation before factory constructor delegation")
                        }
                        else -> throw Unsupported("effect before factory constructor delegation")
                    }
                }
                if (!found) block = ssa.blocks[block.succ.singleOrNull()]
                    ?: throw Unsupported("conditional factory constructor delegation")
            }
            val arguments = call.args.drop(1).zip(call.sig.params).map { (arg, type) ->
                render(ConstructorDelegation.argument(arg) ?: throw Unsupported("computed factory super argument"), type)
            }
            out.append("    ").append(ConstructorDelegation.delegation(ctorOwner!!, call.constructorParent!!, arguments)).append('\n')
        }
        // Native inlining can produce a method larger than a class file can
        // represent. Use bounded CFG helpers with per-invocation shared state.
        // Constructors retain their mandatory Java super/this initialization.
        val printed = JavaPrinter.print(body, 1)
        if (ctorOwner == null && self.name != "<init>" && printed.count { !it.isWhitespace() } > 60_000) {
            if (monitors.isNotEmpty()) throw Unsupported("monitor region exceeds Java method size budget")
            outlinedReceiver = !self.isStatic
            val fields = linkedMapOf<String, String>()
            exceptionNames.values.forEach { fields[it] = "java.lang.Throwable" }
            names.forEach { (v, name) -> fields[name] = types.getValue(v) }
            out.append(LargeMethodEmitter.emit(ssa.entry, reachable.sorted(), Emitter(), fields, self.returnType, outlinedReceiver)
                .prependIndent("    "))
            if (staticDecls.isNotEmpty()) StaticFields.declarations.getOrPut(staticHome) { java.util.concurrent.ConcurrentHashMap() }.putAll(staticDecls)
            out.append("}\n")
            if (self.name == "<clinit>") out.append("static { nia\$clinit(); }\n")
            return out.toString()
        }
        for ((site, name) in exceptionNames.entries.sortedBy { it.key.address }) out.append("    java.lang.Throwable $name = null;\n")
        for ((v, name) in names.entries.sortedBy { it.key.id }) {
            if (name == "this") continue
            val t = types.getValue(v)
            out.append("    ${sourceType(t)} $name = ${defaultValue(t)};\n")
        }
        out.append(printed)
        if (staticDecls.isNotEmpty()) StaticFields.declarations.getOrPut(staticHome) { java.util.concurrent.ConcurrentHashMap() }.putAll(staticDecls)
        out.append("}\n")
        if (self.name == "<clinit>") out.append("static { nia\$clinit(); }\n")
        return out.toString()
    }

    // ---------------------------------------------------------------- 异常

    /**
     * 带异常边的普通调用：SVM 的异常边对调用点是"全部接住"，类型分派是处理块里的显式代码。
     * 输出成 try { 调用 } catch (Throwable t) { exN = t; }，随后按 exN 是否为空走向处理块或正常后继。
     */
    private val exceptionNames: Map<CallSite, String> by lazy {
        reachable.flatMap { b -> ssa.blocks.getValue(b).stmts.filterIsInstance<Stmt.Call>() }
            .filter { it.site.handlers.isNotEmpty() && calls[it.site]?.delegation !in THROWING }
            .associate { it.site to "ex" + it.site.address.toString(16) }
    }

    private val THROWING = setOf("throw", "throw-cast", "rethrow")

    /** 处理块拿到的异常对象：throw 的新对象、重新抛出的原对象，或普通调用抛出、被接住的对象 */
    private fun caught(c: Expr.Caught, want: String?): Pair<String, String> {
        val r = calls[c.call] ?: throw Unsupported("exception of an unresolved call")
        return when (r.delegation) {
            "throw", "throw-cast" -> (if (typing) "" else callText(r)) to r.sig.returnType
            "rethrow" -> { val t = exprType(r.args[0], HashSet()); (if (typing) "" else render(r.args[0], t)) to t }
            else -> (exceptionNames[c.call] ?: throw Unsupported("exception without a handler variable")) to "java.lang.Throwable"
        }
    }

    /** throw 语句：受检异常类型(不是 RuntimeException/Error 的子类型)经泛型辅助方法抛出，不改方法签名 */
    private fun throwText(value: String, type: String): String =
        if (hubs.isSubtype(type, "java.lang.RuntimeException") || hubs.isSubtype(type, "java.lang.Error")) value
        else if (hubs.isSubtype(type, "java.lang.Throwable")) "nia\$sneakyThrow($value)"
        else "nia\$sneakyThrow(((java.lang.Throwable) ${paren(value)}))"

    /** Bytecode-proved check whether a JDK or runtime-dependency method declares any checked exception in its `Exceptions` attribute. */
    private fun declaresCheckedException(sig: CoreSignature): Boolean {
        if (sig.owner.startsWith("<") || sig.name == "<clinit>") return false
        val jdk = PlatformJdk.homeFor(binary)
        fun methodsOf(cls: String): List<io.vlinx.image.analyzer.codegen.PlatformBytecode.Method> =
            RuntimeDependencies.methods(binary, cls)
                ?: jdk?.let { io.vlinx.image.analyzer.codegen.PlatformBytecode.methodsFromJdk(cls, it) }
                ?: io.vlinx.image.analyzer.codegen.PlatformBytecode.methods(cls)
        fun isChecked(ex: String): Boolean {
            if (ex == "java.lang.RuntimeException" || ex == "java.lang.Error") return false
            if (hubs.isSubtype(ex, "java.lang.RuntimeException") || hubs.isSubtype(ex, "java.lang.Error")) return false
            val jdkUnchecked = try {
                val c = Class.forName(ex, false, null)
                RuntimeException::class.java.isAssignableFrom(c) || Error::class.java.isAssignableFrom(c)
            } catch (_: Throwable) { false }
            return !jdkUnchecked
        }
        val visited = HashSet<String>()
        val queue = ArrayDeque<String>()
        queue.add(sig.owner)
        while (queue.isNotEmpty() && visited.size < 32) {
            val cls = queue.removeFirst()
            if (!visited.add(cls)) continue
            val ms = methodsOf(cls)
            val matched = ms.filter { m ->
                m.name == sig.name &&
                    ((sig.descriptor.isNotEmpty() && m.descriptor == sig.descriptor) ||
                        (sig.descriptor.isEmpty() && RuntimeDependencyFields.parseMethodDescriptor(m.descriptor)?.first == sig.params))
            }
            if (matched.isNotEmpty()) {
                return matched.any { m -> m.declaredExceptions.any(::isChecked) }
            }
            hubs.hub(cls)?.let { h ->
                h.superName?.let(queue::add)
                h.interfaces.forEach(queue::add)
            }
            RuntimeDependencies.superClass(binary, cls)?.let(queue::add)
        }
        return false
    }

    // ---------------------------------------------------------------- 跨方法事实与虚调用

    private val mapping get() = binary.svmMapping()

    /** 虚调用：接收者静态类型的全部可实例化子类型在 vtable 同一偏移上的方法(去掉运行时的无效入口桩) */
    private val callBlocks: Map<CallSite, Long> by lazy {
        buildMap {
            for (b in reachable) for (st in ssa.blocks.getValue(b).stmts)
                if (st is Stmt.Call) put(st.site, b)
        }
    }

    private fun virtualTargets(site: CallSite, r: CorePipeline.ResolvedCall, off: Long): Pair<String, List<Long>> {
        // 接收者可以是 条件 ? 甲 : 乙(编译器用条件传送选对象)：类型取两边的公共父类型
        fun refine(e: Expr, type: String): String =
            if (isRef(type) && type != "?" && type != "null") guardedType(e, type) ?: type else type
        fun receiverType(e: Expr, depth: Int = 0): String? {
            refOf(e)?.second?.let { return refine(e, it) }
            if (depth > 0) (try { exprType(e, HashSet()) } catch (t: Throwable) { null })?.takeIf { isRef(it) && it != "?" }?.let { return refine(e, it) }
            var x = e; var n = 0
            while (x is Expr.Use && x.value.def != null && n++ < 64) x = x.value.def!!
            if (x !is Expr.Select || depth > 8) return null
            val a = receiverType(x.yes, depth + 1) ?: return null; val b = receiverType(x.no, depth + 1) ?: return null
            return joinRefs(a, b)?.let { refine(e, it) }
        }
        // Inlined virtual dispatch can read subclass fields after a type guard.
        // Resolve the receiver on the call's path, just as when emitting its block.
        val saved = currentBlock
        val recvType = try {
            currentBlock = callBlocks[site] ?: saved
            receiverType(r.args[0])
        } finally { currentBlock = saved }
            ?: throw Unsupported("virtual call receiver ${deep(r.args[0])}")
        if (recvType.endsWith("[]")) throw Unsupported("virtual call on array")
        val targets = hubs.subtypes(recvType).filter { hubs.instanceSize(it.name) != null }.mapNotNull { hubs.vtableEntry(it, off) }
            .filter { m -> mapping.getMethodInfo(m)?.className?.startsWith("com.oracle.svm.") == false }.distinct()
        if (targets.isEmpty()) throw Unsupported("virtual call on $recvType +$off has no implementation")
        // A broad receiver type can expose unrelated methods at the same
        // physical vtable slot. Reject that set before recordFacts publishes
        // arguments/results to it, not only later when emitting the invocation.
        val names = targets.map { mapping.getMethodInfo(it)!!.methodName }.distinct()
        if (names.size != 1) throw Unsupported("virtual targets have different names $names")
        return recvType to targets
    }

    private fun virtualOffset(r: CorePipeline.ResolvedCall): Long? = r.delegation?.takeIf { it.startsWith("virtual:") }?.removePrefix("virtual:")?.toLong()

    /** 虚调用换成对接收者静态类型的实例调用：各实现的方法名与签名必须一致 */
    private fun resolveVirtuals() {
        // 某次调用返回的对象可以成为下一次虚调用的接收者，不能依赖 HashMap 的遍历顺序。
        while (true) {
            val pending = calls.entries.filter { virtualOffset(it.value) != null }
            if (pending.isEmpty()) return
            var progress = false
            var failure: Unsupported? = null
            for ((site, r) in pending) try {
                resolveVirtual(site, r, virtualOffset(r)!!)
                progress = true
            } catch (u: Unsupported) { if (failure == null) failure = u }
            if (!progress) throw failure ?: Unsupported("unresolved virtual calls")
        }
    }

    private fun noteSignatureDependency(target: Long, sig: CoreSignature? = null) {
        val info = mapping.getMethodInfo(target) ?: return
        if (!Signatures.isUserClass(binary, info.className) || RuntimeDependencies.contains(binary, info.className)) return
        if (sig == null || "?" in sig.params || sig.returnType == "?") facts.recordSignatureDependency(target)
    }

    private fun resolveVirtual(site: CallSite, r: CorePipeline.ResolvedCall, off: Long) {
        typing = true
        val (recvType, targets) = try { virtualTargets(site, r, off) } finally { typing = false }
        val name = mapping.getMethodInfo(targets.first())!!.methodName
        val resolvedTargets = targets.map { t ->
            val s = Signatures.at(binary, t)
            noteSignatureDependency(t, s)
            t to s
        }
        // When `recvType` (e.g. `java.util.Iterator`, `java.util.Set`, `java.util.Map`, `org.springframework.ui.Model`)
        // declares a matching public non-static method in JDK or `--runtime-classpath` bytecode, resolve directly to
        // that declared interface/supertype signature even if some vtable implementation is an internal GraalVM class
        // (e.g. `org.graalvm.collections.EconomicMapImpl$1$1.next`), a covariant-return override
        // (`RedirectAttributesModelMap.addAttribute` vs `ExtendedModelMap.addAttribute`), or a generic-erased bridge
        // specialization (`RegularEnumSet.add(Enum)` vs `Set.add(Object)`).
        fun declaredReceiverSig(owner: String, mName: String, knownParams: Set<List<String>>): CoreSignature? {
            val found = LinkedHashMap<Pair<List<String>, String>, CoreSignature>()
            val seen = HashSet<String>()
            val q = ArrayDeque<String>().apply { add(owner) }
            while (q.isNotEmpty() && seen.size < 64) {
                val cur = q.removeFirst()
                if (!seen.add(cur)) continue
                val depMs = RuntimeDependencies.methods(binary, cur)
                if (depMs != null) {
                    for (m in depMs) {
                        if (m.name != mName || (m.access and 0x0008) != 0 || (m.access and 0x0001) == 0 || (m.access and 0x1040) != 0) continue
                        val sig = Signatures.fromDescriptor(cur, mName, m.descriptor, isStatic = false, isPublic = true)
                        found.putIfAbsent(sig.params to sig.returnType, sig)
                    }
                } else {
                    val jdk = PlatformJdk.homeFor(binary)
                    val shapes = (jdk?.let { io.vlinx.image.analyzer.codegen.PlatformMethodLines.methodsFromJdk(cur, it) }
                        ?: io.vlinx.image.analyzer.codegen.PlatformMethodLines.methods(cur))
                    for (sh in shapes) {
                        if (sh.name != mName || sh.isStatic || !sh.isPublic || sh.isBridge) continue
                        val sig = Signatures.fromDescriptor(cur, mName, sh.descriptor, isStatic = false, isPublic = true)
                        found.putIfAbsent(sig.params to sig.returnType, sig)
                    }
                }
                if (found.isEmpty()) {
                    (hubs.hub(cur)?.superName ?: RuntimeDependencies.superClass(binary, cur))?.let { q.add(it) }
                    hubs.interfacesOf(cur).forEach(q::add)
                    RuntimeDependencies.interfaces(binary, cur).forEach(q::add)
                }
            }
            if (found.isEmpty()) return null
            val all = found.values.toList()
            all.singleOrNull()?.let { return it }
            if (knownParams.isNotEmpty()) {
                val arities = knownParams.map { it.size }.distinct()
                if (arities.size == 1) {
                    val byArity = all.filter { it.params.size == arities.single() }
                    byArity.singleOrNull()?.let { return it }
                    val exact = byArity.filter { it.params in knownParams }
                    exact.singleOrNull()?.let { return it }
                }
            }
            return null
        }
        val knownSigs = resolvedTargets.mapNotNull { it.second }.filter { !it.isStatic && "?" !in it.params && it.returnType != "?" }
        val declaredSig = if (!Signatures.isUserClass(binary, recvType) || RuntimeDependencies.contains(binary, recvType)) {
            declaredReceiverSig(recvType, name, knownSigs.map { it.params }.toSet())
        } else null
        val first: CoreSignature = if (declaredSig != null && (
                resolvedTargets.any { it.second == null } ||
                knownSigs.any { it.params != knownSigs.first().params || it.returnType != knownSigs.first().returnType }
            )
        ) {
            declaredSig
        } else {
            val consensus = knownSigs.firstOrNull()?.takeIf { f ->
                knownSigs.all { it.params == f.params && it.returnType == f.returnType }
            }
            fun declaresMatchingOverride(owner: String, sig: CoreSignature): Boolean {
                val seen = HashSet<String>()
                val q = ArrayDeque<String>().apply { add(owner) }
                while (q.isNotEmpty() && seen.size < 64) {
                    val cur = q.removeFirst()
                    if (!seen.add(cur)) continue
                    val shapes = Signatures.shapes(binary, cur, name)
                    if (shapes.any { sh ->
                            !sh.isStatic && Signatures.fromDescriptor(cur, name, sh.descriptor, false, sh.isPublic).let {
                                it.params == sig.params && it.returnType == sig.returnType
                            }
                        }) return true
                    (hubs.hub(cur)?.superName ?: RuntimeDependencies.superClass(binary, cur))?.let { q.add(it) }
                    hubs.interfacesOf(cur).forEach(q::add)
                }
                return false
            }
            fun uniqueProxyInterfaceSig(proxyCls: String): CoreSignature? {
                if (hubs.hub(proxyCls)?.superName != "java.lang.reflect.Proxy") return null
                val seen = HashSet<String>()
                val q = ArrayDeque<String>()
                hubs.interfacesOf(proxyCls).forEach(q::add)
                val found = LinkedHashMap<Pair<List<String>, String>, CoreSignature>()
                while (q.isNotEmpty() && seen.size < 128) {
                    val cur = q.removeFirst()
                    if (!seen.add(cur)) continue
                    for (sh in Signatures.shapes(binary, cur, name)) {
                        if (sh.isStatic) continue
                        val sig = Signatures.fromDescriptor(cur, name, sh.descriptor, false, sh.isPublic)
                        found.putIfAbsent(sig.params to sig.returnType, sig)
                    }
                    for (rm in EncodedReflectionSignatures.of(binary).declaredMethods(cur)) {
                        if (rm.name == name && (rm.modifiers and 0x0008) == 0) {
                            val sig = CoreSignature(cur, name, rm.params, rm.returnType, isStatic = false, isPublic = true)
                            found.putIfAbsent(sig.params to sig.returnType, sig)
                        }
                    }
                    hubs.interfacesOf(cur).forEach(q::add)
                    RuntimeDependencies.interfaces(binary, cur).forEach(q::add)
                }
                return found.values.singleOrNull()
            }
            val sigs = resolvedTargets.map { (t, s) ->
                if (s != null) s
                else {
                    val cls = mapping.getMethodInfo(t)?.className
                    val fromProxy = cls?.let(::uniqueProxyInterfaceSig)
                    if (fromProxy != null) fromProxy
                    else if (consensus != null && cls != null && declaresMatchingOverride(cls, consensus)) consensus.copy(owner = cls)
                    else throw Unsupported("no signature for virtual target ${mapping.getMethodName(t)}")
                }
            }
            val f0 = sigs.first()
            if (sigs.any { it.params != f0.params || it.returnType != f0.returnType || it.isStatic }) throw Unsupported("virtual targets disagree: ${sigs.map { it.params to it.returnType }}")
            if ("?" in f0.params || f0.returnType == "?") throw Unsupported("virtual target signature not known yet: ${f0.params}")
            f0
        }
        val sig = first.copy(owner = recvType, name = name, isStatic = false)
        // 接收者是接口/抽象类且没有自身或继承的实现时，才补抽象声明。
        if (Signatures.isUserClass(binary, recvType) && (hubs.isInterface(recvType) == true || hubs.isAbstract(recvType) == true) &&
            knownSigs.none { hubs.isSubtype(recvType, it.owner) } &&
            mapping.methodsOf(recvType, name).isEmpty())
            facts.recordVirtualAbstract(recvType, off, "public abstract ${sig.returnType} $name(${sig.params.mapIndexed { i, t -> "$t arg${i + 1}" }.joinToString()});")
        val args = sig.locations(abi.defaultStackParamBase, abi).mapIndexed { idx, (loc, type) ->
            if (idx == 0 && r.args.isNotEmpty()) r.args[0]
            else StackArguments.argument(site.env, loc, type) ?: throw Unsupported("argument $loc of virtual $name")
        }
        calls[site] = r.copy(sig = sig, args = args, delegation = null)
    }

    /**
     * 登记本方法里看得到的类型事实：调用用户方法的实参类型、返回值类型、用户对象字段的写入与读取方式。
     * 只登记类型推断确定了的值；推断不了的跳过(下一轮别的方法的事实补上之后可能就能推断了)。
     */
    private fun recordFacts() {
        val savedBlock = currentBlock
        typing = true
        collectingFacts = true
        try {
            // Heap-derived words are not integer evidence merely because of
            // their width. A nullable phi of compressed references can appear
            // as int before its independent class/layout facts are available.
            fun heapDerived(e: Expr): Boolean = HeapDerivedValues.contains(e)
            fun type(e: Expr): String? = try { exprType(e, HashSet()).takeIf { !(it in setOf("int", "long") && heapDerived(e)) } } catch (t: Throwable) { null }
            fun refType(e: Expr): String? = try { refOf(e)?.second } catch (t: Throwable) { null }
            // A catch/type-test edge (including a join with a null branch) can
            // prove a narrower stored value than its SSA declaration. Keep that
            // evidence in the field facts; the guard belongs to this store's block.
            fun storedReferenceType(e: Expr): String? {
                val t = refType(e) ?: type(e)?.takeIf(::isRef) ?: return null
                return guardedType(e, t) ?: nullableGuardedType(e, t) ?: t
            }
            fun storedReferenceTypes(e: Expr): Set<String> {
                val saved = currentBlock
                val seen = HashSet<Pair<SsaValue, Long?>>()
                val out = LinkedHashSet<String>()
                fun visit(value: Expr, block: Long?) {
                    currentBlock = block
                    storedReferenceType(value)?.let { out.add(it); return }
                    val x = stripAll(value)
                    when {
                        x is Expr.Use && x.value.isPhi -> if (seen.add(x.value to block)) {
                            x.value.phiInputs!!.forEach { (pred, input) -> visit(input, pred) }
                        }
                        x is Expr.Select -> { visit(x.yes, block); visit(x.no, block) }
                        x == Expr.Entry(abi.heapBaseLoc, 8) || (x as? Expr.Const)?.value == 0L -> {}
                        else -> out.add("ref?")
                    }
                }
                try { visit(e, saved) } finally { currentBlock = saved }
                return out.ifEmpty { setOf("ref?") }
            }
            fun staticSource(e: Expr): StaticFields.Field? {
                val load = peel(e, 4) as? Expr.Load ?: return null
                if (load.width != 4) return null
                return staticOf(load.address, 4)?.takeIf { it.kind == StaticFields.Kind.OBJECT }
            }
            fun decodedStaticSource(e: Expr): StaticFields.Field? {
                val add = stripAll(e) as? Expr.Binary ?: return null
                if (add.op != BinOp.ADD) return null
                val a = stripAll(add.a); val b = stripAll(add.b)
                val scaled = when {
                    a == Expr.Entry(abi.heapBaseLoc, 8) -> b
                    b == Expr.Entry(abi.heapBaseLoc, 8) -> a
                    else -> return null
                } as? Expr.Binary ?: return null
                if (scaled.op != BinOp.MUL || stripAll(scaled.b) != Expr.Const(8, 8)) return null
                return staticSource(scaled.a)
            }
            fun recordStaticValue(target: Long, e: Expr, seen: MutableSet<SsaValue> = HashSet()) {
                val x = peel(e, 4)
                if (x is Expr.Use && x.value.isPhi) {
                    if (seen.add(x.value)) x.value.phiInputs!!.values.forEach { recordStaticValue(target, it, seen) }
                    return
                }
                if (x is Expr.Select) {
                    recordStaticValue(target, x.yes, seen); recordStaticValue(target, x.no, seen); return
                }
                val reference = decompressed(x)
                val source = staticSource(x) ?: reference?.let(::decodedStaticSource)
                if (source != null) {
                    initialStaticReferenceType(source)?.let { facts.recordStaticReference(source.offset, it) }
                    facts.recordStaticReferenceCopy(target, source.offset)
                    return
                }
                val k = (x as? Expr.Const)?.value
                val t = when {
                    k == 0L -> null
                    k != null -> refType(Expr.Binary(BinOp.ADD, Expr.Entry(abi.heapBaseLoc, 8), Expr.Const((k and 0xffffffffL) * 8, 8), 8))
                    reference != null -> storedReferenceType(reference)
                    else -> compressedLoad(x) ?: type(e)
                }
                t?.takeIf(::isRef)?.let { facts.recordStaticReference(target, it) }
            }
            /** e 是某个用户字段读出的压缩引用解码后的值：(字段所在类, 偏移) */
            fun fieldSources(e: Expr, abstractWitness: Boolean = false): Set<Pair<String, Long>> {
                val x = stripAll(e) as? Expr.Binary ?: return emptySet()
                if (x.op != BinOp.ADD) return emptySet()
                val (h, sc) = stripAll(x.a).let { a -> if (a is Expr.Entry && a.loc == abi.heapBaseLoc) a to stripAll(x.b) else stripAll(x.b) to a }
                if (!(h is Expr.Entry && h.loc == abi.heapBaseLoc) || sc !is Expr.Binary || sc.op != BinOp.MUL || stripAll(sc.b) != Expr.Const(8, 8)) return emptySet()
                val out = LinkedHashSet<Pair<String, Long>>()
                val seen = HashSet<SsaValue>()
                val saved = currentBlock
                fun visit(value: Expr, block: Long?) {
                    when (value) {
                        is Expr.Use -> if (seen.add(value.value)) {
                            val v = value.value
                            if (v.def != null) visit(v.def!!, v.block)
                            else v.phiInputs?.forEach { (pred, input) -> visit(input, pred) }
                        }
                        is Expr.Ext -> if (!value.signed && value.a.width >= 4) visit(value.a, block)
                        is Expr.Trunc -> if (value.width >= 4) visit(value.a, block)
                        is Expr.Load -> if (value.width == 4) {
                            currentBlock = block
                            val a = try { address(value.address) } catch (t: Throwable) { null } ?: return
                            val static = a.reference?.second ?: refType(a.base) ?: return
                            val base = guardedType(a.base, static) ?: static
                            if (a.index != null || base.endsWith("[]") || !Signatures.isUserClass(binary, base)) return
                            val owner = fieldOwner(base, a.offset) ?: if (abstractWitness &&
                                AbstractReferenceFields.bounded(hubs.isAbstract(base) == true, hubs.isInterface(base) != false,
                                    a.offset, value.width, hubs.subtypes(base).mapNotNull { hubs.fixedFieldsSize(it.name) })) {
                                // The decode plus this positive hub test proves
                                // a real reference slot, even though abstract
                                // hubs have no allocation size of their own.
                                facts.recordFieldLoad(base, a.offset, 4, "ref")
                                base
                            } else null
                            owner?.let { out.add(it to a.offset) }
                        }
                        else -> {}
                    }
                }
                try { visit(sc.a, saved) } finally { currentBlock = saved }
                return out
            }
            fun fieldSource(e: Expr): Pair<String, Long>? = fieldSources(e).singleOrNull()
            for (proof in inlineReceiverTypes) {
                currentBlock = proof.block
                fieldSources(proof.receiver).forEach { (owner, offset) -> facts.recordFieldUse(owner, offset, proof.type) }
            }
            fun wordFieldSource(e: Expr): Pair<String, Long>? {
                val load = peel(e, 4) as? Expr.Load ?: return null
                if (load.width != 4) return null
                val a = try { address(load.address) } catch (u: Unsupported) { null } ?: return null
                val static = a.reference?.second ?: refType(a.base) ?: return null
                val owner = guardedType(a.base, static) ?: static
                if (a.index != null || a.offset < 4 || !Signatures.isUserClass(binary, owner) || enumField(owner, a) != null) return null
                return fieldOwner(owner, a.offset)?.let { it to a.offset }
            }
            // 调用结果(rax/xmm0)有没有被用到：所有调用处都不用结果的用户方法按 void 输出。
            // 只经过搬运(寄存器/栈槽之间的拷贝、截断扩展、phi)而最终没人读的值不算用到：
            // void 方法返回后 rax 里是残值，照样可能被溢出到栈槽
            val realUses = ArrayList<Pair<Expr, Int>>()
            val returnUses = ArrayList<Pair<Expr, Int>>()
            fun markUses(e: Expr, width: Int = e.width) { realUses.add(e to width) }
            fun scalarUses(e: Expr) { SsaBuilder.rewrite(e) { n ->
                val operands = when {
                    n is Expr.Float && n.kind != "i2f" -> n.args.map { it to it.width }
                    n is Expr.Flags && (n.kind == FlagKind.FCMP || n.kind == FlagKind.ARM_FCMP) -> listOf(n.a to n.operandWidth, n.b to n.operandWidth)
                    else -> emptyList()
                }
                for ((operand, width) in operands) if (width in setOf(4, 8))
                    for (source in FloatingReturns.sources(operand, width).orEmpty()) {
                        val target = source.target ?: continue
                        val owner = mapping.getMethodInfo(target)?.className ?: continue
                        if (Signatures.isUserClass(binary, owner))
                            facts.recordFloatingReturnUse(target, if (width == 4) "float" else "double")
                    }
                null
            } }
            for (b in reachable) {
                val blk = ssa.blocks.getValue(b)
                for (st in blk.stmts) when (st) {
                    is Stmt.Assign -> st.value.def?.let(::scalarUses)
                    is Stmt.Store -> { markUses(st.target, 8); markUses(st.value, st.width) }
                    is Stmt.Branch -> if (b !in forced) { markUses(st.cond); scalarUses(st.cond) }
                    is Stmt.Call -> {
                        val call = calls[st.site]
                        if (call == null) st.site.env.values.forEach { markUses(it) }
                        else {
                            val types = if (call.sig.isStatic) call.sig.params else listOf(call.sig.owner) + call.sig.params
                            for ((arg, type) in call.args.zip(types)) markUses(arg, when (type) {
                                "float", "int", "char", "short", "byte", "boolean" -> 4
                                else -> 8
                            })
                        }
                        if (call == null || call.delegation == "unresolved" || call.delegation?.startsWith("virtual:") != true) {
                            st.site.indirect?.let { markUses(it, 8) }
                        }
                    }
                    is Stmt.Return -> if (!isMain && selfAddress != 0L) {
                        // A return only forwards the two possible scalar ABI
                        // results. Whether they matter depends on this caller.
                        for (loc in listOf(abi.intRetLoc, abi.fpRetLoc))
                            st.env[loc]?.let { returnUses.add(it to 8) }
                    }
                    else -> {}
                }
            }
            val usedResults = ResultUses.calls(realUses)
            val forwardedResults = ResultUses.calls(returnUses)
            // This provenance rule also applies to provisional constructor signatures.
            // Recording a caller's guessed long here would poison a forwarded reference.
            val sourceParams = parameterLocations.withIndex().filter { self.isStatic || it.index != 0 }
                .associate { it.value.first to it.index }
            fun argument(target: Long, index: Int, e: Expr) {
                // A callback's argument may be produced outside its holder.
                // Keep actual result dependencies through wrapper parameters
                // so discovery can inspect those bodies without guessing types.
                for (site in ResultUses.calls(listOf(e to e.width))) {
                    val producer = site.target ?: continue
                    if (calls[site]?.sig?.returnType == "void") continue
                    val owner = mapping.getMethodInfo(producer)?.className ?: continue
                    if (Signatures.isUserClass(binary, owner)) facts.recordArgProducer(target, index, producer)
                }
                val guarded = if (ReferenceGuards.uniqueLoads(e, guardLoadCounts))
                    ReferenceGuards.positiveType(e, currentBlock, typeGuards,
                        { ssa.blocks[it]?.idom }, { hubs.commonSupertype(it.toList()) }) else null
                if (guarded != null) { facts.recordArg(target, index, guarded); return }
                val sources = if (!isMain && selfAddress != 0L) ArgumentFlow.parameters(e, sourceParams.keys) else null
                if (sources != null) sources.forEach { facts.recordArgSource(target, index, selfAddress, sourceParams.getValue(it)) }
                else (refType(e) ?: type(e))?.let { facts.recordArg(target, index, it) }
            }
            fun userArgs(target: Long, sig: CoreSignature, env: Map<Loc, Expr>, site: CallSite) {
                facts.recordResultUse(target, site in usedResults)
                if (site in forwardedResults) facts.recordResultForward(target, selfAddress)
                else if (site !in usedResults) facts.recordResultDiscard(target)
                for ((i, lt) in sig.locations(abi.defaultStackParamBase, abi).withIndex()) {
                    val e = env[lt.first] ?: continue
                    if (!isMain && selfAddress != 0L) {
                        // Use all ABI registers, including ones missing from the
                        // current provisional signature. Do not infer an object
                        // type from this use: callers still supply type evidence.
                        for (width in Signatures.parameterUseWidths(binary, target, lt.first, lt.second)) {
                            ArgumentFlow.parameters(e, argumentRegisters)?.forEach { loc ->
                                facts.recordForwardedEntry(selfAddress, (loc as Loc.Reg).name, width)
                            }
                        }
                    }
                    argument(target, i, e)
                    // 字段读出的引用原样传给已知类型的形参：字段的值必须能赋给这个形参
                    if (isRef(lt.second) && lt.second != "?") fieldSource(e)?.let { (o, off) -> facts.recordFieldUse(o, off, lt.second) }
                }
            }
            // 当压缩引用解码(r14 + x*8)的读取
            val refLoads = HashMap<Expr, MutableSet<Long>>()
            fun terms(e: Expr, out: MutableList<Expr>) { val x = stripAll(e); if (x is Expr.Binary && x.op == BinOp.ADD) { terms(x.a, out); terms(x.b, out) } else out.add(x) }
            val narrowLoads = HashMap<Expr, MutableSet<String>>()
            fun scan(e: Expr?, block: Long) {
                if (e == null) return
                SsaBuilder.rewrite(e) { n ->
                    if (n is Expr.Binary && n.op == BinOp.ADD) {
                        val ts = ArrayList<Expr>(); terms(n, ts)
                        // 乘 8 的项只有一个时才是解码的那个引用；有两个(如 long 数组元素 r14 + 数组*8 + 下标*8)时分不清，不记
                        if (ts.any { it is Expr.Entry && it.loc == abi.heapBaseLoc })
                            ts.filter { t -> t is Expr.Binary && t.op == BinOp.MUL && stripAll(t.b) == Expr.Const(8, 8) }.singleOrNull()
                                ?.let { t -> refLoads.getOrPut(peel((t as Expr.Binary).a, 4)) { HashSet() }.add(block) }
                    }
                    if (n is Expr.Ext) { val l = peel(n.a, 1); if (l is Expr.Load && l.width <= 2) narrowLoads.getOrPut(l) { HashSet() }.add(if (n.signed) "sext" else "zext") }
                    // 读进 xmm 寄存器或直接参与浮点运算：浮点字段
                    if (n is Expr.Insert && n.width == 16) { val l = peel(n.b, 4); if (l is Expr.Load) narrowLoads.getOrPut(l) { HashSet() }.add("fp") }
                    // 整数转浮点(i2f)的实参是整数，不算浮点读取
                    if (n is Expr.Float && !n.kind.startsWith("i2")) for (arg in n.args) { val l = peel(arg, 4); if (l is Expr.Load) narrowLoads.getOrPut(l) { HashSet() }.add("fp") }
                    null
                }
            }
            // 窄字段写入的值(剥掉扩展/截断)：同一个值又传给 char/boolean 形参时，字段就是那个类型
            val narrowStores = HashMap<Expr, Pair<String, Long>>()
            fun core(e: Expr): Expr { var x = stripAll(e); while (x is Expr.Ext || x is Expr.Trunc || x is Expr.Insert) x = stripAll(when (x) { is Expr.Ext -> x.a; is Expr.Trunc -> x.a; else -> (x as Expr.Insert).b }); return x }
            for (b in reachable) for (st in ssa.blocks.getValue(b).stmts) if (st is Stmt.Store && st.width <= 2) {
                val a = try { address(st.target) } catch (x: Throwable) { null } ?: continue
                val base = a.reference?.second ?: refType(a.base) ?: continue
                if (a.index != null || base.endsWith("[]") || !Signatures.isUserClass(binary, base)) continue
                val o = fieldOwner(base, a.offset) ?: continue
                narrowStores[core(st.value)] = o to a.offset
            }
            val loads = LinkedHashMap<Expr.Load, MutableSet<Long>>()
            fun collect(e: Expr?, block: Long) { if (e != null) SsaBuilder.rewrite(e) { n ->
                if (n is Expr.Load) loads.getOrPut(n) { LinkedHashSet() }.add(block)
                null
            } }
            // Discover reference decodes before publishing types of copied field
            // values. Otherwise an earlier null clear can temporarily make its
            // source field look like int and permanently poison another field.
            for (b in reachable) {
                val blk = ssa.blocks.getValue(b)
                for (p in blk.phis) p.phiInputs!!.forEach { (pred, e) -> scan(e, pred); collect(e, pred) }
                for (st in blk.stmts) when (st) {
                    is Stmt.Assign -> { scan(st.value.def, b); collect(st.value.def, b) }
                    is Stmt.Store -> { scan(st.target, b); scan(st.value, b); collect(st.target, b); collect(st.value, b) }
                    is Stmt.Branch -> { scan(st.cond, b); collect(st.cond, b) }
                    is Stmt.Call -> st.site.env.values.forEach { scan(it, b); collect(it, b) }
                    is Stmt.Return -> st.env.values.forEach { scan(it, b); collect(it, b) }
                    else -> {}
                }
            }
            fun recordLoads() {
                for ((load, kinds) in narrowLoads) if ("fp" in kinds)
                    staticOf((load as? Expr.Load)?.address ?: continue, load.width)?.takeIf { it.kind == StaticFields.Kind.PRIMITIVE }
                        ?.let { facts.recordStaticFloating(it.offset, load.width) }
                for ((l, blocks) in loads) for (block in blocks) {
                    currentBlock = block
                    val a = try { address(l.address) } catch (t: Throwable) { null } ?: continue
                    val static = a.reference?.second ?: refType(a.base) ?: continue
                    val base = try { guardedType(a.base, static) ?: static } catch (u: Unsupported) { continue }
                    if (a.index != null || a.offset < 4 || base.endsWith("[]") || !Signatures.isUserClass(binary, base) || enumField(base, a) != null) continue
                    // Equal address expressions in disjoint type branches can read different fields.
                    // A decode in another branch must not classify this load as a reference.
                    val reference = refLoads[l].orEmpty().any { use ->
                        var at = use
                        val seen = HashSet<Long>()
                        while (at != block && seen.add(at)) at = ssa.blocks[at]?.idom ?: break
                        at == block
                    }
                    val kinds = narrowLoads[l].orEmpty() + if (reference) setOf("ref") else emptySet()
                    val owner = fieldOwner(base, a.offset) ?: continue
                    if (kinds.isEmpty()) facts.recordFieldLoad(owner, a.offset, l.width, "plain")
                    for (k in kinds) facts.recordFieldLoad(owner, a.offset, l.width, k)
                    if (System.getenv("NIA_FACTS_DEBUG") == "1") io.vlinx.logging.Logger.INFO("fact-load-src ${self.name} +${a.offset} $kinds ${deep(l.address)}")
                }
            }
            // A successful hub test also proves a possible value of the loaded reference
            // field, even when the corresponding allocation was scalar-replaced.
            for (b in reachable) {
                val block = ssa.blocks.getValue(b)
                val branch = block.stmts.lastOrNull() as? Stmt.Branch ?: removedBranches[b] ?: continue
                val test = hubTest(branch) ?: continue
                val condition = stripUse(branch.cond) as Expr.Cond
                val equal = if (condition.cc == Cc.E) branch.taken else branch.fallthrough
                if (equal !in block.succ) continue
                // The equal edge may join other predecessors. It cannot narrow that
                // whole block, but the test still supplies a possible field value.
                currentBlock = b
                fieldSources(test.first, abstractWitness = true).forEach { (owner, offset) ->
                    facts.recordFieldReferenceType(owner, offset, test.second)
                }
            }
            recordLoads()
            // An outlined callback may have no analyzed caller that names its
            // reference parameter. Reuse structural storage contracts, without
            // guessing a class from an offset or an inlined method's name.
            if (self.isStatic && !isMain && selfAddress != 0L) {
                for ((index, parameter) in parameterLocations.withIndex()) {
                    val gcOnly = parameter.second == "java.lang.Object" &&
                        facts.argType(selfAddress, index) == null &&
                        parameter.first in Signatures.gcEntryReferences(binary, selfAddress)
                    if (parameter.second != "?" && !gcOnly && facts.structuralSlots(parameter.second) == null) continue
                    val slots = EntryStorage.prove(ssa, parameter.first, { site ->
                        calls[site]?.takeUnless { it.delegation == "unresolved" || it.delegation?.startsWith("virtual:") == true }
                            ?.args ?: site.env.values
                    }, { ret ->
                        when (self.returnType) {
                            "void" -> emptyList()
                            "float", "double" -> listOfNotNull(ret.env[abi.fpRetLoc])
                            "?" -> listOfNotNull(ret.env[abi.intRetLoc], ret.env[abi.fpRetLoc])
                            else -> listOfNotNull(ret.env[abi.intRetLoc])
                        }
                    }, { load -> narrowLoads[load].orEmpty() + if (load in refLoads) setOf("ref") else emptySet() })
                    facts.recordEntryStorage(selfAddress, index, self.owner, slots)
                }
            }
            // A reference can retain its field-access requirements even when
            // allocation folding erased every observation of its nominal class.
            // First reject escaping/type-observing uses, before publishing a
            // structural type into the ordinary cross-method inference.
            val structuralCandidates = linkedSetOf<Pair<String, Long>>()
            for ((load, blocks) in loads) for (block in blocks) {
                currentBlock = block
                val source = wordFieldSource(load) ?: continue
                if (RuntimeDependencies.contains(binary, source.first)) continue
                if (!facts.fieldHasReferenceAccess(source.first, source.second)) continue
                val type = facts.field(source.first, source.second)?.second
                if (type == null || facts.structuralSlots(type) != null) structuralCandidates.add(source)
            }
            fun borrowedFields(expression: Expr): Set<Pair<String, Long>> = StructuralFields.references(expression) { e ->
                val decoded = fieldSources(e)
                if (decoded.isNotEmpty()) decoded.intersect(structuralCandidates) else
                    if (e is Expr.Load) wordFieldSource(e)?.takeIf { it in structuralCandidates }?.let(::setOf).orEmpty() else emptySet()
            }
            fun rejectStructural(e: Expr) = borrowedFields(e).forEach { (owner, off) -> facts.blockStructural(owner, off) }
            if (structuralCandidates.isNotEmpty()) {
                for (b in reachable) {
                    currentBlock = b
                    for (st in ssa.blocks.getValue(b).stmts) when (st) {
                        is Stmt.Call -> {
                            val call = calls[st.site]
                            val args = if (call == null || call.delegation == "unresolved") st.site.env.values else call.args
                            args.forEach(::rejectStructural)
                            st.site.indirect?.let(::rejectStructural)
                        }
                        is Stmt.Return -> st.env.values.forEach(::rejectStructural)
                        is Stmt.Store -> { rejectStructural(st.value); rejectStructural(st.target) }
                        is Stmt.Branch -> rejectStructural(st.cond)
                        is Stmt.Intrinsic -> st.args.forEach(::rejectStructural)
                        else -> {}
                    }
                }
                for ((load, blocks) in loads) for (block in blocks) {
                    currentBlock = block
                    val a = StructuralFields.address(load.address)
                    val sources = a?.let { fieldSources(it.first) }.orEmpty()
                    if (a == null || sources.size != 1) { rejectStructural(load.address); continue }
                    if (sources.single() !in structuralCandidates) continue
                    val (owner, offset) = sources.single()
                    val kinds = narrowLoads[load].orEmpty() + if (load in refLoads) setOf("ref") else emptySet()
                    facts.recordStructuralRead(owner, offset, a.second, load.width, kinds)
                }
            }
            for (b in reachable) {
                currentBlock = b
                val blk = ssa.blocks.getValue(b)
                for (st in blk.stmts) {
                    if (st is Stmt.Call) {
                        val r = calls[st.site] ?: continue
                        if (r.delegation == "alloc" || r.delegation == "alloc-reflected") facts.recordAllocation(selfAddress, r.sig.owner)
                        // Platform signatures and concat recipes provide independent scalar widths.
                        // A guessed user signature must not become evidence for another signature.
                        if (!Signatures.isUserClass(binary, r.sig.owner) || RuntimeDependencies.contains(binary, r.sig.owner)) {
                            val ps = if (r.sig.isStatic) r.sig.params else listOf(r.sig.owner) + r.sig.params
                            if (r.delegation == null || r.delegation == "inlined-concat") {
                                for ((e, t) in r.args.zip(ps)) if (t == "int") {
                                    for (read in IntegerFieldUses.reads(e, b)) {
                                        currentBlock = read.block
                                        wordFieldSource(read.load)?.let { (owner, offset) ->
                                            facts.recordFieldUse(owner, offset, "int")
                                        }
                                    }
                                }
                                currentBlock = b
                                for ((e, t) in r.args.zip(ps)) if (isRef(t) && t != "?" && t != "java.lang.Object") {
                                    fieldSource(e)?.let { (owner, offset) ->
                                        facts.recordFieldUse(owner, offset, t)
                                    }
                                }
                            }
                            for ((e, t) in r.args.zip(ps)) if (t in FLOATS) {
                                for (source in FloatingReturns.sources(e, floatWidth(t)).orEmpty()) {
                                    val target = source.target ?: continue
                                    val owner = mapping.getMethodInfo(target)?.className ?: continue
                                    if (Signatures.isUserClass(binary, owner)) facts.recordFloatingReturnUse(target, t)
                                }
                            }
                        }
                        // 窄字段读出后原样传给 char/boolean/byte/short 形参：记下字段的用法
                        if (r.delegation == null || r.delegation == "throw") {
                            val ps = if (r.sig.isStatic) r.sig.params else listOf(r.sig.owner) + r.sig.params
                            for ((e, t) in r.args.zip(ps)) if (t in setOf("char", "boolean", "byte", "short")) {
                                narrowStores[core(e)]?.let { (o, off) -> facts.recordFieldUse(o, off, t) }
                                val l = peel(e, 1) as? Expr.Load ?: continue
                                if (l.width > 2) continue
                                val a = try { address(l.address) } catch (x: Throwable) { null } ?: continue
                                val static = a.reference?.second ?: refType(a.base) ?: continue
                                val base = guardedType(a.base, static) ?: static
                                if (a.index != null || base.endsWith("[]") || !Signatures.isUserClass(binary, base)) continue
                                fieldOwner(base, a.offset)?.let { facts.recordFieldUse(it, a.offset, t) }
                            }
                        }
                        val amarOwner = "org.springframework.beans.factory.aot.AutowiredMethodArgumentsResolver"
                        fun extractMethodName(forCall: CorePipeline.ResolvedCall): String? {
                            val arg0 = forCall.args.firstOrNull() ?: return null
                            return (heapConstant(arg0) as? io.vlinx.image.analyzer.ir0.analysis.data.instance.StringInstanceInfo)?.value
                                ?: (stripAll(arg0) as? Expr.Apply)?.takeIf { it.owner == "java.lang.String" && it.name == "<literal>" }?.descriptor
                                ?: (peel(arg0, 4) as? Expr.Const)?.value?.takeIf { it != 0L }?.let {
                                    (binary.getInstanceFromHeap((it and 0xffffffffL) * 8)?.value as? io.vlinx.image.analyzer.ir0.analysis.data.instance.StringInstanceInfo)?.value
                                }
                        }
                        fun findForMethodCall(expr: Expr): CorePipeline.ResolvedCall? {
                            val directSite = (stripAll(expr) as? Expr.CallResult)?.call ?: freshObjectSite(expr)
                            val direct = directSite?.let { calls[it] }
                            if (direct != null && direct.sig.owner == amarOwner && direct.sig.name in setOf("forMethod", "forRequiredMethod")) return direct
                            if (directSite != null && direct?.delegation == "alloc-merged") {
                                calls.values.firstOrNull {
                                    it.allocation === directSite && it.delegation == "init" &&
                                        it.sig.owner == amarOwner && it.sig.name in setOf("forMethod", "forRequiredMethod")
                                }?.let { return it }
                            }
                            return ResultUses.calls(listOf(expr to 8)).mapNotNull { calls[it] }
                                .filter { it.sig.owner == amarOwner && it.sig.name in setOf("forMethod", "forRequiredMethod") }
                                .distinct().singleOrNull()
                        }
                        if (r.sig.owner == amarOwner && r.sig.name == "resolve" && r.args.size == 3) {
                            val forCall = findForMethodCall(r.args[0])
                            val methodName = forCall?.let(::extractMethodName)
                            val lambdaClass = refType(r.args[2]) ?: type(r.args[2])
                            if (System.getenv("NIA_AUTOWIRED_DEBUG") == "1") {
                                io.vlinx.logging.Logger.INFO("aw-resolve3 in ${self.owner}.${self.name}: forCall=${forCall?.sig} name=$methodName lambda=$lambdaClass")
                            }
                            if (methodName != null && lambdaClass != null && Signatures.isUserClass(binary, lambdaClass)) {
                                facts.recordAutowiredMethodLambda(methodName, lambdaClass)
                            }
                        } else if (r.sig.owner == "org.springframework.beans.factory.aot.BeanInstanceSupplier" &&
                            r.sig.name == "withGenerator" && r.args.size == 2
                        ) {
                            val bisOwner = "org.springframework.beans.factory.aot.BeanInstanceSupplier"
                            val directBisSite = (stripAll(r.args[0]) as? Expr.CallResult)?.call ?: freshObjectSite(r.args[0])
                            val directBis = directBisSite?.let { calls[it] }
                            val forFactoryCall = if (directBis != null && directBis.sig.owner == bisOwner &&
                                directBis.sig.name == "forFactoryMethod" && directBis.args.size >= 2
                            ) directBis else ResultUses.calls(listOf(r.args[0] to 8)).mapNotNull { calls[it] }
                                .filter { it.sig.owner == bisOwner && it.sig.name == "forFactoryMethod" && it.args.size >= 2 }
                                .distinct().singleOrNull()
                            if (forFactoryCall != null) {
                                val clsArg = forFactoryCall.args[0]
                                val nameArg = forFactoryCall.args[1]
                                val declClass = (heapConstant(clsArg) as? io.vlinx.image.analyzer.ir0.analysis.data.instance.ClassInstanceInfo)?.name
                                    ?: (peel(clsArg, 4) as? Expr.Const)?.value?.takeIf { it != 0L }?.let {
                                        (binary.getInstanceFromHeap((it and 0xffffffffL) * 8)?.value as? io.vlinx.image.analyzer.ir0.analysis.data.instance.ClassInstanceInfo)?.name
                                    }
                                val methodName = (heapConstant(nameArg) as? io.vlinx.image.analyzer.ir0.analysis.data.instance.StringInstanceInfo)?.value
                                    ?: (stripAll(nameArg) as? Expr.Apply)?.takeIf { it.owner == "java.lang.String" && it.name == "<literal>" }?.descriptor
                                    ?: (peel(nameArg, 4) as? Expr.Const)?.value?.takeIf { it != 0L }?.let {
                                        (binary.getInstanceFromHeap((it and 0xffffffffL) * 8)?.value as? io.vlinx.image.analyzer.ir0.analysis.data.instance.StringInstanceInfo)?.value
                                    }
                                val lambdaClass = refType(r.args[1]) ?: type(r.args[1])
                                if (declClass != null && methodName != null && lambdaClass != null &&
                                    Signatures.isUserClass(binary, declClass) && Signatures.isUserClass(binary, lambdaClass)
                                ) {
                                    facts.recordBeanFactoryGenerator(lambdaClass, declClass, methodName)
                                }
                            }
                        } else if (!r.sig.isStatic && r.sig.name in setOf("accept", "acceptWithException") && r.args.size == 2) {
                            val resolveCall = ResultUses.calls(listOf(r.args[1] to 8)).mapNotNull { calls[it] }
                                .filter { it.sig.owner == amarOwner && it.sig.name == "resolve" && it.args.size == 2 }
                                .distinct().singleOrNull()
                            val forCall = resolveCall?.let { findForMethodCall(it.args[0]) }
                            val methodName = forCall?.let(::extractMethodName)
                            val lambdaClass = refType(r.args[0]) ?: type(r.args[0])
                            if (System.getenv("NIA_AUTOWIRED_DEBUG") == "1" && resolveCall != null) {
                                io.vlinx.logging.Logger.INFO("aw-accept in ${self.owner}.${self.name}: forCall=${forCall?.sig} name=$methodName lambda=$lambdaClass")
                            }
                            if (methodName != null && lambdaClass != null && Signatures.isUserClass(binary, lambdaClass)) {
                                facts.recordAutowiredMethodLambda(methodName, lambdaClass)
                            }
                        } else if (r.sig.owner == "org.springframework.beans.factory.aot.BeanInstanceSupplier" &&
                            r.sig.name == "withGenerator" && r.args.size == 2
                        ) {
                            val bisOwner = "org.springframework.beans.factory.aot.BeanInstanceSupplier"
                            val directBisSite = (stripAll(r.args[0]) as? Expr.CallResult)?.call ?: freshObjectSite(r.args[0])
                            val directBis = directBisSite?.let { calls[it] }
                            val forFactoryCall = if (directBis != null && directBis.sig.owner == bisOwner &&
                                directBis.sig.name == "forFactoryMethod" && directBis.args.size >= 2
                            ) directBis else ResultUses.calls(listOf(r.args[0] to 8)).mapNotNull { calls[it] }
                                .filter { it.sig.owner == bisOwner && it.sig.name == "forFactoryMethod" && it.args.size >= 2 }
                                .distinct().singleOrNull()
                            if (forFactoryCall != null) {
                                val clsArg = forFactoryCall.args[0]
                                val nameArg = forFactoryCall.args[1]
                                val declClass = (heapConstant(clsArg) as? io.vlinx.image.analyzer.ir0.analysis.data.instance.ClassInstanceInfo)?.name
                                    ?: (peel(clsArg, 4) as? Expr.Const)?.value?.takeIf { it != 0L }?.let {
                                        (binary.getInstanceFromHeap((it and 0xffffffffL) * 8)?.value as? io.vlinx.image.analyzer.ir0.analysis.data.instance.ClassInstanceInfo)?.name
                                    }
                                val methodName = (heapConstant(nameArg) as? io.vlinx.image.analyzer.ir0.analysis.data.instance.StringInstanceInfo)?.value
                                    ?: (stripAll(nameArg) as? Expr.Apply)?.takeIf { it.owner == "java.lang.String" && it.name == "<literal>" }?.descriptor
                                    ?: (peel(nameArg, 4) as? Expr.Const)?.value?.takeIf { it != 0L }?.let {
                                        (binary.getInstanceFromHeap((it and 0xffffffffL) * 8)?.value as? io.vlinx.image.analyzer.ir0.analysis.data.instance.StringInstanceInfo)?.value
                                    }
                                val lambdaClass = refType(r.args[1]) ?: type(r.args[1])
                                if (declClass != null && methodName != null && lambdaClass != null &&
                                    Signatures.isUserClass(binary, declClass) && Signatures.isUserClass(binary, lambdaClass)
                                ) {
                                    facts.recordBeanFactoryGenerator(lambdaClass, declClass, methodName)
                                }
                            }
                        }
                        val directTarget = st.site.target
                        val off = virtualOffset(r)
                        if (off != null) {
                            val targets = try { virtualTargets(st.site, r, off).second } catch (t: Throwable) { continue }
                            for (m in targets) {
                                val msig = Signatures.at(binary, m)
                                noteSignatureDependency(m, msig)
                                msig?.let { userArgs(m, it, st.site.env, st.site) }
                            }
                        } else if (r.delegation == "unresolved" && directTarget != null) {
                            noteSignatureDependency(directTarget, Signatures.at(binary, directTarget))
                        } else if ((r.delegation == null || r.delegation in setOf("init", "factory-super")) && directTarget != null) {
                            noteSignatureDependency(directTarget, r.sig)
                            if (Signatures.isUserClass(binary, r.sig.owner)) userArgs(directTarget, r.sig, st.site.env, st.site)
                        }
                        // 签名还没认出的用户类构造工厂：按通用寄存器顺序登记实参类型，供工厂的签名推断用
                        if (directTarget != null &&
                            mapping.getMethodName(directTarget).orEmpty().let { it.contains("FactoryMethodHolder.") || it.contains("FactoryThrowMethodHolder.") })
                            abi.intParamLocs.forEachIndexed { i, loc ->
                                st.site.env[loc]?.let { e -> argument(directTarget, i, e) } }
                    }
                    if (st is Stmt.Return && !isMain && selfAddress != 0L && self.returnType !in ProgramFacts.PRIMITIVE && self.returnType != "void")
                        st.env[abi.intRetLoc]?.let { e ->
                            val sources = ArgumentFlow.parameters(e, sourceParams.keys)
                            if (sources != null) sources.forEach { facts.recordReturnParameter(selfAddress, sourceParams.getValue(it)) }
                            else (refType(e) ?: type(e))?.let { rt ->
                                val narrowed = if (isRef(rt) && rt != "?" && rt != "null") guardedType(e, rt) ?: rt else rt
                                facts.recordReturn(selfAddress, narrowed)
                            }
                        }
                    if (st is Stmt.Store) {
                        val staticSlot = staticOf(st.target, st.width)
                        if (staticSlot?.kind == StaticFields.Kind.OBJECT && st.width == 4) {
                            recordStaticValue(staticSlot.offset, st.value)
                            continue
                        }
                        val a = try { address(st.target) } catch (t: Throwable) { null } ?: continue
                        val guessedWidth = GuessedStores.contains(st, a.offset)
                        val static = a.reference?.second ?: refType(a.base) ?: continue
                        val base = guardedType(a.base, static) ?: static
                        if (a.index != null || a.offset < 4 || base.endsWith("[]") ||
                            !Signatures.isUserClass(binary, base) || RuntimeDependencies.contains(binary, base) ||
                            enumField(base, a) != null) continue
                        if (objectZeroInit(st, a)) continue
                        // A copied field may still have a provisional primitive
                        // type before another method establishes its reference
                        // writes. Keep the dependency so later evidence replaces
                        // that guess instead of permanently mixing int and ref.
                        val copiedWord = if (st.width == 4 && !guessedWidth)
                            (peel(st.value, 4) as? Expr.Load)?.takeIf { it.width == 4 } else null
                        val copiedField = copiedWord?.let(::wordFieldSource)
                        if (copiedField != null) {
                            facts.recordFieldCopy(fieldOwner(base, a.offset) ?: continue, a.offset, copiedField.first, copiedField.second)
                            continue
                        }
                        // Structural getters describe access widths while the
                        // receiver's nominal type is unresolved. Their primitive
                        // result must not become permanent field-store evidence;
                        // a later round may prove this copied word is a reference.
                        val structuralCopy = copiedWord?.let { load ->
                            val source = try { address(load.address) } catch (u: Unsupported) { null }
                            val type = source?.let { it.reference?.second ?: refType(it.base) }
                            type != null && facts.structuralSlots(type) != null
                        } == true
                        if (ctorOwner != null && !guessedWidth && st.width == 4) {
                            val source = decompressed(st.value)
                            val slots = parameterLocations.withIndex().associate { it.value.first to it.index }
                            source?.let { ArgumentFlow.parameters(it, slots.keys) }?.forEach { loc ->
                                facts.recordArgFieldUse(selfAddress, slots.getValue(loc), base, a.offset)
                            }
                        }
                        // A phi can combine a proven allocation with a read of
                        // this same field. Publish the independent inputs even
                        // before the whole phi can be typed, preserving unknown
                        // reference inputs and their predecessor guard context.
                        val sourceReference = if (st.width == 4) decompressed(st.value) else null
                        if (sourceReference != null) {
                            val owner = fieldOwner(base, a.offset) ?: continue
                            val sources = if (!guessedWidth && !isMain && selfAddress != 0L)
                                ArgumentFlow.parameters(sourceReference, sourceParams.keys) else null
                            val guarded = if (sources != null && ReferenceGuards.uniqueLoads(sourceReference, guardLoadCounts))
                                ReferenceGuards.positiveType(sourceReference, currentBlock, typeGuards,
                                    { ssa.blocks[it]?.idom }, { hubs.commonSupertype(it.toList()) })
                                    ?: nullableGuardedType(sourceReference, refType(sourceReference) ?: "java.lang.Object")
                                else null
                            if (sources != null && guarded == null) {
                                // Retain the actual incoming-value provenance. When `self` already has a concrete
                                // declared parameter type (e.g. from `DynamicHub$ReflectionMetadata` on a Spring
                                // `@ModelAttribute` / `@GetMapping` entry point with no native callers), record it directly.
                                val concreteParamType = sources.mapNotNull { loc ->
                                    params[loc]?.second?.takeIf { t -> isRef(t) && t != "?" && t != "null" && t != "java.lang.Object" }
                                }.distinct().singleOrNull()
                                if (concreteParamType != null && sources.size == 1) {
                                    facts.recordFieldStore(owner, a.offset, st.width, concreteParamType)
                                } else {
                                    sources.forEach { facts.recordFieldParameterStore(owner, a.offset,
                                        selfAddress, sourceParams.getValue(it)) }
                                }
                                continue
                            }
                            for (vt in storedReferenceTypes(sourceReference)) {
                                if (guessedWidth) facts.recordGuessedFieldStore(owner, a.offset, st.width, vt)
                                else facts.recordFieldStore(owner, a.offset, st.width, vt)
                            }
                            continue
                        }
                        val k = (stripAll(st.value) as? Expr.Const)?.value
                        val vt = when {
                            // setcc produces exactly 0 or 1, and GraalVM boolean normalization `(boolParam & 1)`
                            // also preserves exact boolean storage into a one-byte field.
                            st.width == 1 && (core(st.value) is Expr.BoolToInt || run {
                                val bin = core(st.value) as? Expr.Binary
                                if (bin != null && bin.op == BinOp.AND) {
                                    fun isOne(e: Expr): Boolean {
                                        val s = stripAll(e)
                                        return (s as? Expr.Const)?.value == 1L || (s is Expr.Load && integerConstant(s, "int") == "1")
                                    }
                                    (isOne(bin.b) && type(peel(bin.a, 4)) == "boolean") || (isOne(bin.a) && type(peel(bin.b, 4)) == "boolean")
                                } else false
                            }) -> "boolean"
                            // 非零常量压缩引用：镜像堆里的对象，类型就是它的类
                            k != null -> if (st.width == 4 && k != 0L) refType(Expr.Binary(BinOp.ADD, Expr.Entry(abi.heapBaseLoc, 8), Expr.Const((k and 0xffffffffL) * 8, 8), 8)) ?: "const" else "const"
                            else -> if (structuralCopy) null else type(st.value)
                        }
                        if (System.getenv("NIA_FACTS_DEBUG") == "1") io.vlinx.logging.Logger.INFO("fact-src ${self.name} 0x${st.address.toString(16)} +${a.offset} $vt ${deep(st.value)}")
                        // 宽度是拆分时猜的：低一档登记，字段有真实记录时不用它
                        if (guessedWidth) facts.recordGuessedFieldStore(fieldOwner(base, a.offset) ?: continue, a.offset, st.width, vt ?: "?")
                        else facts.recordFieldStore(fieldOwner(base, a.offset) ?: continue, a.offset, st.width, vt ?: "?")
                    }
                }
            }
            recordLoads()
            // Record pure receiver-field-setter effects of AutowiredMethodArgumentsResolver lambdas
            // so inlined reflected @Autowired methods have a binary-proved body (never fabricated).
            if (self.name == "acceptWithException" && !self.isStatic && self.params.size == 1 &&
                Signatures.isUserClass(binary, self.owner) && !RuntimeDependencies.contains(binary, self.owner)
            ) {
                val getIndexBySite = HashMap<CallSite, Int>()
                var pure = true
                for (b in reachable) {
                    for (st in ssa.blocks.getValue(b).stmts) {
                        if (st !is Stmt.Call) continue
                        val r = calls[st.site]
                        if (r == null) { pure = false; break }
                        if (r.delegation == "dropped" || r.delegation in THROWING ||
                            r.delegation in setOf("implicit-npe", "implicit-oob", "implicit-div", "implicit-icce")
                        ) continue
                        if (r.sig.owner == "org.springframework.beans.factory.aot.AutowiredArguments" &&
                            r.sig.name == "get" && r.args.size == 2
                        ) {
                            val idx = (stripAll(r.args[1]) as? Expr.Const)?.value?.toInt()
                            if (idx != null && idx >= 0) { getIndexBySite[st.site] = idx; continue }
                        }
                        if (r.sig.owner in setOf(
                                "java.lang.Integer", "java.lang.Long", "java.lang.Boolean",
                                "java.lang.Double", "java.lang.Float", "java.lang.Short",
                                "java.lang.Byte", "java.lang.Character"
                            ) && r.sig.name in setOf("intValue", "longValue", "booleanValue", "doubleValue", "floatValue", "shortValue", "byteValue", "charValue")
                        ) continue
                        pure = false; break
                    }
                    if (!pure) break
                }
                fun argIndexFromValue(value: Expr, width: Int): Int? {
                    if (width == 4) {
                        decompressed(value)?.let { ref ->
                            val direct = (stripAll(ref) as? Expr.CallResult)?.call?.let { getIndexBySite[it] }
                            if (direct != null) return direct
                            val viaFlow = ResultUses.calls(listOf(ref to 8)).mapNotNull { getIndexBySite[it] }.distinct().singleOrNull()
                            if (viaFlow != null) return viaFlow
                        }
                    }
                    val p = peel(value, width)
                    if (p is Expr.CallResult) {
                        val r = calls[p.call]
                        if (r != null && r.args.size == 1) {
                            val viaFlow = ResultUses.calls(listOf(r.args[0] to 8)).mapNotNull { getIndexBySite[it] }.distinct().singleOrNull()
                            if (viaFlow != null) return viaFlow
                        }
                    }
                    if (p is Expr.Load) {
                        val la = try { address(p.address) } catch (_: Throwable) { null }
                        val viaFlow = la?.base?.let { b -> ResultUses.calls(listOf(b to 8)).mapNotNull { getIndexBySite[it] }.distinct().singleOrNull() }
                        if (viaFlow != null) return viaFlow
                    }
                    return null
                }
                val awDbg = System.getenv("NIA_AUTOWIRED_DEBUG") == "1"
                if (awDbg) {
                    io.vlinx.logging.Logger.INFO("aw-lambda ${self.owner}.${self.name}: pure=$pure gets=${getIndexBySite.values}")
                }
                if (pure && getIndexBySite.isNotEmpty()) {
                    var targetOwner: String? = null
                    var unresolved = false
                    var reason = ""
                    val writes = ArrayList<ProgramFacts.AutowiredFieldWrite>()
                    for (b in reachable) {
                        currentBlock = b
                        for (st in ssa.blocks.getValue(b).stmts) {
                            if (st !is Stmt.Store || threadMemory(st.target)) continue
                            val a = try { address(st.target) } catch (_: Throwable) { null }
                            if (a == null) { unresolved = true; reason = "addr=null"; break }
                            if (a.index != null || a.offset < 4) { pure = false; reason = "addr=$a"; break }
                            if (objectZeroInit(st, a)) continue
                            val static = a.reference?.second ?: refType(a.base)
                            val base = static?.let { guardedType(a.base, it) ?: it }
                            val cap = fieldSource(a.base)
                            if (base == null || base == "?") { unresolved = true; reason = "base=$base"; break }
                            if (cap == null || cap.first != self.owner ||
                                !Signatures.isUserClass(binary, base) || RuntimeDependencies.contains(binary, base)
                            ) { pure = false; reason = "cap=$cap base=$base"; break }
                            val owner = fieldOwner(base, a.offset)
                            if (owner == null) { unresolved = true; reason = "owner=null"; break }
                            if (targetOwner != null && targetOwner != owner) { pure = false; reason = "multiOwner=$targetOwner/$owner"; break }
                            targetOwner = owner
                            val argIdx = argIndexFromValue(st.value, st.width)
                            if (argIdx == null) { pure = false; reason = "argIdx=null val=${deep(st.value)}"; break }
                            val vt = (if (st.width == 4) decompressed(st.value)?.let { storedReferenceType(it) } else null)
                                ?: type(st.value)
                            if (vt == null || vt == "?" || vt == "const") { unresolved = true; reason = "vt=$vt"; break }
                            writes.add(ProgramFacts.AutowiredFieldWrite(argIdx, a.offset, st.width, vt))
                        }
                        if (!pure || unresolved) break
                    }
                    if (awDbg) {
                        io.vlinx.logging.Logger.INFO("aw-lambda-done ${self.owner}: pure=$pure unresolved=$unresolved reason=$reason target=$targetOwner writes=$writes")
                    }
                    if (!unresolved) {
                        if (pure && targetOwner != null && writes.isNotEmpty()) {
                            facts.recordAutowiredLambdaEffect(self.owner, ProgramFacts.AutowiredLambdaEffect(targetOwner, writes))
                        } else if (!pure) {
                            facts.recordAutowiredLambdaEffect(self.owner, null)
                        }
                    }
                } else if (!pure) {
                    facts.recordAutowiredLambdaEffect(self.owner, null)
                }
            }
            // Binary-proved inlined `@Bean` factory methods (0-arg or parameterized via AutowiredArguments.get)
            // inside Spring AOT `__BeanDefinitions$$Lambda$` generators
            // (e.g. `CacheConfiguration.petclinicCacheConfigurationCustomizer()`, `Application.priceService(int)`).
            if (LambdaNames.hasOwnerSuffixLambda(self.owner, "__BeanDefinitions")) {
                val targetOwner = LambdaNames.hostBeforeSuffixLambda(self.owner, "__BeanDefinitions")
                if (Signatures.isUserClass(binary, targetOwner) && !RuntimeDependencies.contains(binary, targetOwner)) {
                    val inlinedNames = LinkedHashSet<String>()
                    fun scanIp(ip: Long) {
                        val stk = mapping.getInlineStack(ip) ?: return
                        for (fr in stk) {
                            if (fr.className == targetOwner && fr.methodName != "<init>" && fr.methodName != "<clinit>" &&
                                !fr.methodName.startsWith("lambda$")
                            ) {
                                inlinedNames.add(fr.methodName)
                            }
                        }
                    }
                    for (blk in ssa.blocks.values) {
                        for (ip in blk.instructions) scanIp(ip)
                        for (st in blk.stmts) if (st is Stmt.Call) {
                            scanIp(st.address)
                            scanIp(st.address + callSize)
                            scanIp(st.site.address)
                            scanIp(st.site.address + callSize)
                        }
                    }
                    val soleMethod = inlinedNames.singleOrNull() ?: facts.beanFactoryGeneratorMethod(self.owner, targetOwner)
                    if (soleMethod != null) {
                        val bfGetIndexBySite = HashMap<CallSite, Int>()
                        for (b in reachable) {
                            for (st in ssa.blocks.getValue(b).stmts) {
                                if (st !is Stmt.Call) continue
                                val r = calls[st.site] ?: continue
                                if (r.sig.owner == "org.springframework.beans.factory.aot.AutowiredArguments" &&
                                    r.sig.name == "get" && r.args.size == 2
                                ) {
                                    val idx = (stripAll(r.args[1]) as? Expr.Const)?.value?.toInt()
                                    if (idx != null && idx >= 0) bfGetIndexBySite[st.site] = idx
                                }
                            }
                        }
                        fun bfArgIndex(value: Expr, width: Int): Int? {
                            if (bfGetIndexBySite.isEmpty()) return null
                            if (width == 4) {
                                decompressed(value)?.let { ref ->
                                    val direct = (stripAll(ref) as? Expr.CallResult)?.call?.let { bfGetIndexBySite[it] }
                                    if (direct != null) return direct
                                    val viaFlow = ResultUses.calls(listOf(ref to 8)).mapNotNull { bfGetIndexBySite[it] }.distinct().singleOrNull()
                                    if (viaFlow != null) return viaFlow
                                }
                            }
                            val p = peel(value, width)
                            if (p is Expr.CallResult) {
                                val r = calls[p.call]
                                if (r != null && r.args.size == 1) {
                                    val viaFlow = ResultUses.calls(listOf(r.args[0] to 8)).mapNotNull { bfGetIndexBySite[it] }.distinct().singleOrNull()
                                    if (viaFlow != null) return viaFlow
                                }
                            }
                            if (p is Expr.Load) {
                                val la = try { address(p.address) } catch (_: Throwable) { null }
                                val viaFlow = la?.base?.let { b -> ResultUses.calls(listOf(b to 8)).mapNotNull { bfGetIndexBySite[it] }.distinct().singleOrNull() }
                                if (viaFlow != null) return viaFlow
                            }
                            return null
                        }
                        val returns = reachable.flatMap { ssa.blocks.getValue(it).stmts.filterIsInstance<Stmt.Return>() }
                        val soleRet = returns.singleOrNull()?.env?.get(abi.intRetLoc)
                        val retAllocSite = soleRet?.let {
                            val rootCall = (stripAll(it) as? Expr.CallResult)?.call
                            val rc = rootCall?.let { calls[it] }
                            if (rc != null && (rc.delegation == "alloc" || rc.delegation == "alloc-merged" || (rc.sig.name == "<init>" && rc.sig.isStatic))) rootCall else null
                        }
                        val allocClass = retAllocSite?.let { calls[it]?.sig?.owner }
                        if (retAllocSite != null && allocClass != null && Signatures.isUserClass(binary, allocClass)) {
                            val thisStores = ArrayList<Pair<Long, String>>()
                            val argWrites = ArrayList<ProgramFacts.AutowiredFieldWrite>()
                            var cleanStores = true
                            for (b in reachable) {
                                currentBlock = b
                                for (st in ssa.blocks.getValue(b).stmts) {
                                    if (st !is Stmt.Store || threadMemory(st.target)) continue
                                    val a = try { address(st.target) } catch (_: Throwable) { null } ?: continue
                                    if (a.index != null || a.offset < 4 || objectZeroInit(st, a)) continue
                                    val isOnAlloc = (stripAll(a.base) as? Expr.CallResult)?.call === retAllocSite
                                    if (!isOnAlloc) continue
                                    val vt = (if (st.width == 4) decompressed(st.value)?.let { storedReferenceType(it) } else null)
                                        ?: type(st.value)
                                    val argIdx = bfArgIndex(st.value, st.width)
                                    if (argIdx != null && vt != null && vt != "?" && vt != "const") {
                                        argWrites.add(ProgramFacts.AutowiredFieldWrite(argIdx, a.offset, st.width, vt))
                                    } else if (vt != null && hubs.isSubtype(vt, targetOwner)) {
                                        thisStores.add(a.offset to vt)
                                    } else {
                                        cleanStores = false
                                    }
                                }
                            }
                            val argsMatch = bfGetIndexBySite.isEmpty() ||
                                argWrites.map { it.argIndex }.toSet() == bfGetIndexBySite.values.toSet()
                            if (cleanStores && thisStores.size <= 1 && argsMatch) {
                                val thisOff = thisStores.singleOrNull()?.first
                                facts.recordInlinedBeanFactory(targetOwner, soleMethod, allocClass, thisOff, argWrites)
                            }
                        }
                    }
                }
            }
        } finally { collectingFacts = false; typing = false; currentBlock = savedBlock }
    }

    // ---------------------------------------------------------------- 使用统计与物化

    private fun countUses() {
        fun visit(e: Expr?, block: Long) {
            if (e == null) return
            SsaBuilder.rewrite(e) { n ->
                if (n is Expr.Use) { useCount.merge(n.value, 1, Int::plus); useBlocks.getOrPut(n.value) { HashSet() }.add(block) }
                else if (n is Expr.CallResult && calls[n.call]?.sig?.returnType != "void") {
                    ssa.values.firstOrNull { v ->
                        (v.def as? Expr.CallResult)?.let { it.call === n.call && it.loc == n.loc } == true
                    }?.let { v ->
                        useCount.merge(v, 1, Int::plus)
                        useBlocks.getOrPut(v) { HashSet() }.add(block)
                    }
                }
                null
            }
        }
        for (v in live) {
            if (v.def !is Expr.CallResult) visit(v.def, v.block)
            v.phiInputs?.forEach { (pred, e) -> visit(e, pred) }
        }
        for (b in reachable) for (st in ssa.blocks.getValue(b).stmts) when (st) {
            is Stmt.Store -> {
                val box = calls.values.firstOrNull { it.delegation in CONSTRUCTED && it.boxAt === st }
                if (box != null) box.args.forEach { visit(it, b) }
                else { visit(st.target, b); visit(st.value, b) }
            }
            is Stmt.Branch -> if (b !in forced) visit(st.cond, b)
            is Stmt.Call -> calls[st.site]?.takeUnless { it.delegation in CONSTRUCTED && it.boxAt != null }?.args?.forEach { visit(it, b) }
            // 返回值：只取签名里的返回寄存器
            is Stmt.Return -> when (self.returnType) { "void" -> {}; "double", "float" -> visit(st.env[abi.fpRetLoc], b); else -> visit(st.env[abi.intRetLoc], b) }
            else -> {}
        }
    }

    private fun materialized(v: SsaValue): Boolean {
        val saved = currentBlock
        if (currentBlock == null) currentBlock = v.block
        try {
            if (v.loc == Loc.Flags) return false
            // Math 降级序列的中间值(掩码、blend 等)不落变量：整条表达式一起识别
            if (v.def?.let(::idiomPart) == true) return false
            val def = v.def
            if (v.isPhi) return true
            // 对象头里的类型字：只在类型判断里用，判断处就地展开
            if (def != null && (hubWord(def) != null || HubPointers.objectOf(def) != null || headerLoad(def) || typeSlotRead(def, v))) return false
            if (def is Expr.CallResult) return (useCount[v] ?: 0) > 0
            if ((useCount[v] ?: 0) == 0) return false
            // 引用压缩的中间一步(指针 - 堆基址)：只为随后右移 3 位，就地展开，由压缩处按引用输出
            if (def is Expr.Binary && def.op == BinOp.SUB && stripAll(def.b).let { it is Expr.Entry && it.loc == abi.heapBaseLoc } && refOf(def.a) != null) return false
            // String 的 value/coder 是 final 字段，value 数组的长度也不变：任何位置重读都一样，不物化
            if (def != null && stringInternal(def)) return false
            if (hasEffectfulRead(def)) return true
            if ((useCount[v] ?: 0) > 1) return !trivial(def)
            if (useBlocks[v].orEmpty().any { it != v.block }) return !trivial(def)
            return false
        } finally {
            currentBlock = saved
        }
    }

    /** 常量、入口值这类在任何位置读都一样的值，不需要落成变量 */
    private fun trivial(e: Expr?): Boolean = e is Expr.Const || e is Expr.Entry || constantPoolLoad(e) ||
        e is Expr.Ext && trivial(e.a) || e is Expr.Trunc && trivial(e.a) || heapConstant(e) != null

    private fun hasEffectfulRead(e: Expr?): Boolean {
        var found = false
        if (e != null) SsaBuilder.rewrite(e) { n ->
            // Encoded references can come from mutable fields/array elements too.
            // Keep the load before intervening stores and calls, just like a primitive load.
            if (n is Expr.Load && stripAll(n.address) !is Expr.Const && !isArrayLength(n) && stringValueLength(n) == null && stringCoder(n) == null) found = true
            if (n is Expr.Binary && n.op in setOf(BinOp.SDIV, BinOp.SREM, BinOp.UDIV, BinOp.UREM)) found = true
            null
        }
        return found
    }

    // ---------------------------------------------------------------- 类型

    /** 类型推断期间只要类型，不渲染文本(变量类型表还没建完) */
    private var typing = false
    private var collectingFacts = false

    /** 正在推断类型的值(跨越经 refOf 新开的 guard)：链表遍历这类 n = n.next 的环靠它截断 */
    private val typeQueries = AcyclicQueries<SsaValue, String>("?")

    /** 推断中途碰到正在推断的值(环)的次数 */
    private val cycleHits get() = typeQueries.cycleHits

    /**
     * phi 入边的类型。算的过程中碰到了环(比如 n = n.next 的 next 要靠 n 的类型才能认出是引用)，
     * 得出的基本类型不作数：那只是"没认出引用"的默认值。
     */
    private fun phiInputType(e: Expr, guard: MutableSet<SsaValue>, predecessor: Long, successor: Long): String {
        val saved = currentBlock
        currentBlock = predecessor
        try {
        // Copied constants obey the same machine-width rule as literal inputs.
        ConstantCopies.resolve(e) { it in types }?.let { return exprType(it, guard) }
        val before = cycleHits
        val t = try { exprType(e, guard) } catch (u: Unsupported) { if (cycleHits != before) return "?" else throw u }
        return if (cycleHits != before && !isRef(t) && t != "const" && !trustCycles) "?"
            else if (isRef(t)) {
                // A phi input can be the zero-extended compressed word loaded
                // from an Object[] element. Its guard tests the decoded object,
                // not the integer-shaped carrier. Keep the predecessor context.
                val reference = decompressed(e) ?: ReferenceGuards.decodedWord(e) ?: e
                if (!ReferenceGuards.uniqueLoads(reference, guardLoadCounts)) t else
                    ReferenceGuards.inputType(reference, predecessor, successor, typeGuardEdges, guardLoadCounts)
                        ?: guardedType(reference, t) ?: t
            } else t
        } finally { currentBlock = saved }
    }

    /** 第二遍：环里算出的基本类型也采信(第一遍环外什么都没认出时用) */
    private var trustCycles = false

    private fun typeOf(v: SsaValue, guard: MutableSet<SsaValue>): String {
        types[v]?.let { return it }
        return typeQueries.resolve(v, trustCycles) { typeOf0(v, guard) }
    }

    // ---------------------------------------------------------------- 压缩引用的汇合

    /** 值的拷贝来源：剥掉零扩展、截断后的那个值 */
    private fun copySource(e: Expr?): SsaValue? {
        var x = e ?: return null
        while (x is Expr.Ext && !x.signed || x is Expr.Trunc && x.width >= 4) x = if (x is Expr.Ext) x.a else (x as Expr.Trunc).a
        return (x as? Expr.Use)?.value
    }
    private fun peelCopy(e: Expr): Expr {
        var x = e
        while (x is Expr.Ext && !x.signed || x is Expr.Trunc && x.width >= 4) x = if (x is Expr.Ext) x.a else (x as Expr.Trunc).a
        return x
    }

    private val compressedGroups = HashMap<SsaValue, String?>()

    /**
     * 压缩引用按 32 位搬运、经 phi 汇合(逃逸分析推迟分配时常见，如几个字符串常量里选一个存进字段)：
     * 一组互为拷贝的值，来源只有镜像堆对象常量(或 0)与压缩引用的读取，且至少有一个对象常量；
     * 用到它们的地方只有压缩引用的用法——解码(r14 + x·8)、4 字节写入引用字段、判空。满足才当引用，返回类型。
     * 整数常量碰巧等于某个对象的压缩指针时，用法对不上，不会误认。
     */
    private fun compressedGroupType(v: SsaValue): String? {
        if (v in compressedGroups) return compressedGroups[v]
        // 组：沿拷贝与 phi 入边两个方向连通
        val users = HashMap<SsaValue, MutableList<SsaValue>>()
        for (x in live) {
            val srcs = if (x.isPhi) x.phiInputs!!.values.flatMap(ReferenceChoices::sources)
                else x.def?.let(ReferenceChoices::sources).orEmpty()
            for (s in srcs) users.getOrPut(s) { ArrayList() }.add(x)
        }
        val group = LinkedHashSet<SsaValue>(); val todo = ArrayDeque(listOf(v))
        while (todo.isNotEmpty() && group.size <= 64) {
            val x = todo.removeFirst()
            if (!group.add(x)) continue
            if (x.isPhi) x.phiInputs!!.values.flatMap(ReferenceChoices::sources).forEach(todo::add)
            else x.def?.let(ReferenceChoices::sources)?.forEach(todo::add)
            users[x]?.forEach(todo::add)
        }
        val dbg = System.getenv("NIA_CGROUP_DEBUG") == "1"
        fun done(t: String?, why: String = ""): String? {
            if (dbg) io.vlinx.logging.Logger.INFO("cgroup ${v.name} ${group.map { it.name }} -> $t $why")
            for (g in group) compressedGroups[g] = t; return t
        }
        if (group.size > 64) return done(null)
        // 来源
        val types = LinkedHashSet<String>(); var constants = 0; var loads = 0
        fun leaf(e: Expr): Boolean {
            val x = peelCopy(e)
            if (x is Expr.Use && x.value in group) return true
            if (x is Expr.Select) return leaf(x.yes) && leaf(x.no)
            if (x is Expr.Const) {
                val k = x.value and 0xffffffffL
                if (k == 0L) return true
                val classLiteral = binary.getInstanceFromHeap(k * 8)?.value is io.vlinx.image.analyzer.ir0.analysis.data.instance.ClassInstanceInfo
                val cls = if (classLiteral) "java.lang.Class" else
                    try { binary.heapObjectClassName(k * 8) } catch (t: Throwable) { null } ?: return false
                if (!classLiteral && cls != "java.lang.String" && !Signatures.isUserClass(binary, cls)) return false
                types.add(cls); constants++; return true
            }
            compressedLoad(x)?.let { types.add(it); loads++; return true }
            // 解码后的引用重新压缩((p - r14) >>> 3)：就是那个引用
            decompressed(x)?.let { r -> refOf(r)?.second?.takeIf(::isRef)?.let {
                types.add(guardedType(r, it) ?: it); constants++; return true
            } }
            return false
        }
        for (g in group) {
            val saved = currentBlock
            val ok = try {
                if (g.isPhi) g.phiInputs!!.all { (pred, input) -> currentBlock = pred; leaf(input) }
                else { currentBlock = g.block; g.def?.let(::leaf) ?: false }
            } finally { currentBlock = saved }
            if (!ok) return done(null, "leaf ${g.name}=${g.def ?: g}")
        }
        // 来源只有引用字段(或数组元素)的压缩读取也行：类型就是字段的类型，下面的用法检查保证它只被判空、解码或原样存回引用字段
        if (constants == 0 && loads == 0 || types.isEmpty()) return done(null, "no constants, loads or re-compressed references")
        val type = types.singleOrNull() ?: hubs.commonSupertype(types.toList()) ?: return done(null)
        // 用法
        fun scan(e: Expr, decoded: Boolean): Boolean = when {
            e is Expr.Use -> e.value !in group || decoded
            e is Expr.Ext && !e.signed || e is Expr.Trunc && e.width >= 4 -> scan(if (e is Expr.Ext) e.a else (e as Expr.Trunc).a, decoded)
            e is Expr.Binary && e.op == BinOp.ADD -> {
                val terms = ArrayList<Expr>()
                fun flat(t: Expr) { if (t is Expr.Binary && t.op == BinOp.ADD) { flat(t.a); flat(t.b) } else terms.add(t) }
                flat(e)
                val heap = terms.any { it is Expr.Entry && it.loc == abi.heapBaseLoc }
                terms.all { t -> if (heap && t is Expr.Binary && t.op == BinOp.MUL && t.b == Expr.Const(8, 8)) scan(t.a, true) else scan(t, false) }
            }
            e is Expr.Flags -> {
                val a = peelCopy(e.a); val b = peelCopy(e.b)
                val nullTest = (a is Expr.Use && a.value in group) && (e.kind == FlagKind.TEST && peelCopy(e.b) == a || e.kind == FlagKind.CMP && b is Expr.Const && b.value == 0L)
                nullTest || scan(e.a, false) && scan(e.b, false)
            }
            else -> {
                var ok = true
                SsaBuilder.rewrite(e) { n -> if (n !== e && ok && n is Expr.Use && n.value in group) ok = false; if (n !== e && (n is Expr.Binary || n is Expr.Flags || n is Expr.Ext || n is Expr.Trunc)) { if (!scan(n, false)) ok = false; n } else null }
                ok
            }
        }
        fun refSlot(target: Expr): Boolean {
            // Static reference storage has its own binary-proven Object[]
            // layout. It is not an instance field on a Java receiver. Without
            // this case a phi of encoded references becomes a numeric phi.
            if (staticOf(target, 4)?.kind == StaticFields.Kind.OBJECT) return true
            // Sources have already proved this group's class. Asking refOf to
            // type the same phi while validating a store through it is circular.
            // Decode its address directly and use independent layout/access facts.
            CompressedAddresses.offset(target) { copySource(it) in group }?.let { offset ->
                return if (type.endsWith("[]")) isRef(type.removeSuffix("[]")) && offset >= 8 && (offset - 8) % 4 == 0L
                else Signatures.isUserClass(binary, type) && facts.fieldHasReferenceAccess(type, offset)
            }
            val a = try { address(target) } catch (t: Throwable) { null } ?: return false
            val base = refOf(a)?.second ?: return false
            // 数组元素：变址写入，或常量下标(偏移 = 8 + 下标 * 4)
            if (base.endsWith("[]")) return isRef(base.removeSuffix("[]")) && (a.index != null || a.offset >= 8 && (a.offset - 8) % 4 == 0L)
            return a.index == null && Signatures.isUserClass(binary, base) && facts.fieldHasReferenceAccess(base, a.offset)
        }
        for (b in reachable) for (st in ssa.blocks.getValue(b).stmts) {
            val ok = when (st) {
                is Stmt.Assign -> if (st.value in group)
                    st.value.def?.let { ReferenceChoices.conditions(it).all { c -> scan(c, false) } } ?: true
                    else st.value.def?.let { scan(it, false) } ?: true
                is Stmt.Store -> scan(st.target, false) && (copySource(st.value)?.let { it !in group || st.width == 4 && refSlot(st.target) } ?: scan(st.value, false))
                is Stmt.Branch -> scan(st.cond, false)
                is Stmt.Call -> (calls[st.site]?.args ?: emptyList()).all { scan(it, false) }
                is Stmt.Return -> st.env.values.all { scan(it, false) }
                else -> true
            }
            if (!ok) return done(null, "use $st")
        }
        for (b in reachable) for (p in ssa.blocks.getValue(b).phis) {
            val ok = p.phiInputs!!.values.all { input ->
                if (p in group) ReferenceChoices.conditions(input).all { scan(it, false) } else scan(input, false)
            }
            if (!ok) return done(null, "phi use $p")
        }
        return done(type)
    }

    private fun typeOf0(v: SsaValue, guard: MutableSet<SsaValue>): String {
        val saved = currentBlock
        currentBlock = v.block
        try { return typeOf1(v, guard) } finally { currentBlock = saved }
    }

    private fun typeOf1(v: SsaValue, guard: MutableSet<SsaValue>): String {
        compressedGroupType(v)?.let { representationBound ->
            if (!v.isPhi) return representationBound
            // The copy group includes values before their type checks. Its
            // common bound must not erase a proof on this phi's incoming edge.
            // Keep unproved non-null inputs at the group's independent bound.
            val bounds = GuardJoins.referenceInputBounds(v.phiInputs!!, representationBound,
                { ConstantCopies.resolve(it)?.value == 0L }) { predecessor, input ->
                val reference = decompressed(input) ?: ReferenceGuards.decodedWord(input) ?: input
                if (!ReferenceGuards.uniqueLoads(reference, guardLoadCounts)) null else
                    ReferenceGuards.inputType(reference, predecessor, v.block, typeGuardEdges, guardLoadCounts)
                        ?: ReferenceGuards.positiveType(reference, predecessor, typeGuards,
                            { ssa.blocks[it]?.idom }, { hubs.commonSupertype(it.toList()) })
            }
            return bounds.singleOrNull() ?: hubs.commonSupertype(bounds.toList()) ?: representationBound
        }
        if (!guard.add(v)) return typeQueries.cycle()
        // 低 32 位使用约束只决定机器表示宽度；已证明的压缩引用仍保留 Java 引用类型。
        if (!v.isPhi) {
            compressedLoad(v.def!!)?.let { return it }
            decompressed(v.def!!)?.let { r -> refOf(r)?.second?.let { return it } }
        }
        if (narrowInt(v)) {
            // 只按低 32 位使用的值才窄化成 int；引用(例如只做过 32 位判空的字符串)保持引用类型
            val t = if (v.isPhi) v.phiInputs!!.map { (pred, input) -> phiInputType(input, guard, pred, v.block) }.filter { it != "?" && it != "const" && it != "null" }.distinct()
                .let { ts -> ts.singleOrNull()?.takeIf(::isRef) ?: "int" } else exprType(v.def!!, guard)
            return if (isRef(t)) t else "int"
        }
        if (v.isPhi) {
            val raw = v.phiInputs!!.map { (pred, input) -> phiInputType(input, guard, pred, v.block) }
            val ts = raw.filter { it != "?" && it != "const" && it != "null" }.distinct()
            return when {
                // 只因相互依赖的 phi 成环而暂不知道：嵌套时返回未知，由外层按其余入边决定
                ts.isEmpty() && "?" in raw && typeQueries.depth > 1 -> { guard.remove(v); "?" }
                // 入边全在环里(比如累加器 s = s + a[i])：环里的运算宽度是事实，再算一遍采信它
                ts.isEmpty() && "?" in raw && !trustCycles -> {
                    trustCycles = true
                    val again = try { v.phiInputs!!.map { (pred, input) -> phiInputType(input, hashSetOf(v), pred, v.block) } } finally { trustCycles = false }
                    val ts2 = again.filter { it != "?" && it != "const" && it != "null" }.distinct()
                    when {
                        ts2.size == 1 && !isRef(ts2.single()) -> ts2.single()
                        ts2.toSet() == setOf("int", "long") -> "long"
                        // 第二遍也没认出来：与原来一样，未知的留作未知(比如签名未定的形参在循环里携带)
                        guard.size > 1 -> { guard.remove(v); "?" }
                        else -> if (v.width == 8) "int" else intType(v.width)
                    }
                }
                ts.isEmpty() -> if (v.width == 8) "int" else intType(v.width)
                ts.size == 1 -> ts.single()
                // 64 位位置上的 phi：有 long 输入就是 long，int 输入按各自的扩展方式转换
                ts.toSet() == setOf("int", "long") -> "long"
                ts.all(::isRef) && !ts.any { it.endsWith("[]") } -> hubs.commonSupertype(ts) ?: throw Unsupported("phi reference types $ts")
                else -> throw Unsupported("phi types $ts: ${v.name} = ${v.phiInputs!!.entries.joinToString { "0x" + it.key.toString(16) + ":" + exprType(it.value, HashSet()) + ":" + chainTypes(it.value) + ":" + deep(it.value) }}")
            }
        }
        // xmm 寄存器里的值：浮点
        if ((v.loc as? Loc.Reg)?.name?.startsWith("xmm") == true) exprType(v.def!!, guard).let { t ->
            return if (t in FLOATS) t else if (t == "const" || t == "int" || t == "long") "double" else t }
        return exprType(v.def!!, guard).let { if (it == "const") if (v.width == 8 && (v.def as? Expr.Const)?.value?.let { c -> c !in Int.MIN_VALUE..Int.MAX_VALUE } == true) "long" else "int" else it }
    }

    /** A proven compressed reference keeps its identity through a dword spill. */
    private fun compressedRef(t: Expr.Trunc): String? {
        if (t.width != 4) return null
        compressedLoad(t.a)?.let { return it }
        // A phi can join distinct zero-extended reference loads. It has no
        // single load definition, but every input can still prove the spill
        // lossless. A Java reference type alone does not prove that truncating
        // an arbitrary full-width pointer is safe.
        if (!DwordValues.lossless(t.a)) return null
        return exprType(t.a, HashSet()).takeIf(::isRef)
    }

    private fun compressedLoad(e: Expr): String? {
        val l = peel(e, 4) as? Expr.Load ?: return null
        if (l.width != 4) return null
        return elementOrField(l, false)?.second?.takeIf { isRef(it) }
    }

    /** 调试：沿复制链列出每个值的类型 */
    private fun chainTypes(e: Expr): String {
        val out = ArrayList<String>(); var x = e; var n = 0
        while (x is Expr.Use && n++ < 12) { val v = x.value; out.add("${v.name}(${v.loc},narrow=${narrowInt(v)})=${try { typeOf(v, HashSet()) } catch (t: Throwable) { "!" }}[def=${v.def}]"); x = v.def ?: break }
        if (x is Expr.Entry) out.add("entry(${x.loc})=${entryType(x) ?: "?"}")
        return out.joinToString(" <- ")
    }

    private fun intType(width: Int) = when (width) { 8 -> "long"; else -> "int" }

    /** 表达式的 Java 类型；"const" 表示可按使用方解释的整数常量 */
    private fun exprType(e: Expr, guard: MutableSet<SsaValue>): String = when (e) {
        is Expr.Use -> if (e.value in types) types.getValue(e.value) else typeOf(e.value, guard)
        // An int variable represents a zero-extended dword when read as a
        // machine qword. A qword constant with nonzero high bits cannot be
        // treated as a neutral phi/select input, even when it fits signed int.
        is Expr.Const -> if (e.width == 8 && e.value !in 0L..0xffffffffL) "long" else "const"
        // 堆基址本身当值用：解码后的 null，类型由别的入边决定
        is Expr.Entry -> entryType(e) ?: if (e.loc == abi.heapBaseLoc) "null" else throw Unsupported("entry value ${e.loc}")
        is Expr.Ext -> when {
            e.width == 16 && !e.signed && e.a.width in setOf(4, 8) ->
                exprType(e.a, guard).let { if (stripAll(e.a) is Expr.Const || it == "const" || scalarZeroBits(e.a)) floatType(e.a.width) else it }
            !e.signed && e.a.width == 4 -> exprType(e.a, guard).let { if (it == "const") "int" else it }
            e.width == 8 -> "long"
            else -> "int"
        }
        is Expr.Trunc -> if (compressedRef(e) != null) compressedRef(e)!!
            else if (e.width == 4 && copySource(e)?.let(::compressedGroupType) != null) compressedGroupType(copySource(e)!!)!!
            // Reference types describe Java values, including their encoded 32-bit copies.
            // A longer copy chain must retain the same evidence as compressedRef above.
            else exprType(e.a, guard).let { t -> if (t == "?") "?" else if (e.width == 4 && isRef(t)) t else if (t in FLOATS && floatWidth(t) == e.width) t else if (e.width == 8) "long" else "int" }
        is Expr.Float -> if (e.kind == "f2i") intType(e.width) else floatType(e.width)
        is Expr.Binary -> refOf(e)?.second ?: if (e.width == 8) "long" else "int"
        is Expr.Unary -> if (e.width == 8) "long" else "int"
        is Expr.Select -> exprType(e.yes, guard).let { y ->
            val n = exprType(e.no, guard)
            if (e.width == 8 && y in setOf("int", "long", "const") && n in setOf("int", "long", "const") && (y == "long" || n == "long")) "long"
            else if (y == "null" && isRef(n)) n
            else if (y == "const") n else if (!isRef(y) || y == "?") y else if (isRef(n) && n != "?" && n != "null") joinRefs(y, n) ?: y else y
        }.let { if (it == "const") "int" else it }
        is Expr.BoolToInt -> "int"
        is Expr.CallResult -> calls.entries.firstOrNull { it.key === e.call }?.value?.sig?.returnType
            ?: throw Unsupported("result of unresolved call @0x${e.call.address.toString(16)} target=${e.call.target?.let { binary.svmMapping().getMethodName(it) }}")
        // loadType's "compressed" marker is a storage representation, not a Java type.
        is Expr.Load -> elementOrField(e, false)?.second ?: if (stringValueLength(e) != null || stringCoder(e) != null) "int"
            else if (stripAll(e.address) is Expr.Const && (e.width == 8 || e.width == 4)) floatType(e.width)   // 常量池里的浮点常量
            else if (integerCacheIndex(e) != null) "java.lang.Integer" else throw Unsupported("load ${e.address}" +
                (address(e.address)?.let { a -> " base=${chainTypes(a.base)} layout=$stringLayoutVerified" } ?: " (no address: ${deep(e.address)} ${chainTypes(e.address)})"))
        // xmm 寄存器低位写入：类型取写入的值
        is Expr.Insert -> if (e.width == 16) exprType(e.b, guard).let { if (it == "const" || scalarZeroBits(e.b)) floatType(e.b.width) else it } else "int"
        is Expr.Apply -> when (e.name) {
            "<literal>", "literal" -> "java.lang.String"
            "<noop-consumer>" -> e.owner
            else -> "boolean"
        }
        is Expr.Caught -> { val saved = typing; typing = true; try { caught(e, null).second } finally { typing = saved } }
        else -> throw Unsupported("type of $e")
    }

    private fun entryType(e: Expr.Entry): String? = params[e.loc]?.second

    private fun defaultValue(t: String) = when (t) {
        "int", "short", "byte", "char" -> "0"; "long" -> "0L"; "boolean" -> "false"; "double" -> "0.0"; "float" -> "0.0f"; else -> "null"
    }

    // ---------------------------------------------------------------- 引用与内存

    private fun stripUse(e: Expr): Expr {
        var x = e
        while (x is Expr.Use && x.value !in names && x.value.def != null) x = x.value.def!!
        return x
    }

    /** r14 + C：镜像堆里的常量对象 */
    private fun heapConstant(e0: Expr?): Any? {
        val e = e0?.let(::stripUse) ?: return null
        if (e !is Expr.Binary || e.op != BinOp.ADD) return null
        val a = stripUse(e.a); val b = stripUse(e.b)
        if (a !is Expr.Entry || a.loc != abi.heapBaseLoc || b !is Expr.Const) return null
        return binary.getInstanceFromHeap(b.value)?.value
    }

    /** 引用值：返回 (Java 文本, 类型)。main 形参、堆常量、压缩引用解码。 */
    private fun refOf(e0: Expr): Pair<String, String>? {
        val e = if (e0 is Expr.Use && e0.value in names) e0 else stripUse(e0)
        if (e is Expr.Use && e.value in names) {
            val t = types[e.value] ?: typeOf(e.value, HashSet())
            return if (isRef(t)) names.getValue(e.value) to t else null
        }
        if (e is Expr.Entry) params[e.loc]?.let { (n, t) -> if (isRef(t)) return parameterName(n) to t }
        // An exactly decoded object-header hub is a Class identity. Preserve
        // that value through copies and phis, including a heap-base/null input;
        // do not turn the whole phi into an unconditional type comparison.
        HubPointers.objectOf(e)?.takeIf { ExpressionRoots().resolve(e) in materializedHubValues }?.let { objectValue ->
            val objectRef = refOf(objectValue) ?: return@let
            return (if (typing) "?" else "${paren(objectRef.first)}.getClass()") to "java.lang.Class"
        }
        if (e is Expr.Apply && e.owner == "java.lang.String" && (e.name == "<literal>" || e.name == "literal")) return quote(e.descriptor) to "java.lang.String"
        if (e is Expr.Apply && e.name == "<noop-consumer>") return "(__b -> {})" to e.owner
        // 两个引用间的条件选择(cmov)：c ? a : b
        if (e is Expr.Select) {
            val a = refOf(e.yes); val b = refOf(e.no)
            // The decoded null is the heap-base register itself. It supplies
            // no object type; the other, proven reference supplies that type.
            fun decodedNull(x: Expr) = stripUse(x).let { it is Expr.Entry && it.loc == abi.heapBaseLoc }
            if (a == null && b != null && decodedNull(e.yes))
                return (if (typing) "?" else "(${cond(e.cond)} ? null : ${b.first})") to b.second
            if (a != null && b == null && decodedNull(e.no))
                return (if (typing) "?" else "(${cond(e.cond)} ? ${a.first} : null)") to a.second
            if (a != null && b != null) {
                val t = if (a.second == b.second) a.second else hubs.commonSupertype(listOf(a.second, b.second)) ?: return null
                return (if (typing) "?" else "(${cond(e.cond)} ? ${a.first} : ${b.first})") to t
            }
        }
        // 只要类型(变量还没命名时)：调用结果、phi 按类型推断
        if ((typing || names.isEmpty()) && (e is Expr.CallResult || e is Expr.Use && e.value.isPhi)) {
            val t = try { exprType(e, HashSet()) } catch (u: Unsupported) { null }
            if (t != null && isRef(t)) return "?" to t
        }
        heapConstant(e)?.let { obj ->
            if (obj is StringInstanceInfo) return quote(obj.value) to "java.lang.String"
            if (obj is io.vlinx.image.analyzer.ir0.analysis.data.instance.ClassInstanceInfo) {
                return classExpr(obj.name) to "java.lang.Class"
            }
            (obj as? io.vlinx.image.analyzer.ir0.analysis.data.instance.InstanceInfo)?.let { inst ->
                Enums.of(binary).constantAt(inst.offset)?.let { (type, c) -> return "${sourceType(type)}.${c.name}" to type }
            }
            // External runtime-dependency heap objects (singletons, anonymous Clock$1, or static final constant instances like Status.UP)
            (obj as? io.vlinx.image.analyzer.ir0.analysis.data.instance.InstanceInfo)?.let { inst ->
                val cls = binary.heapObjectClassName(inst.offset)
                if (cls != null && RuntimeDependencies.contains(binary, cls) && Enums.of(binary).info(cls) == null) {
                    return externalSingleton(cls, inst.offset) to cls
                }
                if (cls != null && Signatures.isUserClass(binary, cls) && hubs.instanceSize(cls) == hubs.instanceSize("java.lang.Object")) {
                    if (LambdaNames.isLambda(cls)) {
                        val outer = LambdaNames.hostOf(cls)
                        if (RuntimeDependencies.contains(binary, outer)) {
                            val soleSam = hubs.interfacesOf(cls).singleOrNull()
                            if (soleSam != null) {
                                val caller = ctorOwner ?: self.owner
                                val staticFactory = RuntimeDependencies.methods(binary, outer).orEmpty().singleOrNull { m ->
                                    (m.access and 0x0008) != 0 &&
                                        RuntimeDependencies.isMethodAccessible(binary, caller, outer, m.name, m.descriptor) &&
                                        !m.hasExceptionHandlers &&
                                        m.instructions.size == 2 &&
                                        m.instructions[0].opcode == 186 &&
                                        m.instructions[1].opcode == 176 &&
                                        RuntimeDependencyFields.parseMethodDescriptor(m.descriptor)?.let { (p, r) -> p.isEmpty() && r == soleSam } == true
                                }
                                if (staticFactory != null) {
                                    return "${sourceType(outer)}.${staticFactory.name}()" to soleSam
                                }
                                val instanceFactory = if (RuntimeDependencies.isNewAccessible(binary, caller, outer, "()V")) {
                                    RuntimeDependencies.methods(binary, outer).orEmpty().singleOrNull { m ->
                                        (m.access and 0x0008) == 0 &&
                                            RuntimeDependencies.isMethodAccessible(binary, caller, outer, m.name, m.descriptor) &&
                                            !m.hasExceptionHandlers &&
                                            m.instructions.size == 2 &&
                                            m.instructions[0].opcode == 186 &&
                                            m.instructions[1].opcode == 176 &&
                                            RuntimeDependencyFields.parseMethodDescriptor(m.descriptor)?.let { (p, r) -> p.isEmpty() && r == soleSam } == true
                                    }
                                } else null
                                if (instanceFactory != null) {
                                    return "new ${sourceType(outer)}().${instanceFactory.name}()" to soleSam
                                }
                                // Binary-proved stateless `BiFunction<String, Throwable, RuntimeException>` method-ref
                                // on a `--runtime-classpath` type (e.g. `ThrowingConsumer.accept`'s `RuntimeException::new`).
                                if (soleSam == "java.util.function.BiFunction") {
                                    val applyMi = mapping.methodsByQualifiedName("$cls.apply").singleOrNull()
                                    if (applyMi != null) {
                                        val nextAddr = mapping.getNextMethodAddr(applyMi.address).let { if (it > applyMi.address) it else applyMi.address + 2048L }
                                        val isRtExCtor = mapping.getInlineStacksForRange(applyMi.address, nextAddr).values.any { stk ->
                                            stk.any { f -> f.className == "java.lang.RuntimeException" && f.methodName == "<init>" }
                                        }
                                        if (isRtExCtor) {
                                            return "((java.util.function.BiFunction) (a, b) -> new java.lang.RuntimeException(((java.lang.String) a), ((java.lang.Throwable) b)))" to soleSam
                                        }
                                    }
                                }
                            }
                        }
                    }
                    facts.recordSingleton(cls, inst.offset, self.owner)
                    facts.recordNoArgNew(cls, self.owner)
                    return "${LambdaNames.toJavaIdentifier(cls)}.INSTANCE_${inst.offset.toString(16)}" to cls
                }
                // 有字段的用户对象：持有它的静态字段
                if (cls != null && Signatures.isUserClass(binary, cls) && Enums.of(binary).info(cls) == null && hubs.instanceSize(cls) != null) {
                    StaticFields.of(binary).fieldHolding(inst.offset)?.let { f -> return staticRef(f.name) to staticType(f, 4) }
                    // 持有它的静态字段被常量折叠掉了：对象本身仍是同一个，声明一个静态字段持有它
                    registerHeapObject(inst.offset, cls)
                    val name = "so_" + inst.offset.toString(16)
                    staticDecls[name] = "static final ${sourceType(cls)} $name = nia\$obj_${inst.offset.toString(16)}();"
                    return staticRef(name) to cls
                }
            }
            // Image arrays, including empty and multidimensional reference arrays.
            val start = ((stripUse(e) as Expr.Binary).b.let(::stripUse) as Expr.Const).value
            StaticFields.of(binary).arrayInfo(start)?.let { arr ->
                StaticFields.of(binary).fieldHolding(start)?.let { f -> return staticRef(f.name) to staticType(f, 4) }
                // 基本类型的静态字段区本身也是一个 byte[]：不把它当数组常量
                if (arr.element == "byte") throw Unsupported("image heap byte[] at 0x${start.toString(16)}")
                // 持有它的静态字段在编译时被常量折叠掉了：数组本身仍是同一个对象，声明一个静态字段持有它
                val name = "sa_" + start.toString(16)
                val lit = StaticFields.of(binary).arrayLiteral(start) ?: throw Unsupported("image heap array at 0x${start.toString(16)}")
                staticDecls[name] = "public static final ${sourceType(arr.element)}[] $name = $lit;"
                return staticRef(name) to "${arr.element}[]"
            }
            val info = obj as? io.vlinx.image.analyzer.ir0.analysis.data.instance.InstanceInfo
            if (info != null && info.className == "java.io.PrintStream") {
                val fd = binary.findReachableHeapObject(info.offset, "java.io.FileDescriptor")?.let(binary::readStandardStreamFd)
                return when (fd) { 1 -> "System.out" to "java.io.PrintStream"; 2 -> "System.err" to "java.io.PrintStream"; else -> null }
            }
            // 标准输入：包着 fd 0 的输入流(System.in 在镜像里是 BufferedInputStream ← FileInputStream)
            if (info != null && info.className == "java.io.BufferedInputStream") {
                val fd = binary.findReachableHeapObject(info.offset, "java.io.FileDescriptor")?.let(binary::readStandardStreamFd)
                if (fd == 0) return "System.in" to "java.io.InputStream"
            }
            if (info != null && info.className in setOf(
                    "java.util.Collections\$EmptyList",
                    "java.util.Collections\$EmptySet",
                    "java.util.Collections\$EmptyMap"
                )
            ) {
                val home = PlatformJdk.homeFor(binary)
                val emptyInfo = home?.let { h ->
                    val clsBytes = io.vlinx.image.analyzer.codegen.PlatformMethodLines.classBytesFromJdk(info.className, h)
                    val ownFields = clsBytes?.let { io.vlinx.image.analyzer.codegen.PlatformBytecode.readClass(it).fields }
                        ?.filter { (it.access and 8) == 0 }
                    if (ownFields != null && ownFields.isEmpty()) {
                        when (info.className) {
                            "java.util.Collections\$EmptyList" -> "java.util.Collections.emptyList()" to "java.util.List"
                            "java.util.Collections\$EmptySet" -> "java.util.Collections.emptySet()" to "java.util.Set"
                            "java.util.Collections\$EmptyMap" -> "java.util.Collections.emptyMap()" to "java.util.Map"
                            else -> null
                        }
                    } else null
                }
                if (emptyInfo != null) return emptyInfo
            }
            if (info != null && info.className == "java.util.ImmutableCollections\$ListN") {
                val home = PlatformJdk.homeFor(binary)
                val listFields = home?.let { io.vlinx.image.analyzer.codegen.PlatformMethodLines.classBytesFromJdk(info.className, it) }
                    ?.let { io.vlinx.image.analyzer.codegen.PlatformBytecode.readClass(it).fields }
                    ?.filter { (it.access and 8) == 0 }
                val hasElementsArray = listFields?.any { it.name == "elements" && it.descriptor == "[Ljava/lang/Object;" } == true
                val lnSize = hubs.fixedFieldsSize(info.className)
                if (hasElementsArray && lnSize != null && lnSize in 8..24) {
                    val arrRefs = (4L until lnSize.toLong() step 4L).mapNotNull { off ->
                        binary.readHeapReference(info.offset, off)?.takeIf { r ->
                            try { binary.heapObjectClassName(r) == "[Ljava.lang.Object;" } catch (_: Throwable) { false }
                        }
                    }
                    val arrOff = arrRefs.singleOrNull()
                    if (arrOff != null) {
                        val len = binary.readHeapWord(arrOff, 4L)
                        if (len != null && len == 0) {
                            return "java.util.List.of()" to "java.util.List"
                        } else if (len != null && len in 1..16) {
                            val elemTexts = ArrayList<String>(len)
                            var allConst = true
                            for (i in 0 until len) {
                                val eRef = binary.readHeapReference(arrOff, 8L + i * 4L)
                                if (eRef == null) { allConst = false; break }
                                val eCls = try { binary.heapObjectClassName(eRef) } catch (_: Throwable) { null }
                                if (eCls == "java.lang.String") {
                                    val sv = (binary.getInstanceFromHeap(eRef)?.value as? StringInstanceInfo)?.value
                                    if (sv != null) elemTexts.add(quote(sv)) else { allConst = false; break }
                                } else {
                                    allConst = false; break
                                }
                            }
                            if (allConst) {
                                return "java.util.List.of(${elemTexts.joinToString(", ")})" to "java.util.List"
                            }
                        }
                    }
                }
            }
            if (info != null) {
                statelessSingletonFactory(info.className)?.let { return it }
            }
            if (info != null && info.className == "java.util.Optional" && hubs.instanceSize("java.util.Optional") == 8) {
                val home = PlatformJdk.homeFor(binary)
                val fields = home?.let { io.vlinx.image.analyzer.codegen.PlatformMethodLines.classBytesFromJdk("java.util.Optional", it) }
                    ?.let { io.vlinx.image.analyzer.codegen.PlatformBytecode.readClass(it).fields }
                    ?.filter { (it.access and 8) == 0 }
                if (fields?.singleOrNull()?.descriptor == "Ljava/lang/Object;" && binary.readHeapWord(info.offset, 4L) == 0) {
                    return "java.util.Optional.empty()" to "java.util.Optional"
                }
            }
            if (info != null && info.className == "java.util.Locale") {
                val locSize = hubs.fixedFieldsSize("java.util.Locale")
                if (locSize != null && locSize in 12..32) {
                    var baseLocOff: Long? = null
                    var hasExtensions = false
                    for (off in 4L until locSize.toLong() step 4L) {
                        val ref = binary.readHeapReference(info.offset, off) ?: continue
                        val rc = binary.heapObjectClassName(ref)
                        if (rc == "sun.util.locale.BaseLocale") baseLocOff = ref
                        else if (rc == "sun.util.locale.LocaleExtensions") hasExtensions = true
                    }
                    val bl = baseLocOff
                    val blSize = hubs.fixedFieldsSize("sun.util.locale.BaseLocale")
                    if (bl != null && !hasExtensions && blSize != null && blSize in 16..40) {
                        val strs = ArrayList<String>()
                        for (off in 4L until blSize.toLong() step 4L) {
                            val ref = binary.readHeapReference(bl, off) ?: continue
                            if (binary.heapObjectClassName(ref) == "java.lang.String") {
                                val sv = (binary.getInstanceFromHeap(ref)?.value as? StringInstanceInfo)?.value
                                if (sv != null) strs.add(sv)
                            }
                        }
                        if (strs.size == 4 && strs.all { it.isEmpty() }) {
                            return "java.util.Locale.ROOT" to "java.util.Locale"
                        }
                        if (strs.size == 4 && strs.count { it.isNotEmpty() } == 1) {
                            val lang = strs.single { it.isNotEmpty() }
                            if (lang.length in 2..3 && lang.all { it in 'a'..'z' }) {
                                return "java.util.Locale.of(${quote(lang)})" to "java.util.Locale"
                            }
                        }
                    }
                }
            }
            if (info != null && info.className == "java.lang.Boolean" && hubs.instanceSize("java.lang.Boolean") == 8) {
                val home = PlatformJdk.homeFor(binary)
                val fields = home?.let { io.vlinx.image.analyzer.codegen.PlatformMethodLines.classBytesFromJdk("java.lang.Boolean", it) }
                    ?.let { io.vlinx.image.analyzer.codegen.PlatformBytecode.readClass(it).fields }
                    ?.filter { (it.access and 8) == 0 }
                if (fields?.singleOrNull()?.descriptor == "Z") {
                    return when (binary.readHeapByte(info.offset, 4L)) {
                        0 -> "java.lang.Boolean.FALSE" to "java.lang.Boolean"
                        1 -> "java.lang.Boolean.TRUE" to "java.lang.Boolean"
                        else -> null
                    }
                }
            }
            if (info != null && info.className == "java.lang.Integer" && hubs.instanceSize("java.lang.Integer") == 8) {
                val home = PlatformJdk.homeFor(binary)
                val fields = home?.let { io.vlinx.image.analyzer.codegen.PlatformMethodLines.classBytesFromJdk("java.lang.Integer", it) }
                    ?.let { io.vlinx.image.analyzer.codegen.PlatformBytecode.readClass(it).fields }
                    ?.filter { (it.access and 8) == 0 }
                if (fields?.singleOrNull()?.descriptor == "I") {
                    binary.readHeapWord(info.offset, 4L)?.let { return "java.lang.Integer.valueOf($it)" to "java.lang.Integer" }
                }
            }
            if (info != null && hubs.isSubtype(info.className, "java.nio.charset.Charset") && hubs.isPlatformClass(info.className)) {
                val home = PlatformJdk.homeFor(binary)
                val chain = hubs.superChain(info.className).takeWhile { it != "java.lang.Object" }
                val csSize = hubs.fixedFieldsSize(info.className)
                if (home != null && "java.nio.charset.Charset" in chain && csSize != null && csSize in 8..64) {
                    val allInstFields = ArrayList<Pair<String, io.vlinx.image.analyzer.codegen.PlatformBytecode.Field>>()
                    var complete = true
                    for (c in chain) {
                        val fs = io.vlinx.image.analyzer.codegen.PlatformBytecode.fieldsFromJdk(c, home)
                        if (fs == null) { complete = false; break }
                        for (f in fs) if ((f.access and 8) == 0) allInstFields.add(c to f)
                    }
                    val soleStrField = if (complete) {
                        allInstFields.filter { it.second.descriptor == "Ljava/lang/String;" }.singleOrNull()
                    } else null
                    if (soleStrField != null && soleStrField.first == "java.nio.charset.Charset" && soleStrField.second.name == "name") {
                        val namesFound = (4L until csSize.toLong() step 4L).mapNotNull { off ->
                            val ref = binary.readHeapReference(info.offset, off) ?: return@mapNotNull null
                            if (try { binary.heapObjectClassName(ref) == "java.lang.String" } catch (_: Throwable) { false }) {
                                (binary.getInstanceFromHeap(ref)?.value as? StringInstanceInfo)?.value
                            } else null
                        }
                        val charsetName = namesFound.singleOrNull()
                        if (charsetName != null) {
                            val stdField = java.nio.charset.StandardCharsets::class.java.fields.filter { f ->
                                val mod = f.modifiers
                                java.lang.reflect.Modifier.isPublic(mod) &&
                                    java.lang.reflect.Modifier.isStatic(mod) &&
                                    java.lang.reflect.Modifier.isFinal(mod) &&
                                    java.nio.charset.Charset::class.java.isAssignableFrom(f.type)
                            }.filter { f ->
                                val cs = runCatching { f.get(null) as? java.nio.charset.Charset }.getOrNull()
                                cs != null && cs.name() == charsetName && cs.javaClass.name == info.className
                            }.singleOrNull()
                            if (stdField != null) {
                                return "java.nio.charset.StandardCharsets.${stdField.name}" to "java.nio.charset.Charset"
                            }
                            val supported = runCatching {
                                java.nio.charset.Charset.isSupported(charsetName) &&
                                    java.nio.charset.Charset.forName(charsetName).javaClass.name == info.className
                            }.getOrDefault(false)
                            if (supported) {
                                return "java.nio.charset.Charset.forName(${quote(charsetName)})" to "java.nio.charset.Charset"
                            }
                        }
                    }
                }
            }
            if (info != null && info.className == "java.util.Base64\$Decoder") {
                val offsets = base64DecoderOffsets(binary)
                if (offsets != null) {
                    val (isUrlOff, isMimeOff) = offsets
                    val isUrl = try { binary.readHeapBytes(info.offset + isUrlOff, 1)[0].toInt() and 0xff } catch (_: Throwable) { -1 }
                    val isMime = try { binary.readHeapBytes(info.offset + isMimeOff, 1)[0].toInt() and 0xff } catch (_: Throwable) { -1 }
                    when {
                        isUrl == 0 && isMime == 0 -> return "java.util.Base64.getDecoder()" to "java.util.Base64\$Decoder"
                        isUrl == 1 && isMime == 0 -> return "java.util.Base64.getUrlDecoder()" to "java.util.Base64\$Decoder"
                        isUrl == 0 && isMime == 1 -> return "java.util.Base64.getMimeDecoder()" to "java.util.Base64\$Decoder"
                    }
                }
            }
            return null
        }
        // r14 + (compressed << 3)
        if (e is Expr.Binary && e.op == BinOp.ADD) {
            val a = stripUse(e.a); val b = stripUse(e.b)
            if (a is Expr.Entry && a.loc == abi.heapBaseLoc && b is Expr.Binary && b.op == BinOp.MUL && stripUse(b.b) == Expr.Const(8, 8)) {
                // 压缩值的低 32 位经零扩展、截断、栈槽来回搬动都不变：一直剥到读取或已命名的变量
                var compressed = stripUse(b.a)
                val peeledValues = HashSet<SsaValue>()
                while (true) {
                    while (compressed is Expr.Ext && !compressed.signed || compressed is Expr.Trunc && compressed.width >= 4)
                        compressed = stripUse(if (compressed is Expr.Ext) compressed.a else (compressed as Expr.Trunc).a)
                    // 已落成变量的引用元素
                    if (compressed is Expr.Use && compressed.value in names) {
                        val t = types[compressed.value] ?: typeOf(compressed.value, HashSet())
                        if (isRef(t)) return names.getValue(compressed.value) to t
                        val def = compressed.value.def
                        if (t in setOf("int", "long") && def != null && peeledValues.add(compressed.value) &&
                            ((def is Expr.Trunc && def.width >= 4) || (def is Expr.Ext && !def.signed) || def is Expr.Use)
                        ) {
                            compressed = stripUse(def)
                            continue
                        }
                    }
                    // Before names exist, a compressed phi still carries the
                    // reference types proved for its incoming values. Query those
                    // types without replacing the phi by a fresh field read.
                    if ((typing || names.isEmpty()) && compressed is Expr.Use && compressed.value.isPhi) {
                        val t = exprType(compressed, HashSet())
                        if (isRef(t)) return "?" to t
                    }
                    if (compressed is Expr.Use && compressed.value.isPhi && peeledValues.add(compressed.value)) {
                        val common = unwrapCommonCompressedPhi(compressed.value)
                        if (common != null) {
                            compressed = common
                            continue
                        }
                    }
                    break
                }
                if (System.getenv("NIA_EOF_DEBUG") == "1") io.vlinx.logging.Logger.INFO("eof decode ${compressed} named=${compressed is Expr.Use && compressed.value in names} -> ${(compressed as? Expr.Load)?.let { elementOrField(it, false) }}")
                if (compressed is Expr.Load && compressed.width == 4) return elementOrField(compressed, !typing)?.takeIf { isRef(it.second) }
            }
        }
        return null
    }

    /**
     * Unwraps a compressed-reference PHI only when all incoming arms recursively resolve
     * (through pure copies, lossless `trunc` >= 4, unsigned `ext`, and nested PHIs) to the
     * exact same `SsaValue` or structurally equivalent `load4`. Fails closed otherwise.
     */
    private fun unwrapCommonCompressedPhi(phi: SsaValue): Expr? {
        val active = HashSet<SsaValue>()
        val roots = ExpressionRoots()
        val backEdge = Any()
        fun canonAddr(addr: Expr, depth: Int = 0): Expr {
            if (depth > 16) return addr
            val r = roots.resolve(addr)
            return when (r) {
                is Expr.Binary -> Expr.Binary(r.op, canonAddr(r.a, depth + 1), canonAddr(r.b, depth + 1), r.width)
                is Expr.Ext -> if (!r.signed) canonAddr(r.a, depth + 1) else Expr.Ext(canonAddr(r.a, depth + 1), r.signed, r.width)
                is Expr.Trunc -> if (r.width >= 4) canonAddr(r.a, depth + 1) else Expr.Trunc(canonAddr(r.a, depth + 1), r.width)
                else -> r
            }
        }
        fun resolveArm(e0: Expr, depth: Int): Pair<Any, Expr>? {
            if (depth > 32) return null
            var cur = e0
            val localSeen = HashSet<SsaValue>()
            while (true) {
                if (cur is Expr.Ext && !cur.signed) { cur = cur.a; continue }
                if (cur is Expr.Trunc && cur.width >= 4) { cur = cur.a; continue }
                if (cur is Expr.Use) {
                    val v = cur.value
                    if (v in active) return backEdge to cur
                    if (v in names) {
                        val t = types[v] ?: typeOf(v, HashSet())
                        if (isRef(t)) return v to cur
                        val d = v.def
                        if (t in setOf("int", "long") && d != null && localSeen.add(v) &&
                            ((d is Expr.Trunc && d.width >= 4) || (d is Expr.Ext && !d.signed) || d is Expr.Use)
                        ) {
                            cur = d
                            continue
                        }
                        if (!v.isPhi) return v to cur
                    }
                    if (!v.isPhi) {
                        val d = v.def
                        if (d != null && localSeen.add(v)) {
                            cur = d
                            continue
                        }
                        return v to cur
                    }
                    if (!active.add(v)) return backEdge to cur
                    try {
                        val inputs = v.phiInputs?.values ?: return null
                        if (inputs.isEmpty()) return null
                        var commonKey: Any? = null
                        var commonExpr: Expr? = null
                        for (arm in inputs) {
                            val res = resolveArm(arm, depth + 1) ?: return null
                            if (res.first === backEdge) continue
                            if (commonKey == null) {
                                commonKey = res.first
                                commonExpr = res.second
                            } else if (commonKey != res.first) {
                                return null
                            }
                        }
                        return if (commonKey != null && commonExpr != null) commonKey to commonExpr else null
                    } finally {
                        active.remove(v)
                    }
                }
                if (cur is Expr.Load && cur.width == 4) {
                    return ("load4" to canonAddr(cur.address)) to cur
                }
                return null
            }
        }
        val result = resolveArm(Expr.Use(phi), 0) ?: return null
        return if (result.first === backEdge) null else result.second
    }

    private fun isRef(t: String) = t !in setOf("int", "long", "short", "byte", "char", "boolean", "double", "float", "const", "?", "null", "void")

    /** load 的地址拆成 (引用, 常量偏移, 变址*比例) */
    private data class Address(val base: Expr, val offset: Long, val index: Expr?, val scale: Long,
                               val reference: Pair<String, String>?)

    private fun refOf(a: Address): Pair<String, String>? = a.reference ?: refOf(a.base)

    private fun address(e0: Expr): Address? {
        if (staticOf(e0) != null) return null
        // A nested field address asks about its base during flattening, heap
        // handling and final selection. Resolve each positive reference once
        // in this address query, and carry that result to the immediate caller.
        // Keeping this local avoids stale facts, names or block/type contexts.
        val references = java.util.IdentityHashMap<Expr, Pair<String, String>>()
        fun reference(e: Expr): Pair<String, String>? = references[e]
            ?: refOf(e)?.also { references[e] = it }
        var offset = 0L; var index: Expr? = null; var scale = 1L
        val terms = ArrayList<Expr>()
        fun flatten(x0: Expr) {
            val x = stripUse(x0)
            if (x is Expr.Binary && x.op == BinOp.ADD && reference(x) == null) { flatten(x.a); flatten(x.b) } else terms.add(x)
        }
        flatten(e0)
        // 枚举实例地址与字段偏移被合并成常量：按已验证的实例范围恢复基址，字段仍按运行时读写。
        if (terms.all { it is Expr.Const || it is Expr.Entry && it.loc == abi.heapBaseLoc }) {
            val hb = terms.singleOrNull { it is Expr.Entry && it.loc == abi.heapBaseLoc }
            val c = terms.filterIsInstance<Expr.Const>().sumOf { it.value }
            if (hb != null) {
                val start = Enums.of(binary).containing(c)?.offset ?: hubs.containingUserInstance(c)?.first
                if (start != null) {
                    terms.clear()
                    terms.add(Expr.Binary(BinOp.ADD, hb, Expr.Const(start, 8), 8))
                    terms.add(Expr.Const(c - start, 8))
                }
            }
        }
        // r14 + 常量落在构建时就建好、由静态字段持有的基本类型数组里：基址换成那个数组；
        // 但若 c 本身是一个静态字段槽位(例如 staticObjectFields 里的引用静态字段)，保留静态字段读写，不按数组常量处理。
        if (terms.none { reference(it) != null }) {
            val hb = terms.firstOrNull { it is Expr.Entry && it.loc == abi.heapBaseLoc }
            val c = terms.filterIsInstance<Expr.Const>().sumOf { it.value }
            if (hb != null && c > 0 && StaticFields.of(binary).locate(c) == null) StaticFields.of(binary).arrayAt(c)?.takeIf { it.element != "byte" }?.let { arr ->
                run {
                    terms.removeAll { it is Expr.Const }; terms.remove(hb)
                    terms.add(0, Expr.Binary(BinOp.ADD, hb, Expr.Const(arr.start, 8), 8)); terms.add(Expr.Const(c - arr.start, 8))
                }
            }
        }
        // r14 + x*8 分散在寻址里：合回压缩引用的解码
        val heapBase = terms.firstOrNull { it is Expr.Entry && it.loc == abi.heapBaseLoc }
        val scaled = terms.firstOrNull { it is Expr.Binary && it.op == BinOp.MUL && stripUse(it.b) == Expr.Const(8, 8) }
        if (heapBase != null && scaled != null) {
            val decoded = Expr.Binary(BinOp.ADD, heapBase, scaled, 8)
            if (reference(decoded) != null || stringFieldBase(decoded)) { terms.remove(heapBase); terms.remove(scaled); terms.add(0, decoded) }
        }
        var base: Expr? = null
        for (t in terms) when {
            t is Expr.Const -> offset += t.value
            t is Expr.Binary && t.op == BinOp.MUL && stripUse(t.b) is Expr.Const && index == null -> { index = t.a; scale = (stripUse(t.b) as Expr.Const).value }
            base == null && (reference(t) != null || t is Expr.Binary && t.op == BinOp.ADD && stringFieldBase(t)) -> base = t
            index == null -> { index = t; scale = 1 }
            else -> return null
        }
        val resolvedBase = base ?: return null
        val declared = references[resolvedBase]
        // A virtual override keeps the shared Java signature even when this
        // implementation's callers supply a narrower object. Use those actual
        // observations only for an independently established field access;
        // do not cast identity comparisons or reinterpret declaration bounds
        // as concrete observations.
        val narrowed = if (index == null && offset >= 4 && declared != null && selfAddress != 0L) {
            val locations = parameterLocations.withIndex().filter { self.isStatic || it.index != 0 }
                .associate { it.value.first to it.index }
            val source = ArgumentFlow.parameters(resolvedBase, locations.keys)?.singleOrNull()
            val observed = source?.let { facts.observedArgType(selfAddress, locations.getValue(it)) }
            if (observed != null && observed != declared.second && Signatures.isUserClass(binary, observed) &&
                hubs.isSubtype(observed, declared.second) && (hubs.instanceSize(observed) ?: 0) > offset &&
                facts.widthAt(observed, offset) != null && facts.field(observed, offset) != null)
                "((${sourceType(observed)}) ${paren(declared.first)})" to observed
            else null
        } else null
        return Address(resolvedBase, offset, index, scale, narrowed ?: declared)
    }

    private fun elementType(array: String) = array.removeSuffix("[]")

    private fun elementWidth(t: String) = when (t) { "long", "double" -> 8; "short", "char" -> 2; "byte", "boolean" -> 1; else -> 4 }

    private fun isArrayLength(l: Expr.Load): Boolean {
        val a = address(l.address) ?: return false
        return l.width == 4 && a.index == null && a.offset == 4L && refOf(a)?.second?.endsWith("[]") == true
    }

    private val guardLoadCounts by lazy {
        ReferenceGuards.loadCounts(ssa.blocks.values.flatMap { block ->
            block.stmts.filterIsInstance<Stmt.Assign>().mapNotNull { it.value.def }
        })
    }
    private data class BoxSpec(val boxClass: String, val unboxMethod: String, val primitiveType: String, val fieldDesc: String, val width: Int)
    private val boxSpecs = listOf(
        BoxSpec("java.lang.Boolean", "booleanValue", "boolean", "Z", 1),
        BoxSpec("java.lang.Byte", "byteValue", "byte", "B", 1),
        BoxSpec("java.lang.Short", "shortValue", "short", "S", 2),
        BoxSpec("java.lang.Character", "charValue", "char", "C", 2),
        BoxSpec("java.lang.Integer", "intValue", "int", "I", 4),
        BoxSpec("java.lang.Float", "floatValue", "float", "F", 4),
        BoxSpec("java.lang.Long", "longValue", "long", "J", 8),
        BoxSpec("java.lang.Double", "doubleValue", "double", "D", 8)
    )
    private val boxPayloads: Map<String, Pair<Long, Int>?> by lazy {
        val out = HashMap<String, Pair<Long, Int>?>()
        val home = PlatformJdk.homeFor(binary)
        for (spec in boxSpecs) {
            val proved = io.vlinx.image.analyzer.ir1.analysis.NativeHeapGetter.field(binary, spec.boxClass, spec.unboxMethod, false)
                ?.let { it.offset to it.bytes }
                ?: run {
                    val expectedSize = if (spec.width == 8) 16 else 8
                    val expectedOff = if (spec.width == 8) 8L else 4L
                    if (hubs.instanceSize(spec.boxClass) != expectedSize || home == null) return@run null
                    val fields = io.vlinx.image.analyzer.codegen.PlatformMethodLines.classBytesFromJdk(spec.boxClass, home)
                        ?.let { io.vlinx.image.analyzer.codegen.PlatformBytecode.readClass(it).fields }
                        ?.filter { (it.access and 8) == 0 } ?: return@run null
                    if (fields.singleOrNull()?.descriptor == spec.fieldDesc) expectedOff to spec.width else null
                }
            out[spec.boxClass] = proved
        }
        out
    }
    private val throwableMessagePayload by lazy {
        io.vlinx.image.analyzer.ir1.analysis.NativeHeapGetter.field(binary, "java.lang.Throwable", "getMessage", true)
    }

    private fun throwableMessageField(l: Expr.Load, a: Address, ref: String, type: String, withText: Boolean): Pair<String, String>? {
        if (a.index != null || l.width != 4) return null
        if (!hubs.isSubtype(type, "java.lang.Throwable")) return null
        val payload = throwableMessagePayload ?: return null
        if (payload.offset != a.offset || payload.bytes != l.width) return null
        return (if (withText) "${paren(ref)}.getMessage()" else "") to "java.lang.String"
    }

    private val threadNamePayload by lazy {
        io.vlinx.image.analyzer.ir1.analysis.NativeHeapGetter.field(binary, "java.lang.Thread", "getName", true)
            ?: run {
                val home = PlatformJdk.homeFor(binary) ?: return@run null
                val getM = io.vlinx.image.analyzer.codegen.PlatformBytecode.methodsFromJdk("java.lang.Thread", home).orEmpty().singleOrNull {
                    it.name == "getName" && it.descriptor == "()Ljava/lang/String;" && (it.access and 0x0001) != 0
                } ?: return@run null
                val getIns = getM.instructions
                val nameField = if (getIns.size == 3 && getIns[0].opcode == 42 && getIns[1].opcode == 180 && getIns[2].opcode == 176 &&
                    getIns[1].member?.descriptor == "Ljava/lang/String;"
                ) getIns[1].member!!.name else return@run null
                val setM = io.vlinx.image.analyzer.codegen.PlatformBytecode.methodsFromJdk("java.lang.Thread", home).orEmpty().singleOrNull {
                    it.name == "setName" && it.descriptor == "(Ljava/lang/String;)V" && (it.access and 0x0001) != 0
                } ?: return@run null
                val solePut = setM.instructions.filter { it.opcode == 181 }.singleOrNull()?.member ?: return@run null
                if (solePut.name != nameField || solePut.descriptor != "Ljava/lang/String;") return@run null
                val roots2 = ExpressionRoots()
                val rdie = Expr.Entry(abi.intArg(0), 8)
                val rsie = Expr.Entry(abi.intArg(1), 8)
                val r14e = Expr.Entry(abi.heapBaseLoc, 8)
                val offs = LinkedHashSet<Long>()
                for (mi in mapping.methodsByQualifiedName("java.lang.Thread.setName")) {
                    val g = io.vlinx.image.analyzer.ir1.analysis.NativeStaticInitialization.graph(binary, mi.address) ?: continue
                    val s2 = runCatching { SsaBuilder(g, abi).build() }.getOrNull() ?: continue
                    for (b in s2.blocks.values) {
                        for (st in b.stmts) {
                            if (st !is Stmt.Store || st.width != 4) continue
                            val addr = roots2.resolve(st.target) as? Expr.Binary ?: continue
                            if (addr.op != BinOp.ADD) continue
                            val base = roots2.resolve(addr.a)
                            val off = (roots2.resolve(addr.b) as? Expr.Const)?.value ?: continue
                            if (base != rdie || off !in 4L..128L || off % 4L != 0L) continue
                            var v = roots2.resolve(st.value)
                            while (true) {
                                val cur = v
                                v = when {
                                    cur is Expr.Trunc -> roots2.resolve(cur.a)
                                    cur is Expr.Ext && !cur.signed -> roots2.resolve(cur.a)
                                    else -> break
                                }
                            }
                            val vBin = v as? Expr.Binary
                            if (vBin != null && (vBin.op == BinOp.SHR || vBin.op == BinOp.SAR) && (roots2.resolve(vBin.b) as? Expr.Const)?.value == 3L) {
                                val sub = roots2.resolve(vBin.a) as? Expr.Binary
                                if (sub != null && sub.op == BinOp.SUB && roots2.resolve(sub.a) == rsie && roots2.resolve(sub.b) == r14e) {
                                    offs.add(off)
                                }
                            }
                        }
                    }
                }
                offs.singleOrNull()?.let { io.vlinx.image.analyzer.ir1.analysis.NativeFieldRead.Read(it, 4) }
            }
    }

    private fun threadNameField(l: Expr.Load, a: Address, ref: String, type: String, withText: Boolean): Pair<String, String>? {
        if (a.index != null || l.width != 4) return null
        if (!hubs.isSubtype(type, "java.lang.Thread")) return null
        val payload = threadNamePayload ?: return null
        if (payload.offset != a.offset || payload.bytes != l.width) return null
        return (if (withText) "${paren(ref)}.getName()" else "") to "java.lang.String"
    }

    private fun optionalValueField(l: Expr.Load, a: Address, ref: String, type: String, withText: Boolean): Pair<String, String>? {
        if (a.index != null || l.width != 4 || a.offset != 4L) return null
        if (type != "java.util.Optional") return null
        if (hubs.fixedFieldsSize("java.util.Optional") != 8) return null
        val home = PlatformJdk.homeFor(binary) ?: return null
        val bytes = io.vlinx.image.analyzer.codegen.PlatformMethodLines.classBytesFromJdk("java.util.Optional", home) ?: return null
        val fields = runCatching { io.vlinx.image.analyzer.codegen.PlatformBytecode.readClass(bytes).fields }.getOrNull() ?: return null
        if (fields.filter { (it.access and 8) == 0 }.singleOrNull()?.descriptor != "Ljava/lang/Object;") return null
        return (if (withText) "${paren(ref)}.orElse(null)" else "") to "java.lang.Object"
    }

    /** JDK-bytecode-proved `Atomic*.get()` for single-field atomic wrappers (`AtomicInteger`, `AtomicLong`, `AtomicBoolean`, `AtomicReference`). */
    private fun atomicValueField(l: Expr.Load, a: Address, ref: String, type: String, withText: Boolean): Pair<String, String>? {
        if (a.index != null) return null
        val spec = when (type) {
            "java.util.concurrent.atomic.AtomicInteger" -> Triple("I", 4L, "int")
            "java.util.concurrent.atomic.AtomicLong" -> Triple("J", 8L, "long")
            "java.util.concurrent.atomic.AtomicBoolean" -> Triple("I", 4L, "boolean")
            "java.util.concurrent.atomic.AtomicReference" -> Triple("Ljava/lang/Object;", 4L, "java.lang.Object")
            else -> return null
        }
        val (fieldDesc, expectedOff, retType) = spec
        val expectedW = if (fieldDesc == "J") 8 else 4
        if (a.offset != expectedOff || l.width != expectedW) return null
        val home = PlatformJdk.homeFor(binary) ?: return null
        val bytes = io.vlinx.image.analyzer.codegen.PlatformMethodLines.classBytesFromJdk(type, home) ?: return null
        val cls = runCatching { io.vlinx.image.analyzer.codegen.PlatformBytecode.readClass(bytes) }.getOrNull() ?: return null
        if (cls.fields.filter { (it.access and 8) == 0 }.singleOrNull()?.descriptor != fieldDesc) return null
        val expectedRetDesc = when (retType) { "int" -> "()I"; "long" -> "()J"; "boolean" -> "()Z"; else -> "()Ljava/lang/Object;" }
        if (cls.methods.none { it.name == "get" && it.descriptor == expectedRetDesc && (it.access and 0x0001) != 0 }) return null
        return (if (withText) "${paren(ref)}.get()" else "") to retType
    }

    /** Binary-proved unboxing of JDK primitive wrapper payloads (`Boolean`, `Byte`, `Short`,
     * `Character`, `Integer`, `Float`, `Long`, `Double`). Requires an exact wrapper type
     * (static or dominating positive type guard) and a binary/JDK-proved single payload offset. */
    private fun boxedPrimitiveField(l: Expr.Load, a: Address, ref: String, type: String, withText: Boolean): Pair<String, String>? {
        if (a.index != null) return null
        val exact = if (boxSpecs.any { it.boxClass == type }) type else {
            if (!ReferenceGuards.uniqueLoads(a.base, guardLoadCounts)) return null
            ReferenceGuards.positiveType(a.base, currentBlock, typeGuards,
                { ssa.blocks[it]?.idom }, { hubs.commonSupertype(it.toList()) })
        } ?: return null
        val spec = boxSpecs.firstOrNull { it.boxClass == exact && it.width == l.width } ?: return null
        if (!hubs.isSubtype(exact, type)) return null
        val (offset, bytes) = boxPayloads[exact] ?: return null
        if (offset != a.offset || bytes != l.width ||
            hubs.fixedFieldsSize(exact)?.let { a.offset >= 4 && a.offset + l.width <= it } != true) return null
        val receiver = if (type == exact) paren(ref) else "(($exact) ${paren(ref)})"
        return (if (withText) "$receiver.${spec.unboxMethod}()" else "") to spec.primitiveType
    }

    /** Proves `java.util.ArrayList.size` offset directly from compiled `ArrayList.size()` native SSA. */
    private fun arrayListSizeField(l: Expr.Load, a: Address, ref: String, type: String, withText: Boolean): Pair<String, String>? {
        if (a.index != null || l.width != 4) return null
        if (type !in setOf("java.util.ArrayList", "java.util.List", "java.util.Collection")) return null
        val sizeOff = arrayListSizeOffset(binary) ?: return null
        if (a.offset != sizeOff) return null
        return (if (withText) "${paren(ref)}.size()" else "") to "int"
    }

    /**
     * Proves an inlined runtime-initialized (or non-literal external) static reference field load
     * on a verified `--runtime-classpath` class (e.g. `SecurityContextHolder.strategy` inlined from
     * `SecurityContextHolder.getContext()`). Requires inline-stack + JAR bytecode `getstatic` proof
     * and an accessible static field or accessible 2-instruction `[getstatic, areturn]` static getter.
     */
    private fun runtimeDependencyStaticField(l: Expr.Load, f: StaticFields.Field, withText: Boolean): Pair<String, String>? {
        if (f.kind != StaticFields.Kind.OBJECT || l.width != 4) return null
        if (facts.staticReferenceTypes(f.offset).isNotEmpty()) return null
        val initType = StaticFields.of(binary).initialType(f)
        if (initType != null && initType != "?") return null
        val loadVal = ssa.values.firstOrNull { sv ->
            val d = sv.def ?: return@firstOrNull false
            d === l || (d is Expr.Ext && !d.signed && d.a === l)
        }
        fun exprReadsLoad(e: Expr, depth: Int = 0): Boolean {
            if (depth > 8) return false
            if (e === l) return true
            return when (e) {
                is Expr.Use -> if (loadVal != null && e.value === loadVal) true else e.value.def?.let { exprReadsLoad(it, depth + 1) } == true
                is Expr.Ext -> !e.signed && exprReadsLoad(e.a, depth + 1)
                is Expr.Trunc -> e.width >= l.width && exprReadsLoad(e.a, depth + 1)
                is Expr.Binary -> if (e.op == BinOp.ADD || e.op == BinOp.MUL || e.op == BinOp.SHL)
                    exprReadsLoad(e.a, depth + 1) || exprReadsLoad(e.b, depth + 1) else false
                else -> false
            }
        }
        val stacks = ArrayList<List<io.vlinx.image.analyzer.meta.svm.SVMMethodMapping.ResolvedInlineFrame>>()
        loadVal?.let { mapping.getInlineStack(it.address) }?.let(stacks::add)
        for (b in reachable) {
            val blk = ssa.blocks.getValue(b)
            for (st in blk.stmts) if (st is Stmt.Call) {
                val args = calls[st.site]?.args ?: st.site.env.values
                if (args.any { exprReadsLoad(it) }) {
                    val idx = blk.instructions.indexOf(st.address)
                    val nextIp = if (idx >= 0) blk.instructions.getOrNull(idx + 1) else null
                    val stk = nextIp?.let(mapping::getInlineStack)
                        ?: mapping.getInlineStack(st.address + callSize)
                        ?: mapping.getInlineStack(st.address + 2)
                        ?: mapping.getInlineStack(st.address + 3)
                        ?: mapping.getInlineStack(st.address)
                    if (!stk.isNullOrEmpty()) stacks.add(stk)
                }
            }
        }
        if (stacks.isEmpty()) return null
        val provedMembers = LinkedHashSet<io.vlinx.image.analyzer.codegen.PlatformBytecode.Member>()
        for (stk in stacks) {
            for (frame in stk) {
                if (!RuntimeDependencies.contains(binary, frame.className)) continue
                val allNamed = RuntimeDependencies.methods(binary, frame.className).orEmpty().filter { it.name == frame.methodName }
                if (allNamed.isEmpty()) continue
                val lineMatched = if (frame.sourceLineNumber > 0) allNamed.filter { frame.sourceLineNumber in it.sourceLines } else emptyList()
                val methods = lineMatched.ifEmpty { allNamed }
                val getStatics = methods.flatMap { m ->
                    m.instructions.mapNotNull { ins ->
                        if (ins.opcode == 178) ins.member?.takeIf { it.descriptor.startsWith("L") || it.descriptor.startsWith("[") } else null
                    }
                }.distinct()
                val unique = getStatics.singleOrNull()
                if (unique != null && RuntimeDependencies.contains(binary, unique.owner)) {
                    provedMembers.add(unique)
                    break
                }
            }
        }
        val member = provedMembers.singleOrNull() ?: return null
        val fieldType = RuntimeDependencyFields.descriptorType(member.descriptor) ?: return null
        val caller = ctorOwner ?: self.owner
        if (RuntimeDependencies.isSourceAccessible(binary, caller, member.owner)) {
            val fieldDecl = RuntimeDependencies.fields(binary, member.owner).orEmpty().firstOrNull {
                it.name == member.name && it.descriptor == member.descriptor && (it.access and 0x0008) != 0
            }
            if (fieldDecl != null) {
                val isPublic = (fieldDecl.access and 0x0001) != 0
                val isSamePkg = (fieldDecl.access and 0x0002) == 0 &&
                    caller.substringBeforeLast('.', "") == member.owner.substringBeforeLast('.', "")
                if (isPublic || isSamePkg) {
                    return (if (withText) "${sourceType(member.owner)}.${member.name}" else "") to fieldType
                }
            }
        }
        val getter = RuntimeDependencies.methods(binary, member.owner).orEmpty().filter { gm ->
            (gm.access and 0x0008) != 0 &&
                RuntimeDependencies.isMethodAccessible(binary, caller, member.owner, gm.name, gm.descriptor) &&
                !gm.hasExceptionHandlers &&
                gm.instructions.size == 2 &&
                gm.instructions[0].opcode == 178 &&
                gm.instructions[0].member == member &&
                gm.instructions[1].opcode == 176 &&
                RuntimeDependencyFields.parseMethodDescriptor(gm.descriptor)?.let { (ps, rt) -> ps.isEmpty() && rt == fieldType } == true
        }.singleOrNull() ?: return null
        return (if (withText) "${sourceType(member.owner)}.${getter.name}()" else "") to fieldType
    }

    /** 数组元素或数组长度：(文本, 类型) */
    private fun elementOrField(l: Expr.Load, withText: Boolean = true): Pair<String, String>? {
        if (isMain && wrappedMainArguments?.let { RuntimeMainArguments.reads(l, it) } == true)
            return (if (withText) "args" else "") to "java.lang.String[]"
        staticOf(l.address, l.width)?.let { f ->
            runtimeDependencyStaticField(l, f, withText)?.let { return it }
            return staticRef(f.name) to staticType(f, l.width)
        }
        val dbg = System.getenv("NIA_EOF_DEBUG") == "1"
        val a = address(l.address) ?: return null.also { if (dbg) io.vlinx.logging.Logger.INFO("eof no-address ${l.address}") }
        val (ref, type) = refOf(a) ?: return null.also { if (dbg) io.vlinx.logging.Logger.INFO("eof no-ref base=${a.base}") }
        boxedPrimitiveField(l, a, ref, type, withText)?.let { return it }
        throwableMessageField(l, a, ref, type, withText)?.let { return it }
        threadNameField(l, a, ref, type, withText)?.let { return it }
        arrayListSizeField(l, a, ref, type, withText)?.let { return it }
        optionalValueField(l, a, ref, type, withText)?.let { return it }
        atomicValueField(l, a, ref, type, withText)?.let { return it }
        val narrowedType = if (a.index == null && !type.endsWith("[]")) guardedType(a.base, type) else null
        val depType = narrowedType?.takeIf { !Signatures.isUserClass(binary, it) || RuntimeDependencies.contains(binary, it) } ?: type
        val depRef = if (depType != type) "((${sourceType(depType)}) ${paren(ref)})" else paren(ref)
        if (a.index == null && hubs.isInterface(type) == true &&
            (RuntimeDependencies.contains(binary, type) ||
                hubs.subtypes(type).any { RuntimeDependencies.contains(binary, it.name) })
        ) {
            RuntimeDependencyFields.of(binary).uniqueInterfacePureGetter(type, a.offset, l.width)?.let { getter ->
                return (if (withText) "${paren(ref)}.${getter.methodName}()" else "") to getter.returnType
            }
        }
        if (a.index == null && (RuntimeDependencies.contains(binary, depType) ||
                ((hubs.isInterface(depType) == true || hubs.isAbstract(depType) == true) &&
                    hubs.subtypes(depType).any { RuntimeDependencies.contains(binary, it.name) }))
        ) {
            val depFields = RuntimeDependencyFields.of(binary)
            depFields.pureGetter(depType, a.offset, l.width)?.let { getter ->
                return (if (withText) "$depRef.${getter.methodName}()" else "") to getter.returnType
            }
            if (hubs.isInterface(depType) == true) {
                depFields.uniqueInterfacePureGetter(depType, a.offset, l.width)?.let { getter ->
                    return (if (withText) "$depRef.${getter.methodName}()" else "") to getter.returnType
                }
            }
            depFields.uniqueSubtypePureGetter(depType, a.offset, l.width, hubs)?.let { (narrowOwner, getter) ->
                val targetRef = if (hubs.isInterface(depType) == true &&
                    depFields.interfaceDeclaresMethod(depType, getter.methodName, getter.descriptor)
                ) depRef else "((${sourceType(narrowOwner)}) ${paren(ref)})"
                return (if (withText) "$targetRef.${getter.methodName}()" else "") to getter.returnType
            }
            // Inlined pure getter proved from either (a) inline stack at the load's instruction, or
            // (b) a downstream call (receiver or typed argument) or return consuming this exact load,
            // uniquely identifying a single public pure getter on `depType`'s class hierarchy.
            val loadVal = ssa.values.firstOrNull { sv ->
                val d = sv.def ?: return@firstOrNull false
                d === l || (d is Expr.Ext && !d.signed && d.a === l)
            }
            val loadStack = loadVal?.let { binary.svmMapping().getInlineStack(it.address) }.orEmpty()
            val loadCaller = ctorOwner ?: self.owner
            val allPureGetters = hubs.superChain(depType).flatMap { c ->
                RuntimeDependencies.methods(binary, c).orEmpty().mapNotNull { m ->
                    if ((m.access and 0x0001) == 0 &&
                        !RuntimeDependencies.isMethodAccessible(binary, loadCaller, c, m.name, m.descriptor)
                    ) return@mapNotNull null
                    val mem = RuntimeDependencyFields.pureGetterMember(c, m) ?: return@mapNotNull null
                    if (RuntimeDependencyFields.storageWidth(mem.descriptor) != l.width) return@mapNotNull null
                    val retT = RuntimeDependencyFields.parseMethodDescriptor(m.descriptor)?.second ?: return@mapNotNull null
                    Triple(c, m.name, retT)
                }
            }.distinctBy { "${it.second}:${it.third}" }
            val byStack = if (loadStack.isNotEmpty()) {
                allPureGetters.filter { (c, mn, _) -> loadStack.any { f -> f.className == c && f.methodName == mn } }.singleOrNull()
            } else null
            val byCallUse = if (byStack == null && allPureGetters.isNotEmpty()) {
                val consumerTypes = LinkedHashSet<String>()
                fun exprReadsLoad(e: Expr, depth: Int = 0): Boolean {
                    if (depth > 8) return false
                    if (e === l) return true
                    return when (e) {
                        is Expr.Use -> if (loadVal != null && e.value === loadVal) true else e.value.def?.let { exprReadsLoad(it, depth + 1) } == true
                        is Expr.Ext -> !e.signed && exprReadsLoad(e.a, depth + 1)
                        is Expr.Trunc -> e.width >= l.width && exprReadsLoad(e.a, depth + 1)
                        is Expr.Binary -> if (e.op == BinOp.ADD || e.op == BinOp.MUL || e.op == BinOp.SHL)
                            exprReadsLoad(e.a, depth + 1) || exprReadsLoad(e.b, depth + 1) else false
                        else -> false
                    }
                }
                for ((_, rc) in calls) {
                    val argOff = if (rc.sig.isStatic) 0 else 1
                    if (!rc.sig.isStatic && rc.args.isNotEmpty() && exprReadsLoad(rc.args[0])) {
                        if (rc.sig.owner != "java.lang.Object") consumerTypes.add(rc.sig.owner)
                    }
                    for (pi in rc.sig.params.indices) {
                        val argExpr = rc.args.getOrNull(argOff + pi) ?: continue
                        val pt = rc.sig.params[pi]
                        if (pt == "java.lang.Object" || pt == "?" || pt == "void") continue
                        if (l.width == 4 && pt in ProgramFacts.PRIMITIVE && pt !in setOf("int", "float")) continue
                        if (exprReadsLoad(argExpr)) consumerTypes.add(pt)
                    }
                }
                val retSelf = self.returnType
                if (retSelf != "void" && retSelf != "java.lang.Object" && retSelf != "?") {
                    for (blk in ssa.blocks.values) {
                        for (st in blk.stmts) {
                            if (st is Stmt.Return) {
                                val rv = st.env[abi.intRetLoc] ?: st.env[abi.fpRetLoc] ?: continue
                                if (exprReadsLoad(rv)) consumerTypes.add(retSelf)
                            }
                        }
                    }
                }
                if (consumerTypes.isNotEmpty()) {
                    val allInstFields = hubs.superChain(depType).flatMap { c ->
                        RuntimeDependencies.fields(binary, c).orEmpty()
                            .filter { (it.access and 0x0008) == 0 && RuntimeDependencyFields.storageWidth(it.descriptor) == l.width }
                            .mapNotNull { f ->
                                RuntimeDependencyFields.descriptorType(f.descriptor)?.let { ft -> Triple(c, f.name, ft) }
                            }
                    }
                    val matchingFields = allInstFields.filter { (_, _, ft) ->
                        ft != "java.lang.Object" &&
                            consumerTypes.all { co -> depFields.isAssignable(co, ft) || depFields.isAssignable(ft, co) }
                    }
                    if (matchingFields.size == 1) {
                        allPureGetters.filter { (_, _, retT) ->
                            retT != "java.lang.Object" &&
                                consumerTypes.all { co -> depFields.isAssignable(co, retT) || depFields.isAssignable(retT, co) }
                        }.singleOrNull()
                    } else null
                } else null
            } else null
            (byStack ?: byCallUse)?.let { (_, mName, retT) ->
                return (if (withText) "$depRef.$mName()" else "") to retT
            }
        }
        val refType = narrowedType ?: type
        val refText = if (refType != type) "((${sourceType(refType)}) ${paren(ref)})" else ref
        if (a.index == null) RuntimeReferenceFields.field(binary, refType, a.offset, l.width)?.let { field ->
            return (if (withText) RuntimeReferenceFields.call(binary, ctorOwner ?: self.owner, field, refText) else "") to field.type
        }
        if (!RuntimeDependencies.contains(binary, refType)) facts.structuralSlots(refType)?.let { slots ->
            if (a.index != null) return null
            val slot = slots.singleOrNull { it.offset == a.offset && it.width == l.width } ?: return null
            return (if (withText) "${paren(refText)}.${slot.getter}()" else "") to slot.type
        }
        if (!type.endsWith("[]")) enumField(refType, a)?.let { (m, t) -> return "${paren(refText)}.$m()" to t }
        if (!type.endsWith("[]")) {
            // The dominating hub test is stronger evidence than an inferred field type.
            fun userFieldAccess(owner: String, recv: String, fieldType: String): Pair<String, String> {
                val recComp = if ((ctorOwner ?: self.owner) != owner) {
                    Records.components(binary, owner)?.firstOrNull { it.offset == a.offset }
                } else null
                val expr = if (recComp != null) "${fieldReceiver(recv, owner, a.offset)}.${recComp.name}()"
                else "${fieldReceiver(recv, owner, a.offset)}.${Enums.of(binary).fieldName(owner, a.offset)}"
                return expr to fieldType
            }
            val exact = narrowedType
            if (exact != null && exact != type)
                return userField(exact, a)?.let { f -> userFieldAccess(exact, "(($exact) $ref)", f) }
            return userField(type, a)?.let { f -> userFieldAccess(type, ref, f) }
        }
        if (a.index == null && a.offset == 4L && l.width == 4) return "$ref.length" to "int"
        val elem = elementType(type)
        val w = elementWidth(elem).toLong()
        if (a.index == null) {
            if (a.offset < 8 || (a.offset - 8) % w != 0L) return null
            return "$ref[${(a.offset - 8) / w}]" to elem
        }
        // 变址是字节偏移(编译器把 下标*宽度+数据区起点 合进了一个值)：下标 = (偏移 - 8) / 宽度
        if (a.scale == 1L && w > 1) {
            if (!withText) return "" to elem
            return "$ref[${byteOffsetIndex(a, w)}]" to elem
        }
        if (a.scale != w) return null
        if (a.offset != 8L) {
            // 数据区起点与下标里的常量合在一起(如 j - 1 的元素：变址 j + 7、偏移 0)：下标 = 变址 + (偏移 - 8) / 宽度
            if ((a.offset - 8) % w != 0L) return null
            val adj = (a.offset - 8) / w
            return (if (withText) "$ref[${render(a.index, "int")} ${if (adj < 0) "-" else "+"} ${kotlin.math.abs(adj)}]" else "") to elem
        }
        return (if (withText) "$ref[${render(a.index, "int")}]" else "") to elem
    }

    /** 按字节偏移寻址的数组下标：(变址 + 常量偏移 - 8) >> log2(元素宽度) */
    private fun byteOffsetIndex(a: Address, w: Long): String {
        val idx = a.index!!
        val it = if (idx.width == 8 && !holdsInt(idx)) "long" else "int"
        val shift = java.lang.Long.numberOfTrailingZeros(w)
        val adjust = a.offset - 8
        val sum = if (adjust == 0L) paren(render(idx, it)) else "(${paren(render(idx, it))} ${if (adjust < 0) "-" else "+"} ${kotlin.math.abs(adjust)}${if (it == "long") "L" else ""})"
        return "(int) ($sum >> $shift)"
    }

    /** 用户类对象的实例字段：接收者类型 + 偏移，类型取跨方法事实(ProgramFacts)；对象头(偏移 0)不是字段 */
    /** 用户枚举对象上 JDK Enum 自己的字段：name、ordinal(按方法读取) */
    private fun enumField(type: String, a: Address): Pair<String, String>? {
        if (a.index != null) return null
        val enums = Enums.of(binary)
        val info = enums.info(enums.declarationOf(type) ?: return null) ?: return null
        return when (a.offset) { info.ordinalOffset -> "ordinal" to "int"; info.nameOffset -> "name" to "java.lang.String"; else -> null }
    }

    private fun userField(type: String, a: Address): String? {
        // 接收者的静态类型可以是 Object 这类 JDK 类型(比如 equals(Object) 里判过 instanceof 之后)
        if (a.index != null || a.offset < 4 || !Signatures.isUserClass(binary, type) && type != "java.lang.Object") return null
        if (RuntimeDependencies.contains(binary, type)) return null
        if (enumField(type, a) != null) return null
        val owner = fieldOwner(type, a.offset) ?: return null
        if (RuntimeDependencies.contains(binary, owner)) return null
        return facts.field(owner, a.offset)?.second
    }

    /**
     * 字段所在的类。接收者的静态类型(我们推断的)可能比编译器知道的精确类型宽，比如接口或抽象类：
     * 取实例大小能容纳这个偏移的全部子类型的公共父类；它比接收者类型窄时，访问要加强制转换。
     */
    private fun fieldOwner(type: String, offset: Long): String? {
        if (Signatures.isUserClass(binary, type) && !RuntimeDependencies.contains(binary, type)) {
            // An enum with constant-specific implementations has an abstract
            // declaration hub. Its actual constants still prove a common
            // instance prefix; field access evidence must not disappear merely
            // because the declaration itself cannot be allocated.
            val size = hubs.instanceSize(type) ?: Enums.of(binary).info(type)?.commonInstanceSize
            if (size != null && size > offset) return type
        }
        // 实例大小能容纳这个偏移还不够(那里也可能是监视器或身份哈希槽)：还要在别处以精确类型访问过这个字段
        val cands = hubs.subtypes(type).filter { (hubs.instanceSize(it.name) ?: 0) > offset && facts.hasField(it.name, offset) }.map { it.name }
        val c = hubs.commonSupertype(cands) ?: return null
        if (hubs.isInterface(c) == true || !Signatures.isUserClass(binary, c) || RuntimeDependencies.contains(binary, c)) return null
        if (!facts.hasField(c, offset)) {
            // Sibling fields at the same offset need not be one inherited
            // field: a leaf's long can overlap a branch's compressed pointer.
            if (cands.map { facts.widthAt(it, offset) }.distinct().let { it.size != 1 || it.single() == null }) return null
            val types = cands.map { facts.field(it, offset)?.second ?: return null }
            if (ProgramFacts.common(binary, types) == null) return null
        }
        return c
    }

    /** 两个引用类型的公共父类型(含接口：一边是另一边的父类型时取那一边) */
    private fun joinRefs(a: String, b: String): String? = when {
        a == b -> a
        hubs.isSubtype(a, b) -> b
        hubs.isSubtype(b, a) -> a
        else -> hubs.commonSupertype(listOf(a, b))
    }

    /** 正在输出或推断类型的语句所在的块：按类型判断收窄对象类型时用 */
    private var currentBlock: Long? = null
    /** Only while rendering moves on a particular control-flow edge. */
    private var currentEdge: Pair<Long, Long>? = null
    private val guardDebugSeen = HashSet<Pair<Long?, Expr>>()

    /**
     * "对象头类型字 == 某个类"的分支：相等那一边的后继(只有这一个前驱)里，这个对象就是那个类；不等那一边里，它不是那个类。
     * 键是后继块与对象的地址表达式(剥掉拷贝)，值是(类名, 是否相等)。
     */
    private fun exactHubComparison(flags: Expr.Flags): Pair<Expr, Long>? {
        HubPointers.comparison(flags)?.let { return it }
        val (obj, k) = hubWord(flags.a)?.let { it to stripAll(flags.b) }
            ?: hubWord(flags.b)?.let { it to stripAll(flags.a) } ?: return null
        return obj to ((((k as? Expr.Const) ?: return null).value and 0xffffffffL) shl 3)
    }

    private fun hubTest(branch: Stmt.Branch): Pair<Expr, String>? {
        val c = stripUse(branch.cond) as? Expr.Cond ?: return null
        val flags = stripUse(c.flags) as? Expr.Flags ?: return null
        if (flags.kind != FlagKind.CMP || c.cc !in setOf(Cc.E, Cc.NE) || branch.taken == branch.fallthrough) return null
        val (obj, offset) = exactHubComparison(flags) ?: return null
        val hub = hubs.hubAt(offset) ?: return null
        return obj to hub.name
    }

    private val typeGuardEdges: Map<Pair<Long, Long>, GuardJoins.Fact> by lazy {
        val edges = HashMap<Pair<Long, Long>, GuardJoins.Fact>()
        for (b in reachable) {
            val block = ssa.blocks.getValue(b)
            val br = block.stmts.lastOrNull() as? Stmt.Branch ?: removedBranches[b]?.takeIf {
                block.succ.size == 1 && block.succ.single() in setOf(it.taken, it.fallthrough)
            } ?: continue
            val c = stripUse(br.cond) as? Expr.Cond ?: continue
            val exact = hubTest(br)
            if (exact == null) {
                val flags = stripUse(c.flags) as? Expr.Flags ?: continue
                // A merged heap-base sentinel cannot equal a real, nonzero hub.
                // Equality therefore proves the decoded arm's class. Without
                // proving the sentinel arm's condition, inequality proves nothing
                // about that object and cannot be rendered as a Java type test.
                val positiveHub = HubPointers.positiveGuard(br)
                val positiveName = positiveHub?.second?.let { hubs.hubAt(it)?.name }
                if (positiveHub != null && positiveName != null) {
                    val equal = positiveHub.third
                    if (equal in block.succ) edges[b to equal] = GuardJoins.Fact(positiveHub.first, positiveName, true)
                    continue
                }
                val (obj, name, isClassAssign) = rangeTypeTest(flags, c.cc) ?: continue
                if (isClassAssign) continue
                // A successful range test proves membership, not an exact hub.
                // Its negative edge must not be treated as excluding just one class.
                val positive = if (c.cc in setOf(Cc.B, Cc.E)) br.taken else br.fallthrough
                if (positive in block.succ) edges[b to positive] = GuardJoins.Fact(obj, name, true)
                continue
            }
            val (obj, name) = exact
            val eq = if (c.cc == Cc.E) br.taken else br.fallthrough
            val ne = if (c.cc == Cc.E) br.fallthrough else br.taken
            if (eq in block.succ) edges[b to eq] = GuardJoins.Fact(obj, name, true)
            if (ne in block.succ) edges[b to ne] = GuardJoins.Fact(obj, name, false)
        }
        edges
    }

    private val nullGuardEdges: Map<Pair<Long, Long>, Map<Expr, Boolean>> by lazy {
        val out = HashMap<Pair<Long, Long>, MutableMap<Expr, Boolean>>()
        fun unwrapSubject(e: Expr): List<Expr> {
            val s = stripAll(e)
            val base = when {
                s is Expr.Binary && s.op == BinOp.SHR && (stripAll(s.b) as? Expr.Const)?.value == 3L -> {
                    val sub = stripAll(s.a)
                    if (sub is Expr.Binary && sub.op == BinOp.SUB && stripAll(sub.b) == Expr.Entry(abi.heapBaseLoc, 8)) sub.a else e
                }
                s is Expr.Binary && s.op == BinOp.SUB && stripAll(s.b) == Expr.Entry(abi.heapBaseLoc, 8) -> s.a
                else -> e
            }
            val keys = ArrayList<Expr>(2)
            keys.add(ReferenceGuards.key(base))
            ReferenceGuards.decodedWord(base)?.let { keys.add(ReferenceGuards.key(it)) }
            return keys.distinct()
        }
        for (b in reachable) {
            val block = ssa.blocks.getValue(b)
            val br = block.stmts.lastOrNull() as? Stmt.Branch ?: removedBranches[b]?.takeIf {
                block.succ.size == 1 && block.succ.single() in setOf(it.taken, it.fallthrough)
            } ?: continue
            if (br.taken == br.fallthrough) continue
            val c = stripUse(br.cond) as? Expr.Cond ?: continue
            if (c.cc !in setOf(Cc.E, Cc.NE)) continue
            val flags = stripUse(c.flags) as? Expr.Flags ?: continue
            val subject = when {
                flags.kind == FlagKind.TEST && flags.a == flags.b && flags.operandWidth >= 4 -> flags.a
                flags.kind == FlagKind.CMP -> {
                    val ra = stripAll(flags.a); val rb = stripAll(flags.b)
                    val r14 = Expr.Entry(abi.heapBaseLoc, 8)
                    when {
                        ra == r14 -> flags.b
                        rb == r14 -> flags.a
                        (ra as? Expr.Const)?.value == 0L && flags.operandWidth >= 4 -> flags.b
                        (rb as? Expr.Const)?.value == 0L && flags.operandWidth >= 4 -> flags.a
                        else -> null
                    }
                }
                else -> null
            } ?: continue
            val keys = unwrapSubject(subject)
            val eq = if (c.cc == Cc.E) br.taken else br.fallthrough
            val ne = if (c.cc == Cc.E) br.fallthrough else br.taken
            if (eq in block.succ) {
                val map = out.getOrPut(b to eq) { LinkedHashMap() }
                for (k in keys) map[k] = true
            }
            if (ne in block.succ) {
                val map = out.getOrPut(b to ne) { LinkedHashMap() }
                for (k in keys) map[k] = false
            }
        }
        out
    }

    private val typeGuardMaps: Pair<Map<Pair<Long, Expr>, Pair<Set<String>, Boolean>>, Map<Pair<Long, Expr>, Set<String>>> by lazy {
        val out = HashMap<Pair<Long, Expr>, Pair<Set<String>, Boolean>>()
        val edges = typeGuardEdges
        val nullEdges = nullGuardEdges
        for (b in reachable) {
            val block = ssa.blocks.getValue(b)
            val incoming = block.pred.mapNotNull { pred -> edges[pred to b]?.let { pred to it } }.toMap()
            GuardJoins.merge(block.pred, block.phis, incoming, ReferenceGuards::key).forEach { (value, guard) ->
                out[b to value] = setOf(guard.first) to guard.second
            }
            GuardJoins.alternatives(block.pred, block.phis, incoming, ReferenceGuards::key).forEach { (value, types) ->
                out[b to value] = types to true
            }
        }
        facts.samArgTypes(self.owner, self.name)?.let { samTypes ->
            val paramLocs = self.locations(abi.defaultStackParamBase, abi).drop(if (self.isStatic) 0 else 1).map { it.first }
            paramLocs.zip(samTypes).forEach { (loc, t) ->
                if (t !in setOf("java.lang.Object", "?", "void") && t !in ProgramFacts.PRIMITIVE) {
                    val key = ReferenceGuards.key(Expr.Entry(loc, 8))
                    out[ssa.entry to key] = setOf(t) to true
                }
            }
        }
        // A catch/type-check arm can do work before reaching a shared tail.
        // Its final edge need not itself contain the original hub test.
        // Carry only bounds proved on every predecessor; a missing arm blocks
        // propagation. Adding facts (never guessing absent ones) reaches a fixed point.
        val positive = HashMap<Long, MutableMap<Expr, Set<String>>>()
        val nullablePositive = HashMap<Long, MutableMap<Expr, Set<String>>>()
        for ((key, bound) in out) if (bound.second) {
            positive.getOrPut(key.first) { LinkedHashMap() }[key.second] = bound.first
            nullablePositive.getOrPut(key.first) { LinkedHashMap() }[key.second] = bound.first
        }
        fun domBounds(sourceMap: Map<Long, Map<Expr, Set<String>>>, pred: Long): Map<Expr, Set<String>> {
            val known = LinkedHashMap<Expr, Set<String>>()
            val seen = HashSet<Long>()
            var at = pred
            while (seen.add(at)) {
                for ((value, types) in sourceMap[at].orEmpty()) known.putIfAbsent(value, types)
                at = ssa.blocks[at]?.idom ?: break
            }
            return known
        }
        fun predIsNull(pred: Long, join: Long, valueKey: Expr): Boolean {
            if (nullEdges[pred to join]?.get(valueKey) == true) return true
            val seen = HashSet<Long>()
            var at = pred
            while (seen.add(at)) {
                val blk = ssa.blocks[at] ?: break
                val sp = blk.pred.singleOrNull() ?: break
                val ne = nullEdges[sp to at]?.get(valueKey)
                if (ne != null) return ne
                at = sp
            }
            return false
        }
        fun isNullConstExpr(e: Expr): Boolean {
            val s = stripAll(e)
            return ReferenceGuards.key(s) == Expr.Entry(abi.heapBaseLoc, 8) || (s as? Expr.Const)?.value == 0L
        }
        var changed: Boolean
        do {
            changed = false
            for (b in reachable) {
                val block = ssa.blocks.getValue(b)
                if (block.pred.size == 1) {
                    val pred = block.pred.single()
                    val nonNullHere = nullEdges[pred to b]?.filterValues { !it }?.keys.orEmpty()
                    if (nonNullHere.isNotEmpty()) {
                        val np = domBounds(nullablePositive, pred)
                        for (v in nonNullHere) {
                            val types = np[v] ?: continue
                            if (b to v !in out) {
                                out[b to v] = types to true
                                positive.getOrPut(b) { LinkedHashMap() }[v] = types
                                nullablePositive.getOrPut(b) { LinkedHashMap() }[v] = types
                                changed = true
                            }
                        }
                    }
                    continue
                }
                if (block.pred.size < 2) continue
                fun incomingBounds(sourceMap: Map<Long, Map<Expr, Set<String>>>): Map<Long, Map<Expr, Set<String>>> =
                    block.pred.associateWith { pred ->
                        val base = domBounds(sourceMap, pred)
                        val edgeFact = edges[pred to b]?.takeIf { it.equal } ?: return@associateWith base
                        val edgeKey = ReferenceGuards.key(edgeFact.value)
                        val existing = base[edgeKey]
                        val updated = if (existing == null || existing.none { hubs.isSubtype(it, edgeFact.type) }) {
                            setOf(edgeFact.type)
                        } else {
                            existing.filterTo(LinkedHashSet()) { hubs.isSubtype(it, edgeFact.type) }
                        }
                        base + (edgeKey to updated)
                    }
                val incoming = incomingBounds(positive)
                for ((value, types) in GuardJoins.positiveBounds(block.pred, block.phis, incoming, ReferenceGuards::key)) {
                    if (b to value !in out) {
                        out[b to value] = types to true
                        positive.getOrPut(b) { LinkedHashMap() }[value] = types
                        nullablePositive.getOrPut(b) { LinkedHashMap() }[value] = types
                        changed = true
                    }
                }
                val incomingNullable = incomingBounds(nullablePositive)
                for ((value, types) in GuardJoins.nullablePositiveBounds(
                    block.pred, block.phis, incomingNullable,
                    { pred, vk -> predIsNull(pred, b, vk) }, ::isNullConstExpr, ReferenceGuards::key
                )) {
                    val npMap = nullablePositive.getOrPut(b) { LinkedHashMap() }
                    if (npMap[value] != types) {
                        npMap[value] = types
                        changed = true
                    }
                    if (b to value !in out && block.pred.all { pred -> nullEdges[pred to b]?.get(value) == false }) {
                        out[b to value] = types to true
                        positive.getOrPut(b) { LinkedHashMap() }[value] = types
                        changed = true
                    }
                }
            }
        } while (changed)
        val nullableOut = HashMap<Pair<Long, Expr>, Set<String>>()
        for ((blk, map) in nullablePositive) for ((value, types) in map) nullableOut[blk to value] = types
        out to nullableOut
    }
    private val typeGuards: Map<Pair<Long, Expr>, Pair<Set<String>, Boolean>> get() = typeGuardMaps.first
    private val nullableTypeGuards: Map<Pair<Long, Expr>, Set<String>> get() = typeGuardMaps.second

    /** Proved `{null} U types` bound along the dominator chain (valid for nullable reference slots/stores). */
    private fun nullableGuardedType(base: Expr, static: String): String? {
        if (!ReferenceGuards.uniqueLoads(base, guardLoadCounts)) return null
        val key = ReferenceGuards.key(base)
        var b = currentBlock ?: return null
        var n = 0
        while (n++ < 10000) {
            nullableTypeGuards[b to key]?.let { names ->
                val common = names.takeIf { it.isNotEmpty() }?.let { hubs.commonSupertype(it.toList()) }
                if (common != null && hubs.isSubtype(common, static)) return common
            }
            val up = ssa.blocks[b]?.idom ?: break
            if (up == b) break
            b = up
        }
        return null
    }

    private val concreteSubtypes = HashMap<String, List<String>>()

    /**
     * 对象在当前块里的确切类：沿支配链往上找类型判断。判定相等就是那个类；否则从静态类型的全部可实例化子类型
     * (镜像是封闭的，子类型都在)里去掉已排除的类，剩一个就是它；原本就只有一个实现类也成立。
     */
    private fun guardedType(base: Expr, static: String): String? {
        val key = ReferenceGuards.key(base)
        val debug = System.getenv("NIA_GUARD_DEBUG") == "1" && guardDebugSeen.add(currentBlock to key)
        val pathGuards = if (debug) ArrayList<String>() else null
        fun result(type: String?): String? {
            if (debug) io.vlinx.logging.Logger.INFO("guard ${self.owner}.${self.name} block=${currentBlock?.toString(16)} static=$static base=${deep(key)} result=$type path=$pathGuards")
            return type
        }
        var b = currentBlock ?: return result(null)
        val excluded = HashSet<String>()
        var possible: Set<String>? = null
        var n = 0
        while (n++ < 10000) {
            if (debug) typeGuards.filterKeys { it.first == b }.forEach { (k, v) ->
                if (pathGuards!!.size < 16) pathGuards.add("${b.toString(16)}:${deep(k.second)}=$v")
            }
            typeGuards[b to key]?.let { (names, eq) ->
                // A positive exact hub test proves the receiver class on this
                // edge, including when an earlier test makes the path dead.
                // Subtracting that earlier exclusion would erase valid local
                // evidence and leave a field access in dead code untyped.
                if (eq && names.size == 1) return result(names.single())
                if (eq) possible = possible?.intersect(names) ?: names else excluded.addAll(names)
            }
            val up = ssa.blocks[b]?.idom ?: break
            if (up == b) break
            b = up
        }
        possible?.let { return result((it - excluded).takeIf { names -> names.isNotEmpty() }?.let { names -> hubs.commonSupertype(names.toList()) }) }
        // A closed image can have only one instantiable implementation even
        // without a preceding exclusion. That hub proves the receiver layout;
        // requiring an already known field here would make discovery circular.
        val candidates = concreteSubtypes.getOrPut(static) {
            hubs.subtypes(static).map { it.name }.filter { hubs.instanceSize(it) != null }
        }
        val remaining = candidates.filter { it !in excluded }
        if (candidates.isNotEmpty() && remaining.isEmpty()) {
            // A catch dispatcher can retain an impossible rethrow edge after all
            // incoming objects were resolved to explicit allocations or factory throws. That
            // negative edge does not invalidate their independently known classes.
            // Provisional parameter/field types still fail on contradictory guards.
            val exact = ReferenceOrigins.exactTypes(base) { e -> ReferenceOrigins.allocationType(e, calls::get) }
            if (exact != null && exact.all { it in excluded && hubs.isSubtype(it, static) })
                return result(hubs.commonSupertype(exact.toList()))
            throw Unsupported("hub tests exclude provisional receiver type $static")
        }
        return result(remaining.singleOrNull())
    }

    private fun externalSingleton(cls: String, heapOffset: Long = -1L): String {
        val desc = "L${cls.replace('.', '/')};"
        val selfStaticFields = RuntimeDependencies.fields(binary, cls).orEmpty()
            .filter { (it.access and 0x0019) == 0x0019 && it.descriptor == desc }
        selfStaticFields.singleOrNull()?.let { field ->
            return "${sourceType(cls)}.${field.name}"
        }
        // Unique non-public static final singleton of type `cls` exposed via a unique public static 0-arg getter
        // (`getstatic cls.F; areturn`, e.g. `org.springframework.data.domain.Sort.unsorted()`).
        if (selfStaticFields.isEmpty()) {
            val privStatic = RuntimeDependencies.fields(binary, cls).orEmpty()
                .filter { (it.access and 0x0018) == 0x0018 && it.descriptor == desc }
                .singleOrNull()
            if (privStatic != null) {
                val getter = RuntimeDependencies.methods(binary, cls).orEmpty().singleOrNull { m ->
                    (m.access and 0x0009) == 0x0009 && m.descriptor == "()$desc" && !m.hasExceptionHandlers &&
                        m.instructions.size == 2 && m.instructions[0].opcode == 178 &&
                        m.instructions[0].member?.let { it.owner == cls && it.name == privStatic.name && it.descriptor == desc } == true &&
                        m.instructions[1].opcode == 176
                }
                if (getter != null) return "${sourceType(cls)}.${getter.name}()"
            }
        }
        // Bytecode-proved multi-constant static final singleton (e.g. `Status.UP`, `Status.DOWN`):
        // match `cls.<clinit>` `new C; dup; ldc "<str>"; invokespecial C.<init>(String); putstatic C.<FIELD>`
        // against the actual String field values in the image heap object at `heapOffset`.
        if (heapOffset > 0L && selfStaticFields.size >= 2) {
            val fieldNames = selfStaticFields.mapTo(HashSet()) { it.name }
            val clinit = RuntimeDependencies.methods(binary, cls).orEmpty()
                .firstOrNull { it.name == "<clinit>" && it.descriptor == "()V" }
            val instSize = hubs.instanceSize(cls)
            val instFields = RuntimeDependencies.fields(binary, cls).orEmpty()
                .filter { (it.access and 0x0008) == 0 }
            if (clinit != null && instSize != null && instFields.isNotEmpty() && instFields.all { it.descriptor == "Ljava/lang/String;" }) {
                val ins = clinit.instructions
                val byStr = HashMap<String, MutableSet<String>>()
                for (i in 0..ins.size - 5) {
                    val sConst = ins[i + 2].literal
                    if (ins[i].opcode == 187 && ins[i + 1].opcode == 89 &&
                        ins[i + 2].opcode in setOf(18, 19) && sConst != null &&
                        ins[i + 3].opcode == 183 && ins[i + 3].member?.let {
                            it.owner == cls && it.name == "<init>" && it.descriptor == "(Ljava/lang/String;)V"
                        } == true &&
                        ins[i + 4].opcode == 179 && ins[i + 4].member?.let {
                            it.owner == cls && it.name in fieldNames
                        } == true
                    ) {
                        byStr.getOrPut(sConst) { LinkedHashSet() }.add(ins[i + 4].member!!.name)
                    }
                }
                if (byStr.isNotEmpty()) {
                    // Read String slots from image heap object at `heapOffset` (4-byte aligned offsets >= 4).
                    val heapStrings = ArrayList<String>()
                    var off = 4L
                    while (off + 4L <= instSize) {
                        try {
                            val b = binary.readHeapBytes(heapOffset + off, 4)
                            var v = 0L
                            for (k in 0..3) v = v or ((b[k].toLong() and 0xffL) shl (8 * k))
                            val target = (v and 0xFFFF_FFFFL) shl 3
                            if (target > 0L && binary.heapObjectClassName(target) == "java.lang.String") {
                                (binary.getInstanceFromHeap(target)?.value as? StringInstanceInfo)?.value?.let(heapStrings::add)
                            }
                        } catch (_: Throwable) {}
                        off += 4L
                    }
                    val nonEmpty = heapStrings.filter { it.isNotEmpty() }.distinct()
                    if (nonEmpty.size == 1 && heapStrings.size == instFields.size) {
                        byStr[nonEmpty.single()]?.singleOrNull()?.let { fName ->
                            return "${sourceType(cls)}.$fName"
                        }
                    }
                }
            }
        }
        // Bytecode-proved anonymous singleton assigned to an enclosing public static final field in <clinit>
        // (e.g. `io.micrometer.core.instrument.Clock$1` -> `Clock.SYSTEM`).
        if ('$' in cls) {
            val outer = cls.substringBeforeLast('$')
            val clinit = RuntimeDependencies.methods(binary, outer).orEmpty()
                .firstOrNull { it.name == "<clinit>" && it.descriptor == "()V" }
            val outerFields = RuntimeDependencies.fields(binary, outer).orEmpty()
                .filter { (it.access and 0x0019) == 0x0019 }
                .associateBy { it.name }
            if (clinit != null && outerFields.isNotEmpty()) {
                val ins = clinit.instructions
                val matched = LinkedHashSet<String>()
                for (i in 0..ins.size - 4) {
                    if (ins[i].opcode == 187 && ins[i + 1].opcode == 89 &&
                        ins[i + 2].opcode == 183 && ins[i + 2].member?.let {
                            it.owner == cls && it.name == "<init>" && it.descriptor == "()V"
                        } == true &&
                        ins[i + 3].opcode == 179 && ins[i + 3].member?.let {
                            it.owner == outer && it.name in outerFields
                        } == true
                    ) {
                        matched.add(ins[i + 3].member!!.name)
                    }
                }
                matched.singleOrNull()?.let { fName ->
                    return "${sourceType(outer)}.$fName"
                }
            }
        }
        // Bytecode-proved multi-singleton wrapper class with private static final fields
        // exposed via public static no-arg getters (e.g. `SingleResultAuthorizationManager.permitAll()` / `denyAll()`),
        // differentiated by a boolean field either directly on `cls` or inside a 1-field nested wrapper object
        // initialized in `cls.<clinit>` with `iconst_0` / `iconst_1`.
        if (heapOffset > 0L) {
            val clinit = RuntimeDependencies.methods(binary, cls).orEmpty()
                .firstOrNull { it.name == "<clinit>" && it.descriptor == "()V" }
            val staticGetters = RuntimeDependencies.methods(binary, cls).orEmpty().mapNotNull { m ->
                if ((m.access and 0x0009) != 0x0009 || (m.access and 0x0400) != 0) return@mapNotNull null
                val (ps, rt) = RuntimeDependencyFields.parseMethodDescriptor(m.descriptor) ?: return@mapNotNull null
                if (ps.isNotEmpty() || rt != cls) return@mapNotNull null
                val ins = m.instructions
                if (ins.size == 2 && ins[0].opcode == 178 && ins[0].member?.owner == cls && ins[1].opcode == 176) {
                    ins[0].member!!.name to m.name
                } else null
            }.toMap()
            if (clinit != null && staticGetters.size >= 2) {
                val ins = clinit.instructions
                val boolByField = HashMap<Boolean, MutableSet<Pair<String, String>>>() // bool -> (innerCls, getterName)
                for (i in 0..ins.size - 8) {
                    // Pattern: new C; dup; new D; dup; iconst_0/1; invokespecial D.<init>(Z)V; invokespecial C.<init>(...)V; putstatic C.F
                    if (ins[i].opcode == 187 && ins[i + 1].opcode == 89 &&
                        ins[i + 2].opcode == 187 && ins[i + 3].opcode == 89 &&
                        ins[i + 4].opcode in setOf(3, 4) &&
                        ins[i + 5].opcode == 183 && ins[i + 5].member?.let { it.name == "<init>" && it.descriptor == "(Z)V" } == true &&
                        ins[i + 6].opcode == 183 && ins[i + 6].member?.let { it.owner == cls && it.name == "<init>" } == true &&
                        ins[i + 7].opcode == 179 && ins[i + 7].member?.owner == cls
                    ) {
                        val getterName = staticGetters[ins[i + 7].member!!.name] ?: continue
                        val innerCls = ins[i + 5].member!!.owner
                        boolByField.getOrPut(ins[i + 4].opcode == 4) { LinkedHashSet() }.add(innerCls to getterName)
                    }
                }
                val innerClasses = boolByField.values.flatten().map { it.first }.distinct()
                val innerCls = innerClasses.singleOrNull()
                val clsSize = hubs.instanceSize(cls)
                val innerSize = innerCls?.let { hubs.instanceSize(it) }
                val innerFields = innerCls?.let { RuntimeDependencies.fields(binary, it).orEmpty().filter { f -> (f.access and 0x0008) == 0 } }
                if (innerCls != null && clsSize != null && innerSize != null && innerFields?.singleOrNull()?.descriptor == "Z") {
                    val innerOffsets = ArrayList<Long>()
                    var off = 4L
                    while (off + 4L <= clsSize) {
                        try {
                            val b = binary.readHeapBytes(heapOffset + off, 4)
                            var v = 0L
                            for (k in 0..3) v = v or ((b[k].toLong() and 0xffL) shl (8 * k))
                            val target = (v and 0xFFFF_FFFFL) shl 3
                            if (target > 0L && binary.heapObjectClassName(target) == innerCls) innerOffsets.add(target)
                        } catch (_: Throwable) {}
                        off += 4L
                    }
                    val innerObj = innerOffsets.singleOrNull()
                    if (innerObj != null && (innerSize == 8 || innerSize == 16)) {
                        val soleField = innerFields.single()
                        val bOff = RuntimeDependencyFields.of(binary).offsetOf(innerCls, soleField.name) ?: 4L
                        val bVal = try { binary.readHeapBytes(innerObj + bOff, 1)[0].toInt() } catch (_: Throwable) { -1 }
                        if (bVal == 0 || bVal == 1) {
                            boolByField[bVal == 1]?.singleOrNull()?.second?.let { gName ->
                                return "${sourceType(cls)}.$gName()"
                            }
                        }
                    }
                }
            }
        }
        statelessSingletonFactory(cls)?.let { return it.first }
        val hasPublicNoArg = RuntimeDependencies.methods(binary, cls).orEmpty()
            .any { it.name == "<init>" && it.descriptor == "()V" && (it.access and 0x0001) != 0 }
        if (hasPublicNoArg) return "new ${sourceType(cls)}()"
        throw Unsupported("external singleton $cls")
    }

    /**
     * Bytecode-proved public static 0-arg factory for stateless `--runtime-classpath` singleton subclasses
     * (e.g. `MonoEmpty` -> `Mono.empty()`, `MonoNever` -> `Mono.never()`, `FluxEmpty` -> `Flux.empty()`).
     */
    private fun statelessSingletonFactory(cls: String): Pair<String, String>? {
        if (!RuntimeDependencies.contains(binary, cls)) return null
        val ownFields = RuntimeDependencies.fields(binary, cls)?.filter { (it.access and 8) == 0 } ?: return null
        if (ownFields.isNotEmpty()) return null
        val supertypes = LinkedHashSet<String>()
        supertypes.addAll(hubs.superChain(cls).drop(1))
        supertypes.addAll(hubs.interfacesOf(cls))
        val matches = ArrayList<Pair<String, String>>()
        for (sup in supertypes) {
            if (sup == "java.lang.Object" || !RuntimeDependencies.contains(binary, sup)) continue
            val supDesc = "()L${sup.replace('.', '/')};"
            for (m in RuntimeDependencies.methods(binary, sup).orEmpty()) {
                if ((m.access and 0x0009) != 0x0009 || m.descriptor != supDesc) continue
                val ins = m.instructions
                if (ins.isEmpty() || ins.last().opcode != 176) continue
                val ok = when {
                    ins.size == 2 && ins[0].opcode == 184 && ins[0].member?.owner == cls -> {
                        val target = ins[0].member!!
                        RuntimeDependencies.methods(binary, cls).orEmpty().any { cm ->
                            cm.name == target.name && cm.descriptor == target.descriptor && (cm.access and 0x0008) != 0 &&
                                cm.instructions.let { ci ->
                                    (ci.size == 2 && ci[0].opcode == 178 && ci[0].member?.owner == cls && ci[1].opcode == 176) ||
                                        (ci.size == 3 && ci[0].opcode == 178 && ci[0].member?.owner == cls && ci[1].opcode == 192 && ci[2].opcode == 176)
                                }
                        }
                    }
                    ins.size == 2 && ins[0].opcode == 178 && ins[0].member?.owner == cls -> true
                    ins.size == 3 && ins[0].opcode == 178 && ins[0].member?.owner == cls && ins[1].opcode == 192 -> true
                    else -> false
                }
                if (ok) matches.add("${sourceType(sup)}.${m.name}()" to sup)
            }
        }
        return matches.distinct().singleOrNull()
    }

    /** 字段访问的接收者文本：需要时先强制转换成字段所在的类 */
    private fun fieldReceiver(ref: String, type: String, offset: Long): String {
        val owner = fieldOwner(type, offset) ?: return paren(ref)
        facts.recordFieldAccess(owner, offset, ctorOwner ?: self.owner)
        return if (owner == type) paren(ref) else "((${sourceType(owner)}) $ref)"
    }

    private fun loadType(l: Expr.Load): String? = elementOrField(l, false)?.second?.let { if (isRef(it)) "compressed" else it }

    // ---------------------------------------------------------------- 表达式

    private fun quote(s: String) = buildString {
        append('"')
        for (c in s) when (c) {
            '"' -> append("\\\""); '\\' -> append("\\\\"); '\n' -> append("\\n"); '\r' -> append("\\r"); '\t' -> append("\\t")
            else -> if (c.code < 0x20 || c.code > 0x7e) append("\\u%04x".format(c.code)) else append(c)
        }
        append('"')
    }

    /** want: "int" / "long" / "boolean" / 引用类型 / "char" 等 */
    fun render(e: Expr, want: String): String {
        // Scalar floating consumers interpret copied constants as bits, just
        // like literal constants; a stack spill does not introduce an i2f cast.
        if (want in FLOATS && e.width == floatWidth(want))
            ConstantCopies.resolve(e)?.let { return floatLiteral(it.value, want) }
        val resolvedE: Expr = run {
            var c: Expr = e
            val seenU = HashSet<SsaValue>()
            while (c is Expr.Use && c.value !in names && c.value.def is Expr.Use && seenU.add(c.value)) {
                c = c.value.def!!
            }
            c
        }
        if (resolvedE is Expr.Use && resolvedE.value in names) return guardedConversion(names.getValue(resolvedE.value), types.getValue(resolvedE.value), want, resolvedE, resolvedE.value.def)
        if (resolvedE is Expr.Use && resolvedE.value.def == null && resolvedE.value.isPhi) {
            val sole = resolvedE.value.phiInputs?.values?.map { stripAll(it) }?.filterNot { it is Expr.Use && it.value === resolvedE.value }?.distinct()?.singleOrNull()
            if (sole != null) return render(sole, want)
        }
        val x = if (resolvedE is Expr.Use) resolvedE.value.def ?: throw Unsupported("phi without name") else resolvedE
        if (isRef(want) && want != "char") refOf(x)?.let { return guardedConversion(it.first, it.second, want, x, null) }
        // 压缩引用的中间值当引用用：就是被压缩的那个引用
        if (isRef(want) && want != "char") decompressed(x)?.let { r -> refOf(r)?.let { (text, type) ->
            return guardedConversion(text, type, want, r, null)
        } }
        // 两个引用之间的条件选择(cmov)，如内联的 String.valueOf(boolean)
        if (isRef(want) && want != "char" && x is Expr.Select && refOf(x.yes) != null && refOf(x.no) != null)
            return "(${cond(x.cond)} ? ${render(x.yes, want)} : ${render(x.no, want)})"
        // 压缩引用常量当引用用(见 compressedGroupType)：镜像堆里的那个对象
        if (isRef(want) && want != "char" && x is Expr.Const && x.width <= 4 + 4) {
            val k = x.value and 0xffffffffL
            if (k == 0L) return "null"
            refOf(Expr.Binary(BinOp.ADD, Expr.Entry(abi.heapBaseLoc, 8), Expr.Const(k * 8, 8), 8))?.let { return convert(it.first, it.second, want, null) }
        }
        return when (x) {
            is Expr.Const -> if (want in FLOATS && x.width >= 4) floatLiteral(x.value, want) else literal(x.value, want, x.width)
            is Expr.Float -> renderFloat(x, want)
            is Expr.Caught -> caught(x, want).let { (text, t) -> convert(text, t, want, null) }
            is Expr.Use -> render(x, want)
            // 堆基址本身当引用用：解码后的 null
            is Expr.Entry -> if (x.loc == abi.heapBaseLoc && isRef(want)) "null" else params[x.loc]?.let { (n, t) -> convert(parameterName(n), t, want, null) } ?: throw Unsupported("entry ${x.loc}")
            is Expr.Trunc -> when {
                // 压缩引用变量的低 32 位：就是这个压缩引用本身(比如溢出到栈槽)
                compressedRef(x) != null -> render(x.a, want)
                // 压缩引用组(见 compressedGroupType)里的值、压缩引用常量：引用语境下低 32 位就是它本身
                x.width == 4 && isRef(want) && want != "char" && (copySource(x)?.let(::compressedGroupType) != null || stripAll(x.a) is Expr.Const) -> render(x.a, want)
                // 浮点值的低位：就是它本身
                exprType(x.a, HashSet()).let { t -> t in FLOATS && floatWidth(t) == x.width } -> render(x.a, want)
                want in FLOATS && x.width == floatWidth(want) && x.a.width == 16 -> render(x.a, want)
                x.width == 4 -> convert(render(x.a, if (x.a.width == 8 && holdsInt(x.a)) "int" else "long"), if (x.a.width == 8 && holdsInt(x.a)) "int" else "long", want, null)
                // 截到 1/2 字节：使用方要的是 char/byte/short/boolean 之一，按它的转换写
                want in setOf("char", "byte", "short") -> "(($want) ${paren(render(x.a, if (x.a.width == 8 && !holdsInt(x.a)) "long" else "int"))})"
                want == "boolean" -> "(${paren(render(x.a, "int"))} & ${if (x.width == 1) "0xff" else "0xffff"}) != 0".let { "($it)" }
                // A bare low-byte/word value (for example CL as a shift count)
                // is a bit pattern. Sign extension requires a separate Expr.Ext.
                x.width in 1..2 && want in setOf("int", "long") ->
                    convert("(${paren(render(x.a, "int"))} & ${if (x.width == 1) "0xff" else "0xffff"})", "int", want, null)
                else -> throw Unsupported("bare narrow truncation to $want")
            }
            is Expr.Ext -> ext(x, want)
            is Expr.Binary -> binary(x, want)
            is Expr.Unary -> {
                val t = intType(x.width)
                if (x.op == UnOp.CLZ) {
                    if (x.width !in setOf(4, 8)) throw Unsupported("leading-zero operand width ${x.width}")
                    // Scalar instruction lowering, not an inferred inlined API region.
                    convert("java.lang.${if (x.width == 8) "Long" else "Integer"}.numberOfLeadingZeros(${render(x.a, t)})", "int", want, null)
                } else convert("(${x.op.symbol}${paren(render(x.a, t))})", t, want, null)
            }
            is Expr.Select -> {
                if (want == "boolean") {
                    val y = (stripAll(x.yes) as? Expr.Const)?.value
                    val n = (stripAll(x.no) as? Expr.Const)?.value
                    if (y == 1L && n == 0L) return cond(x.cond)
                    if (y == 0L && n == 1L) return "!(${cond(x.cond)})"
                }
                val t = if (want in FLOATS) want else if (want == "long") "long" else "int"
                convert("(${cond(x.cond)} ? ${render(x.yes, t)} : ${render(x.no, t)})", t, want, null)
            }
            is Expr.BoolToInt -> if (want == "boolean") cond(x.cond) else convert("(${cond(x.cond)} ? 1 : 0)", "int", want, null)
            is Expr.CallResult -> {
                val holder = names.keys.firstOrNull { v ->
                    (v.def as? Expr.CallResult)?.let { it.call === x.call && it.loc == x.loc } == true
                }
                if (holder != null) render(Expr.Use(holder), want)
                else throw Unsupported("inline call result $x want $want call=${calls.entries.firstOrNull { it.key === x.call }?.value}")
            }
            is Expr.Load -> if (want in FLOATS && stripAll(x.address) is Expr.Const) floatConstant(x, want) else elementOrField(x)?.let { (text, t) -> convert(text, t, want, null) }
                ?: integerConstant(x, want)
                ?: integerCacheIndex(x)?.let { i -> convert("Integer.valueOf(${render(i, "int")})", "java.lang.Integer", want, null) }
                ?: stringCoder(x)?.let { s -> convert("(${paren(s)}.chars().allMatch(__nio_c -> __nio_c <= 0xff) ? 0 : 1)", "int", want, null) }
                ?: throw Unsupported("load ${x.address}")
            is Expr.Insert -> if (x.width == 16 && want in FLOATS && scalarZeroBits(x.b))
                convert(floatLiteral(0, floatType(x.b.width)), floatType(x.b.width), want, null) else render(x.b, want)
            else -> throw Unsupported("render $x")
        }
    }

    private fun guardedConversion(text: String, from: String, want: String, value: Expr, definition: Expr?): String {
        if (isRef(from) && isRef(want) && !hubs.isSubtype(from, want)) {
            val reference = decompressed(value) ?: ReferenceGuards.decodedWord(value) ?: value
            if (!ReferenceGuards.uniqueLoads(reference, guardLoadCounts)) return convert(text, from, want, definition)
            val proven = currentEdge?.let { (predecessor, successor) ->
                ReferenceGuards.inputType(reference, predecessor, successor, typeGuardEdges, guardLoadCounts)
            } ?: guardedType(reference, from)
            if (proven != null && hubs.isSubtype(proven, want)) return "((${sourceType(want)}) ${paren(text)})"
        }
        return convert(text, from, want, definition)
    }

    /** 64 位寄存器里放的是 int(由 32 位写入零扩展得到) */
    private fun holdsInt(e: Expr): Boolean {
        val x = stripUse(e)
        // byte/short/char/boolean 参数在寄存器里已扩展成 32 位 int
        val intLike = setOf("int", "char", "short", "byte", "boolean")
        if (e is Expr.Use && e.value in names) return types[e.value] in intLike
        return x is Expr.Ext && !x.signed && x.a.width == 4 || x is Expr.Entry && params[x.loc]?.second in intLike || x is Expr.Const && (x.width <= 4 || x.value in 0L..0xffffffffL) ||
            x is Expr.CallResult && exprType(x, HashSet()) == "int" || x is Expr.Select && holdsInt(x.yes) && holdsInt(x.no)
    }

    private fun literal(v: Long, want: String, width: Int): String = when (want) {
        "long" -> "${v}L"
        "boolean" -> if (v != 0L) "true" else "false"
        "char" -> "(char) ${v.toInt()}"
        else -> SsaBuilder.truncate(v, if (want == "byte") 1 else 4).toString().let { if (it.startsWith("-")) "($it)" else it }
    }

    private fun ext(x: Expr.Ext, want: String): String {
        val from = x.a.width
        return when {
            x.width == 16 && !x.signed && from in setOf(4, 8) ->
                if (want in FLOATS && scalarZeroBits(x.a)) convert(floatLiteral(0, floatType(from)), floatType(from), want, null)
                else render(x.a, want)
            from == 4 && !x.signed -> if (want == "long") "(${paren(render(x.a, "int"))} & 0xffffffffL)" else render(x.a, want)
            from == 4 && x.signed -> convert("((long) ${paren(render(x.a, "int"))})", "long", want, null)
            from == 1 || from == 2 -> {
                val inner = stripUse(x.a)
                var source = if (inner is Expr.Trunc) inner.a else x.a
                // 低位部分写入(sete dil)后取低位：就是写入的那部分
                (stripUse(source) as? Expr.Insert)?.takeIf { it.b.width == from }?.let { source = it.b }
                val s = render(source, if (source.width == 8 && !holdsInt(source)) "long" else "int")
                // 扩展的目标宽度决定结果类型：扩到 64 位是 long，符号位要一直扩到 64 位
                val target = if (x.width == 8) "long" else "int"
                val text = when {
                    from == 1 && x.signed -> "(($target) (byte) ${paren(s)})"
                    from == 2 && x.signed -> "(($target) (short) ${paren(s)})"
                    from == 2 -> "(($target) (char) ${paren(s)})"
                    else -> "(${paren(s)} & ${if (target == "long") "0xffL" else "0xff"})"
                }
                if (target == "long" && want == "int") "((int) $text)" else convert(text, target, want, null)
            }
            else -> throw Unsupported("extension $x")
        }
    }

    private fun binary(x: Expr.Binary, want: String): String {
        if (isRef(want)) decompressed(x)?.let { return compressedValue(x, want) }
        if (x.op in setOf(BinOp.SHR, BinOp.SAR)) {
            val length = stringValueLengthField(x.a)
            val coder = stringCoderField(x.b)
            // A saved copy may have its own Java local name. The value and
            // coder must belong to the same SSA reference, not the same text.
            if (length != null && coder != null && (length.second == coder.second ||
                    ReferenceOrigins.sameCopiedValue(length.first, coder.first)))
                return convert("${paren(length.second)}.length()", "int", want, null)
        }
        val lowBits = x.op in setOf(BinOp.ADD, BinOp.SUB, BinOp.MUL, BinOp.AND, BinOp.OR, BinOp.XOR, BinOp.SHL)
        // 结果只需要低 32 位时，低位只取决于操作数低位的运算直接按 int 算
        val t = if (x.width == 8 && !(want == "int" && lowBits)) "long" else "int"
        val a = render(x.a, t); val b = render(x.b, if (x.op in setOf(BinOp.SHL, BinOp.SHR, BinOp.SAR)) "int" else t)
        val text = when (x.op) {
            BinOp.MULHS -> if (t == "int") "((int) (((long) $a * (long) $b) >> 32))" else "Math.multiplyHigh($a, $b)"
            BinOp.MULHU -> if (t == "int") "((int) ((((long) $a) & 0xffffffffL) * (((long) $b) & 0xffffffffL) >>> 32))" else "Math.unsignedMultiplyHigh($a, $b)"
            BinOp.UDIV -> "${if (t == "int") "Integer" else "Long"}.divideUnsigned($a, $b)"
            BinOp.UREM -> "${if (t == "int") "Integer" else "Long"}.remainderUnsigned($a, $b)"
            else -> "(${paren(a)} ${x.op.symbol} ${paren(b)})"
        }
        return convert(text, t, want, null)
    }

    private fun paren(s: String) = if (s.matches(Regex("[A-Za-z_][A-Za-z0-9_.]*|-?\\d+L?|\\(.*\\)")) && balanced(s)) s else "($s)"

    private fun balanced(s: String): Boolean {
        if (!s.startsWith("(")) return true
        var depth = 0
        for ((i, c) in s.withIndex()) { if (c == '(') depth++; if (c == ')') { depth--; if (depth == 0 && i != s.length - 1) return false } }
        return true
    }

    private fun convert(text: String, from: String, want: String, def: Expr?): String = when {
        from == want || want == "any" -> text
        // 寄存器里的 int 按 64 位读：x86-64 的 32 位写入总是零扩展；符号扩展会显式出现(movsxd)
        // 浮点值当整数用：只可能是 movq/movd 的原样搬位(数值转换都显式经过 cvt)
        from == "double" && want == "long" -> "Double.doubleToRawLongBits(${text})"
        from == "double" && want == "int" -> "((int) Double.doubleToRawLongBits(${text}))"
        from == "float" && want == "int" -> "Float.floatToRawIntBits(${text})"
        from == "float" && want == "long" -> "(Float.floatToRawIntBits(${text}) & 0xffffffffL)"
        from == "double" && want == "float" -> "((float) ${paren(text)})"
        from == "float" && want == "double" -> text
        from in setOf("int", "long", "short", "byte", "char") && want in FLOATS -> text
        from == "int" && want == "long" -> "(${paren(text)} & 0xffffffffL)"
        from == "long" && want == "int" -> "((int) ${paren(text)})"
        want == "boolean" && (from == "int" || from == "long") -> "(${paren(text)} != 0)"
        want == "char" && from == "int" -> "((char) ${paren(text)})"
        (want == "byte" || want == "short") && from == "int" -> "(($want) ${paren(text)})"
        from == "char" && want == "int" -> text
        // 窄整数类型按 int 取值后再加宽，与寄存器里的扩展结果一致(char 零扩展，byte/short 符号扩展)
        from in setOf("char", "byte", "short") && want == "long" -> "((long) ${paren(text)})"
        from in setOf("byte", "short") && want == "int" -> text
        from == "boolean" && (want == "int" || want == "long") -> "(${paren(text)} ? 1${if (want == "long") "L" else ""} : 0${if (want == "long") "L" else ""})"
        // 装箱类型 → 基本类型：显式拆箱(与 javac 的自动拆箱相同)
        from in BOXES && (want == BOXES[from] || want == "int" && BOXES[from] in setOf("int", "short", "byte", "char")) ->
            "${paren(text)}.${BOXES[from]}Value()".let { if (want != BOXES[from]) "(($want) $it)" else it }
        from in BOXES && want == "long" && BOXES[from] == "int" -> "((long) ${paren(text)}.intValue())"
        want == "java.lang.Object" && isRef(from) -> text
        from == "java.lang.Object" && want != "java.lang.Object" && isRef(want) -> "((${sourceType(want)}) ${paren(text)})"
        isRef(want) && isRef(from) -> text
        else -> throw Unsupported("convert $from to $want: $text")
    }

    /** 条件码作用在标志值上 → Java 布尔表达式 */
    /**
     * 对象头的类型字右移 5 位(hub 在堆内偏移的 1/8)：load4[对象] >>> 5，可经扩展、截断与复制。
     * 返回那个对象的地址表达式。
     */
    private fun hubWord(e: Expr): Expr? {
        var x = stripAll(e)
        while (x is Expr.Ext && !x.signed || x is Expr.Trunc) x = stripAll(if (x is Expr.Ext) x.a else (x as Expr.Trunc).a)
        if (x !is Expr.Binary || x.op != BinOp.SHR || (stripAll(x.b) as? Expr.Const)?.value != 5L) return null
        var l = stripAll(x.a)
        while (l is Expr.Ext && !l.signed || l is Expr.Trunc) l = stripAll(if (l is Expr.Ext) l.a else (l as Expr.Trunc).a)
        return (l as? Expr.Load)?.takeIf { it.width == 4 }?.address
    }

    /** 压缩引用变量的低 32 位(就是压缩引用本身)：可以判空 */
    private fun nullTestable(e: Expr): Pair<String, String>? {
        var x: Expr = e
        while (true) {
            x = when {
                x is Expr.Trunc && x.width >= 4 -> x.a
                x is Expr.Ext && !x.signed -> x.a
                x is Expr.Use && x.value !in names && x.value.def != null -> x.value.def!!
                else -> break
            }
        }
        if (x !is Expr.Use || x.value !in names) return null
        val t = types[x.value] ?: return null
        return if (isRef(t)) names.getValue(x.value) to t else null
    }

    /**
     * 按类型检查槽的 instanceof：(u16)hub[K] - start 无符号小于 range。
     * 目标类型由 Hubs.typeCheckTarget 对全部 hub 求值得出；认不出返回 null。
     */
    private fun rangeTypeCheck(flags: Expr.Flags, cc: Cc): String? {
        val (obj, type, isClassAssign) = rangeTypeTest(flags, cc) ?: return null
        val ref = refOf(obj)?.first ?: throw Unsupported("type check on ${deep(obj)}")
        val test = if (isClassAssign) "${classExpr(type)}.isAssignableFrom(${paren(ref)})" else instanceOf(ref, type)
        return if (cc in setOf(Cc.B, Cc.E)) test else "!($test)"
    }

    private fun rangeTypeTest(flags: Expr.Flags, cc: Cc): Triple<Expr, String, Boolean>? {
        if (flags.kind != FlagKind.CMP || cc !in setOf(Cc.B, Cc.AE, Cc.E, Cc.NE)) return null
        val equality = HubSlotEquality.match(flags, cc, ::stripAll)
        if (cc in setOf(Cc.E, Cc.NE) && equality == null) return null
        val range = equality?.let { 1 } ?: (stripAll(flags.b) as? Expr.Const)?.value?.toInt() ?: return null
        val start: Int
        val load: Expr.Load
        if (equality != null) {
            start = equality.value
            load = equality.load
        } else {
            var d = stripAll(flags.a)
            while (d is Expr.Ext && !d.signed || d is Expr.Trunc) d = stripAll(if (d is Expr.Ext) d.a else (d as Expr.Trunc).a)
            val diff = d as? Expr.Binary ?: return null
            val ka = (stripAll(diff.a) as? Expr.Const)?.value
            val kb = (stripAll(diff.b) as? Expr.Const)?.value
            val (slotExpr, rawStart) = when {
                diff.op == BinOp.ADD && kb != null -> diff.a to -SsaBuilder.truncate(kb, 4)
                diff.op == BinOp.ADD && ka != null -> diff.b to -SsaBuilder.truncate(ka, 4)
                diff.op == BinOp.SUB && kb != null -> diff.a to SsaBuilder.truncate(kb, 4)
                else -> return null
            }
            start = rawStart.toInt()
            var x = stripAll(slotExpr)
            var narrowedTo2 = false
            while (true) {
                when (val cur = x) {
                    is Expr.Ext -> { if (cur.signed) break; x = stripAll(cur.a) }
                    is Expr.Trunc -> { if (cur.width < 2) break; if (cur.width == 2) narrowedTo2 = true; x = stripAll(cur.a) }
                    is Expr.Binary -> {
                        if (cur.op == BinOp.AND && (stripAll(cur.b) as? Expr.Const)?.value == 0xffffL) {
                            narrowedTo2 = true; x = stripAll(cur.a)
                        } else if (cur.op == BinOp.AND && (stripAll(cur.a) as? Expr.Const)?.value == 0xffffL) {
                            narrowedTo2 = true; x = stripAll(cur.b)
                        } else break
                    }
                    else -> break
                }
            }
            load = x as? Expr.Load ?: return null
            if (load.width != 2 && !(load.width == 4 && narrowedTo2)) return null
        }
        val terms = ArrayList<Expr>()
        fun flat(e: Expr) { val y = stripAll(e); if (y is Expr.Binary && y.op == BinOp.ADD) { flat(y.a); flat(y.b) } else terms.add(y) }
        flat(load.address)
        val slot = terms.filterIsInstance<Expr.Const>().sumOf { it.value }
        if (terms.any { it is Expr.Entry && it.loc == abi.heapBaseLoc }) {
            val scaled = terms.singleOrNull { it is Expr.Binary && it.op == BinOp.MUL && stripAll(it.b) == Expr.Const(8, 8) } as? Expr.Binary ?: return null
            if (terms.size != 2 + terms.count { it is Expr.Const }) return null
            val obj = hubWord(scaled.a) ?: return null
            val type = hubs.typeCheckTarget(slot, start, range) ?: throw Unsupported("type check slot $slot start $start range $range matches no single type")
            return Triple(obj, type, false)
        }
        // Direct `DynamicHub` (= `java.lang.Class`) type-slot check: `T.class.isAssignableFrom(clazz)`
        val nonConsts = terms.filterNot { it is Expr.Const }
        val classObj = nonConsts.singleOrNull() ?: return null
        if (refOf(classObj)?.second != "java.lang.Class") return null
        val type = hubs.typeCheckTarget(slot, start, range) ?: return null
        return Triple(classObj, type, true)
    }

    /** 类型检查槽的读取(可带加减常量)：load2[r14 + 类型字*8 + K] 或 load2[Class + K]，只在类型检查里用；
     * ARM64 也常用 4 字节 `ldur w, [hub, #K]` 后接 `uxth`(截断到 2 字节) 读取 u16 槽。 */
    private fun typeSlotRead(e: Expr, owner: SsaValue? = null): Boolean {
        var x = stripAll(e)
        if (x is Expr.Binary) {
            if ((x.op == BinOp.ADD || x.op == BinOp.SUB) && stripAll(x.b) is Expr.Const) x = stripAll(x.a)
            else if (x.op == BinOp.ADD && stripAll(x.a) is Expr.Const) x = stripAll(x.b)
        }
        var narrowedTo2 = false
        while (true) {
            when (val cur = x) {
                is Expr.Ext -> x = stripAll(cur.a)
                is Expr.Trunc -> { if (cur.width == 2) narrowedTo2 = true; x = stripAll(cur.a) }
                is Expr.Binary -> {
                    if (cur.op == BinOp.AND && (stripAll(cur.b) as? Expr.Const)?.value == 0xffffL) {
                        narrowedTo2 = true; x = stripAll(cur.a)
                    } else if (cur.op == BinOp.AND && (stripAll(cur.a) as? Expr.Const)?.value == 0xffffL) {
                        narrowedTo2 = true; x = stripAll(cur.b)
                    } else break
                }
                else -> break
            }
        }
        val l = x as? Expr.Load ?: return false
        if (l.width != 2 && l.width != 4) return false
        val terms = ArrayList<Expr>()
        fun flat(y0: Expr) { val y = stripAll(y0); if (y is Expr.Binary && y.op == BinOp.ADD) { flat(y.a); flat(y.b) } else terms.add(y) }
        flat(l.address)
        val slot = terms.filterIsInstance<Expr.Const>().sumOf { it.value }
        if (l.width == 4 && !narrowedTo2 && slot % 4L == 0L) {
            // 4-byte aligned DynamicHub loads can be regular Class fields unless every use narrows to u16.
            if (owner == null || !usedOnlyAsU16(owner)) return false
        }
        val scaled = terms.singleOrNull { it is Expr.Binary && it.op == BinOp.MUL && stripAll(it.b) == Expr.Const(8, 8) } as? Expr.Binary
        if (scaled != null && terms.any { it is Expr.Entry && it.loc == abi.heapBaseLoc } && hubWord(scaled.a) != null) return true
        val classObj = terms.filterNot { it is Expr.Const }.singleOrNull()
        return classObj != null && refOf(classObj)?.second == "java.lang.Class" && terms.any { it is Expr.Const }
    }

    private fun usedOnlyAsU16(v: SsaValue): Boolean {
        var sawUse = false
        var ok = true
        fun checkExpr(e: Expr, narrowed: Boolean) {
            if (!ok) return
            when (e) {
                is Expr.Use -> if (e.value === v) { sawUse = true; if (!narrowed) ok = false }
                is Expr.Trunc -> checkExpr(e.a, narrowed || e.width == 2)
                is Expr.Ext -> checkExpr(e.a, narrowed)
                is Expr.Binary -> {
                    if (e.op == BinOp.AND && ((e.b as? Expr.Const)?.value == 0xffffL || (e.a as? Expr.Const)?.value == 0xffffL)) {
                        checkExpr(e.a, true); checkExpr(e.b, true)
                    } else { checkExpr(e.a, false); checkExpr(e.b, false) }
                }
                is Expr.Unary -> checkExpr(e.a, false)
                is Expr.Load -> checkExpr(e.address, false)
                is Expr.Flags -> { checkExpr(e.a, false); e.b?.let { checkExpr(it, false) } }
                is Expr.Cond -> checkExpr(e.flags, false)
                is Expr.Select -> { checkExpr(e.cond, false); checkExpr(e.yes, false); checkExpr(e.no, false) }
                is Expr.Insert -> { checkExpr(e.a, false); checkExpr(e.b, false) }
                is Expr.Apply -> e.args.forEach { checkExpr(it, false) }
                else -> {}
            }
        }
        for (blk in ssa.blocks.values) {
            for (p in blk.phis) p.phiInputs?.values?.forEach { checkExpr(it, false) }
            for (st in blk.stmts) when (st) {
                is Stmt.Assign -> checkExpr(st.value.def ?: continue, false)
                is Stmt.Store -> { checkExpr(st.target, false); checkExpr(st.value, false) }
                is Stmt.Branch -> checkExpr(st.cond, false)
                is Stmt.Return -> st.env.values.forEach { checkExpr(it, false) }
                is Stmt.Call -> st.site.env.values.forEach { checkExpr(it, false) }
                else -> {}
            }
            if (!ok) return false
        }
        return sawUse
    }

    /** 对象头类型字本身的读取：load4[对象](偏移 0)，可经扩展与截断 */
    private fun headerLoad(e: Expr): Boolean {
        var l = stripAll(e)
        while (l is Expr.Ext && !l.signed || l is Expr.Trunc) l = stripAll(if (l is Expr.Ext) l.a else (l as Expr.Trunc).a)
        if (l !is Expr.Load || l.width != 4) return false
        val a = stripAll(l.address)
        // 解码后的压缩引用本身(r14 + x*8，没有字段偏移)
        if (a is Expr.Binary && a.op == BinOp.ADD) {
            val p = stripAll(a.a); val q = stripAll(a.b)
            val (h, sc) = if (p is Expr.Entry && p.loc == abi.heapBaseLoc) p to q else q to p
            return h is Expr.Entry && h.loc == abi.heapBaseLoc && sc is Expr.Binary && sc.op == BinOp.MUL && stripAll(sc.b) == Expr.Const(8, 8)
        }
        return a is Expr.Use || a is Expr.Entry || a is Expr.CallResult
    }

    /** An inlined virtual dispatch can compare a hub's vtable entry with a code
     * address. Resolve membership from the actual tables of every possible receiver
     * class, never from method names or a guessed slot layout. */
    private fun vtableTypeCheck(flags: Expr.Flags, cc: Cc): String? {
        if (flags.kind != FlagKind.CMP || flags.operandWidth != 8 || cc !in setOf(Cc.E, Cc.NE)) return null
        fun slot(e: Expr): Pair<Expr, Long>? {
            val load = stripAll(e) as? Expr.Load ?: return null
            if (load.width != 8) return null
            val terms = ArrayList<Expr>()
            fun flat(e: Expr) {
                val x = stripAll(e)
                if (x is Expr.Binary && x.op == BinOp.ADD) { flat(x.a); flat(x.b) } else terms.add(x)
            }
            flat(load.address)
            if (terms.count { it is Expr.Entry && it.loc == abi.heapBaseLoc } != 1) return null
            val scaled = terms.singleOrNull { it is Expr.Binary && it.op == BinOp.MUL && stripAll(it.b) == Expr.Const(8, 8) }
                as? Expr.Binary ?: return null
            if (terms.size != 2 + terms.count { it is Expr.Const }) return null
            val obj = hubWord(scaled.a) ?: return null
            return obj to terms.filterIsInstance<Expr.Const>().sumOf { it.value }
        }
        val (read, constant) = slot(flags.a)?.let { it to stripAll(flags.b) }
            ?: slot(flags.b)?.let { it to stripAll(flags.a) } ?: return null
        val target = (constant as? Expr.Const)?.value ?: return null
        if (mapping.getMethodInfo(target)?.address != target) return null
        val (obj, offset) = read
        val (ref, type) = refOf(obj) ?: throw Unsupported("vtable test on ${deep(obj)}")
        val candidates = hubs.subtypes(type).filter { hubs.instanceSize(it.name) != null }
        if (candidates.isEmpty()) throw Unsupported("vtable test without concrete receivers: $type")
        val matching = candidates.filter {
            val entry = hubs.vtableEntry(it, offset)
                ?: throw Unsupported("unresolved vtable slot $offset on ${it.name}")
            entry == target
        }
        if (matching.isEmpty()) throw Unsupported("vtable target $target absent from $type slot $offset")
        val enums = Enums.of(binary)
        val test = matching.joinToString(" || ") {
            if (enums.declarationOf(it.name)?.let { owner -> owner != it.name } == true)
                throw Unsupported("vtable test on unnameable enum type ${it.name}")
            // getClass preserves the null failure of loading the receiver's header.
            "${paren(ref)}.getClass() == ${classExpr(it.name)}"
        }
        return if (cc == Cc.E) "($test)" else "!($test)"
    }

    /**
     * 类型判断：对象头的类型字与某个 hub 比较。这个类在镜像里没有别的子类型时就是 instanceof
     * (比较前对象已判过非空)，否则是精确的类比较。
     */
    private fun typeCheck(flags: Expr.Flags, cc: Cc): String? {
        vtableTypeCheck(flags, cc)?.let { return it }
        rangeTypeCheck(flags, cc)?.let { return it }
        if (flags.kind != FlagKind.CMP || cc !in setOf(Cc.E, Cc.NE)) return null
        val (obj, offset) = exactHubComparison(flags) ?: return null
        val hub = hubs.hubAt(offset) ?: throw Unsupported("type check against unknown hub")
        val ref = refOf(obj)?.first ?: throw Unsupported("type check on ${deep(obj)}")
        // A constant-specific enum class is not nameable in Java source. The image
        // proves its sole instance, so exact hub equality is singleton identity.
        val enums = Enums.of(binary)
        enums.declarationOf(hub.name)?.takeIf { it != hub.name }?.let { owner ->
            val constant = enums.info(owner)?.constants?.singleOrNull { it.runtimeType == hub.name }
                ?: throw Unsupported("non-unique enum runtime type: ${hub.name}")
            return "${paren(ref)} ${if (cc == Cc.E) "==" else "!="} $owner.${constant.name}"
        }
        val exact = hubs.subtypes(hub.name).size == 1
        val test = if (exact) instanceOf(ref, hub.name) else "${paren(ref)}.getClass() == ${classExpr(hub.name)}"
        return if (cc == Cc.E) test else "!($test)"
    }

    // Machine type tests can compare unrelated concrete classes (e.g. catch dispatch).
    // Widen the operand so Java accepts the test without changing its runtime meaning.
    private fun instanceOf(ref: String, type: String): String {
        val rest = type.dropWhile { it == '[' }
        val elem = if (rest.startsWith('L') && rest.endsWith(';')) rest.substring(1, rest.length - 1).replace('/', '.') else rest
        if (type == elem && LambdaNames.isLambda(elem)) {
            val outer = LambdaNames.hostOf(elem)
            if (RuntimeDependencies.contains(binary, outer)) {
                val soleSam = hubs.interfacesOf(elem)
                    .filter { RuntimeDependencies.isSourceAccessible(binary, ctorOwner ?: self.owner, it) }
                    .singleOrNull()
                if (soleSam != null) {
                    return "((java.lang.Object) ${paren(ref)}) instanceof ${sourceType(soleSam)}"
                }
            }
        }
        val accessible = if (RuntimeDependencies.contains(binary, elem)) {
            RuntimeDependencies.isSourceAccessible(binary, ctorOwner ?: self.owner, elem)
        } else true
        return if (accessible) "((java.lang.Object) ${paren(ref)}) instanceof ${sourceType(type)}"
        else "${classExpr(type)}.isInstance(${paren(ref)})"
    }

    fun cond(e: Expr): String {
        if (e is Expr.Apply) return apply(e)
        floatCond(e)?.let { return it }
        val c = stripUse(e) as? Expr.Cond ?: return "(${render(e, "int")} != 0)"
        val flags = stripUse(c.flags) as? Expr.Flags ?: throw Unsupported("condition on $c")
        typeCheck(flags, c.cc)?.let { return it }
        // A 32-bit comparison can compare encoded references directly, without decoding
        // either operand. Require reference evidence on both sides before using Java ==.
        if (flags.kind == FlagKind.CMP && flags.operandWidth == 4 && c.cc in setOf(Cc.E, Cc.NE)) {
            fun compressedSide(x: Expr): String? = nullTestable(x)?.first
                ?: compressedLoad(x)?.let { render(x, it) }
                ?: decompressed(x)?.let { refOf(it)?.first }
            // A dword loaded from a reference field/element (or explicitly encoded
            // from a pointer) can be compared with an image-heap reference constant.
            // The other operand must prove the encoding: an integer which happens
            // to equal an object offset is not enough evidence.
            fun imageSide(x: Expr, other: Expr): String? {
                val k = stripAll(x) as? Expr.Const ?: return null
                if (k.width < 4) return null
                if (compressedLoad(other) == null && decompressed(other) == null) return null
                val offset = (k.value and 0xffffffffL) shl 3
                if (offset == 0L) return "null"
                return refOf(Expr.Binary(BinOp.ADD, Expr.Entry(abi.heapBaseLoc, 8), Expr.Const(offset, 8), 8))?.first
            }
            val a = compressedSide(flags.a) ?: imageSide(flags.a, flags.b)
            val b = compressedSide(flags.b) ?: imageSide(flags.b, flags.a)
            if (a != null && b != null) return "$a ${if (c.cc == Cc.E) "==" else "!="} $b"
        }
        val t = if (flags.operandWidth == 8) "long" else "int"
        val refs = listOf(flags.a, flags.b).any { refOf(it) != null || stripUse(it).let { x -> x is Expr.Entry && x.loc == abi.heapBaseLoc } }
        // 引用与自身按位与：判空(未压缩指针的空值是 0，压缩引用的空值也是 0)
        if (flags.kind == FlagKind.TEST && flags.a == flags.b && c.cc in setOf(Cc.E, Cc.NE) && flags.operandWidth >= 4) (refOf(flags.a) ?: nullTestable(flags.a))?.let { (ref, _) ->
            return "$ref ${if (c.cc == Cc.E) "==" else "!="} null"
        }
        if (refs && flags.kind == FlagKind.CMP) {
            fun side(x: Expr) = stripUse(x).let { if (it is Expr.Entry && it.loc == abi.heapBaseLoc) "null" else refOf(x)?.first ?: throw Unsupported("ref compare $x") }
            return when (c.cc) { Cc.E -> "${side(flags.a)} == ${side(flags.b)}"; Cc.NE -> "${side(flags.a)} != ${side(flags.b)}"; else -> throw Unsupported("ref compare ${c.cc}") }
        }
        // value.length 与 0 比较：等价于 length() 与 0 比较
        val zeroSide = flags.kind != FlagKind.CMP || stripAll(flags.b) == Expr.Const(0, flags.operandWidth) || (stripAll(flags.b) as? Expr.Const)?.value == 0L
        stringValueLength(flags.a)?.takeIf { zeroSide && (flags.kind != FlagKind.TEST || flags.a == flags.b) && c.cc in setOf(Cc.E, Cc.NE) }?.let { str ->
            return "${paren(str)}.length() ${if (c.cc == Cc.E) "==" else "!="} 0"
        }
        // boolean 数组元素/字段与 0 比较：就是这个布尔值本身
        if (flags.operandWidth == 1 && c.cc in setOf(Cc.E, Cc.NE)) {
            val zeroOther = flags.kind == FlagKind.TEST && flags.a == flags.b || flags.kind == FlagKind.CMP && (stripAll(flags.b) as? Expr.Const)?.value == 0L
            val bl = peel(flags.a, 1) as? Expr.Load
            if (zeroOther && bl != null && elementOrField(bl, false)?.second == "boolean") {
                val text = render(flags.a, "boolean")
                return if (c.cc == Cc.E) "!${paren(text)}" else text
            }
        }
        // 8/16 位比较：只看低位。有符号条件按 byte/short，无符号与相等按 byte&0xff/char，再按 int 比
        if (flags.operandWidth < 4 && flags.kind != FlagKind.FCMP && flags.kind != FlagKind.ARM_FCMP) {
            val w = flags.operandWidth
            val signed = c.cc in setOf(Cc.L, Cc.LE, Cc.G, Cc.GE, Cc.S, Cc.NS)
            fun narrow(x: Expr): String {
                (stripAll(x) as? Expr.Const)?.let { k ->
                    val v = if (signed) SsaBuilder.truncate(k.value, w) else SsaBuilder.unsigned(k.value, w)
                    return if (v < 0) "($v)" else v.toString()
                }
                return when {
                    w == 2 && signed -> render(x, "short"); w == 2 -> "((int) ${render(x, "char")})"
                    w == 1 && signed -> render(x, "byte"); else -> "(${paren(render(x, "byte"))} & 0xff)"
                }
            }
            val (a, b) = when (flags.kind) {
                FlagKind.CMP -> narrow(flags.a) to narrow(flags.b)
                FlagKind.TEST -> (if (flags.a == flags.b) narrow(flags.a) else "(${narrow(flags.a)} & ${narrow(flags.b)})") to "0"
                else -> narrow(flags.a) to "0"
            }
            if (flags.kind != FlagKind.CMP && c.cc in setOf(Cc.S, Cc.NS)) {
                val v = if (flags.a == flags.b || flags.kind == FlagKind.RESULT) (if (w == 2) render(flags.a, "short") else render(flags.a, "byte")) else throw Unsupported("narrow sign test")
                return if (c.cc == Cc.S) "$v < 0" else "$v >= 0"
            }
            return when (c.cc) {
                Cc.E -> "$a == $b"; Cc.NE -> "$a != $b"
                // TEST clears OF, so signed relations compare the narrowed AND result
                // with zero. RESULT also represents arithmetic and cannot imply OF=0.
                Cc.L -> if (flags.kind == FlagKind.CMP || flags.kind == FlagKind.TEST) "$a < $b" else throw Unsupported("narrow ${c.cc}")
                Cc.LE -> if (flags.kind == FlagKind.CMP || flags.kind == FlagKind.TEST) "$a <= $b" else throw Unsupported("narrow ${c.cc}")
                Cc.G -> if (flags.kind == FlagKind.CMP || flags.kind == FlagKind.TEST) "$a > $b" else throw Unsupported("narrow ${c.cc}")
                Cc.GE -> if (flags.kind == FlagKind.CMP || flags.kind == FlagKind.TEST) "$a >= $b" else throw Unsupported("narrow ${c.cc}")
                Cc.B -> if (flags.kind == FlagKind.CMP) "$a < $b" else throw Unsupported("narrow ${c.cc}")
                Cc.BE -> if (flags.kind == FlagKind.CMP) "$a <= $b" else throw Unsupported("narrow ${c.cc}")
                Cc.A -> if (flags.kind == FlagKind.CMP) "$a > $b" else throw Unsupported("narrow ${c.cc}")
                Cc.AE -> if (flags.kind == FlagKind.CMP) "$a >= $b" else throw Unsupported("narrow ${c.cc}")
                else -> throw Unsupported("narrow condition ${c.cc}")
            }
        }
        val (a, b) = when (flags.kind) {
            FlagKind.CMP -> try { render(flags.a, t) to render(flags.b, t) } catch (u: Unsupported) { throw Unsupported("${u.message} in condition ${c.cc} ${deep(flags)}") }
            FlagKind.TEST -> (if (stripUse(flags.a) == stripUse(flags.b) && flags.a == flags.b) render(flags.a, t)
                else "(${paren(render(flags.a, t))} & ${paren(render(flags.b, t))})") to "0"
            FlagKind.RESULT -> render(flags.a, t) to "0"
            FlagKind.FCMP, FlagKind.ARM_FCMP -> throw Unsupported("floating compare")
        }
        val box = if (t == "long") "Long" else "Integer"
        val logical = flags.kind != FlagKind.CMP
        return when (c.cc) {
            Cc.E -> "$a == $b"; Cc.NE -> "$a != $b"
            Cc.L -> "$a < $b"; Cc.LE -> "$a <= $b"; Cc.G -> "$a > $b"; Cc.GE -> "$a >= $b"
            Cc.B -> if (logical) "false" else "$box.compareUnsigned($a, $b) < 0"
            Cc.BE -> if (logical) "$a == 0" else "$box.compareUnsigned($a, $b) <= 0"
            Cc.A -> if (logical) "$a != 0" else "$box.compareUnsigned($a, $b) > 0"
            Cc.AE -> if (logical) "true" else "$box.compareUnsigned($a, $b) >= 0"
            Cc.S -> if (logical) "$a < 0" else "(${paren(a)} - ${paren(b)}) < 0"
            Cc.NS -> if (logical) "$a >= 0" else "(${paren(a)} - ${paren(b)}) >= 0"
            else -> throw Unsupported("condition ${c.cc}")
        }
    }

    /** 核验过的 API 调用。实参只在对应类型上测试过，所以静态类型必须精确匹配 */
    private fun apply(a: Expr.Apply): String {
        // 内容已知的字符串常量(见 CorePipeline.latin1Literal)
        if (a.owner == "java.lang.String" && (a.name == "<literal>" || a.name == "literal")) return quote(a.descriptor)
        if (a.owner == "java.lang.String" && a.name == "isBlank") {
            val (recv, rt) = refOf(a.args[0]) ?: throw Unsupported("apply receiver ${a.args[0]}")
            if (!isStringRef(a.args[0], rt)) throw Unsupported("apply on $rt")
            return "${paren(castIfGuardedString(a.args[0], recv, rt))}.isBlank()"
        }
        if (a.owner == "java.lang.String" && a.name == "startsWith" && a.args.size == 2) {
            val (recv, rt) = refOf(a.args[0]) ?: throw Unsupported("apply receiver ${a.args[0]}")
            if (!isStringRef(a.args[0], rt)) throw Unsupported("apply on $rt")
            val prefix = (stripUse(a.args[1]) as? Expr.Apply)
                ?.takeIf { it.owner == "java.lang.String" && it.name == "literal" && it.args.isEmpty() }
                ?.descriptor ?: throw Unsupported("apply argument ${a.args[1]}")
            return "${paren(castIfGuardedString(a.args[0], recv, rt))}.startsWith(${quote(prefix)})"
        }
        if (a.owner == "java.lang.String" && (a.name == "equals" || a.name == "equalsIgnoreCase")) {
            val (recv, rt) = refOf(a.args[0]) ?: throw Unsupported("apply receiver ${a.args[0]}")
            val (arg, at) = refOf(a.args[1]) ?: throw Unsupported("apply argument ${a.args[1]}")
            if (rt != "java.lang.String" || at != "java.lang.String") throw Unsupported("apply on $rt/$at")
            return "${paren(recv)}.${a.name}($arg)"
        }
        if (a.owner == "java.time.LocalDate" && a.name in setOf("isAfter", "isBefore", "isEqual")) {
            val (recv, rt) = refOf(a.args[0]) ?: throw Unsupported("apply receiver ${a.args[0]}")
            val (arg, at) = refOf(a.args[1]) ?: throw Unsupported("apply argument ${a.args[1]}")
            if (rt != "java.time.LocalDate" || at != "java.time.LocalDate") throw Unsupported("apply on $rt/$at")
            return "${paren(recv)}.${a.name}($arg)"
        }
        throw Unsupported("apply ${a.owner}.${a.name}")
    }

    // ---------------------------------------------------------------- 语句

    private fun callText(r: CorePipeline.ResolvedCall): String {
        val sig = r.sig
        if (r.delegation == "runtime-class-init")
            return RuntimeDependencies.initializationCall(binary, ctorOwner ?: self.owner, sig.owner)
        r.enumConstant?.let { ec ->
            val dot = ec.lastIndexOf('.')
            return if (dot > 0 && '$' in ec.substring(0, dot)) "${sourceType(ec.substring(0, dot))}${ec.substring(dot)}" else ec
        }
        if (sig.owner == "<new>" && sig.name == "array") {
            val t = sig.returnType
            // new int[n]、new int[n][]、new int[a][b]：给出的长度写在前几维，其余维留空
            val base = t.substringBefore('[')
            val total = (t.length - base.length) / 2
            val given = r.args.joinToString("") { "[${render(it, "int")}]" }
            return "new ${sourceType(base)}$given${"[]".repeat(total - r.args.size)}"
        }
        val name = r.renderAs ?: sig.name
        val callerCls = ctorOwner ?: self.owner
        var effectiveOwner = if (!sig.isStatic && name != "<init>" &&
            RuntimeDependencies.contains(binary, sig.owner) &&
            !RuntimeDependencies.isSourceAccessible(binary, callerCls, sig.owner)
        ) {
            val cands = LinkedHashSet<String>()
            fun addIf(c: String) {
                for (i in hubs.interfacesOf(c)) if (cands.add(i)) addIf(i)
                for (i in RuntimeDependencies.interfaces(binary, c)) if (cands.add(i)) addIf(i)
            }
            addIf(sig.owner)
            for (s in hubs.superChain(sig.owner)) { if (s != sig.owner) cands.add(s); addIf(s) }
            var sc = RuntimeDependencies.superClass(binary, sig.owner)
            var hops = 0
            while (sc != null && sc != "java.lang.Object" && hops++ < 16) {
                if (cands.add(sc)) addIf(sc)
                sc = RuntimeDependencies.superClass(binary, sc)
            }
            cands.firstOrNull { c ->
                RuntimeDependencies.contains(binary, c) &&
                    RuntimeDependencies.isSourceAccessible(binary, callerCls, c) &&
                    RuntimeDependencies.methods(binary, c).orEmpty().any { m ->
                        m.name == name && (m.access and 0x0001) != 0 && (m.access and 0x0008) == 0 &&
                            (m.descriptor == sig.descriptor ||
                                RuntimeDependencyFields.parseMethodDescriptor(m.descriptor)?.first == sig.params)
                    }
            } ?: sig.owner
        } else sig.owner
        // Avoid spurious downcasts from an interface/supertype receiver (e.g. `java.util.List` / `java.util.Set`
        // populated with Hibernate `PersistentBag` / `PersistentSet` at JVM runtime) to a GraalVM-devirtualized
        // concrete implementation (`ArrayList` / `HashSet` / `LinkedHashSet`) when the receiver's own static type
        // declares the exact public method `(name, sig.params)` in JDK or `--runtime-classpath` bytecode.
        if (!sig.isStatic && name != "<init>" && r.args.isNotEmpty()) {
            val recvType = refOf(r.args[0])?.second?.takeIf { isRef(it) && it != "?" && it != "null" && it != effectiveOwner }
            if (recvType != null && hubs.isSubtype(effectiveOwner, recvType) && !recvType.endsWith("[]")) {
                val recvDeclares = run {
                    val depMs = RuntimeDependencies.methods(binary, recvType)
                    if (depMs != null) {
                        depMs.any { m ->
                            m.name == name && (m.access and 0x0001) != 0 && (m.access and 0x0008) == 0 &&
                                RuntimeDependencyFields.parseMethodDescriptor(m.descriptor)?.first == sig.params
                        }
                    } else {
                        val jdk = PlatformJdk.homeFor(binary)
                        val jdkShapes = (jdk?.let { io.vlinx.image.analyzer.codegen.PlatformMethodLines.methodsFromJdk(recvType, it) }
                            ?: io.vlinx.image.analyzer.codegen.PlatformMethodLines.methods(recvType))
                        jdkShapes.any { sh ->
                            sh.name == name && sh.isPublic && !sh.isStatic &&
                                RuntimeDependencyFields.parseMethodDescriptor(sh.descriptor)?.first == sig.params
                        }
                    }
                }
                if (recvDeclares) effectiveOwner = recvType
            }
        }
        val params = if (sig.isStatic) sig.params else listOf(effectiveOwner) + sig.params
        val args = r.args.zip(params).mapIndexed { argIdx, (e, t) ->
            val renderTarget = if (t == "java.lang.Object" && !sig.isStatic && argIdx > 0 && name != "<init>") {
                val recvType = refOf(r.args[0])?.second ?: effectiveOwner
                if (hubs.isUser(recvType) && !RuntimeDependencies.contains(binary, recvType)) {
                    val overloads = (setOf(recvType, effectiveOwner) + hubs.superChain(recvType) + hubs.interfacesOf(recvType))
                        .flatMap { c -> RuntimeDependencies.methods(binary, c).orEmpty() }
                        .filter { it.name == name && (it.access and 0x0008) == 0 }
                        .mapNotNull { RuntimeDependencyFields.parseMethodDescriptor(it.descriptor)?.first }
                        .filter { it.size == sig.params.size }
                        .toMutableSet()
                    Signatures.shapes(binary, recvType, name)
                        .filter { !it.isStatic }
                        .mapNotNull { RuntimeDependencyFields.parseMethodDescriptor(it.descriptor)?.first }
                        .filter { it.size == sig.params.size }
                        .forEach { overloads.add(it) }
                    binary.svmMapping().methodsOf(recvType, name)
                        .mapNotNull { Signatures.at(binary, it.address) }
                        .filter { !it.isStatic && it.params.size == sig.params.size }
                        .forEach { overloads.add(it.params) }
                    if (overloads.size <= 1) {
                        val g = guardedType(e, "java.lang.Object") ?: nullableGuardedType(e, "java.lang.Object")
                        if (g != null && g != "java.lang.Object" && isRef(g) &&
                            (!RuntimeDependencies.contains(binary, g) || RuntimeDependencies.isSourceAccessible(binary, callerCls, g))
                        ) g else t
                    } else t
                } else t
            } else t
            val rendered = try { render(e, renderTarget) } catch (u: Unsupported) { throw Unsupported("${u.message} in argument $t of ${sig.owner}.${sig.name}: ${deep(e)}") }
            val isNullArg = rendered == "null" && (sig.isStatic || argIdx > 0) &&
                sig.owner != "<new>" && r.parts == null && sig.owner != "com.oracle.svm.enterprise.core.sboutlining.c" &&
                isRef(renderTarget) && renderTarget != "?" && renderTarget != "null" &&
                (!RuntimeDependencies.contains(binary, renderTarget) || RuntimeDependencies.isSourceAccessible(binary, callerCls, renderTarget))
            if (isNullArg) {
                val arity = sig.params.size
                val sameArityCount = run {
                    val depMs = RuntimeDependencies.methods(binary, effectiveOwner)
                    if (depMs != null) {
                        depMs.count { m ->
                            m.name == name && (m.access and 0x0001) != 0 &&
                                RuntimeDependencyFields.parseMethodDescriptor(m.descriptor)?.first?.size == arity
                        }
                    } else {
                        val jdk = PlatformJdk.homeFor(binary)
                        val jdkShapes = (jdk?.let { io.vlinx.image.analyzer.codegen.PlatformMethodLines.methodsFromJdk(effectiveOwner, it) }
                            ?: io.vlinx.image.analyzer.codegen.PlatformMethodLines.methods(effectiveOwner))
                        val jdkCnt = jdkShapes.count { sh ->
                            sh.name == name && sh.isPublic &&
                                RuntimeDependencyFields.parseMethodDescriptor(sh.descriptor)?.first?.size == arity
                        }
                        if (jdkCnt > 0) jdkCnt else Signatures.shapes(binary, effectiveOwner, name).count { sh ->
                            RuntimeDependencyFields.parseMethodDescriptor(sh.descriptor)?.first?.size == arity
                        }
                    }
                }
                if (sameArityCount > 1) "((${sourceType(renderTarget)}) null)" else rendered
            } else rendered
        }
        if (sig.owner == "<new>" && sig.name == "array-init") {
            return "new ${sourceType(sig.returnType)} {${args.joinToString()}}"
        }
        r.parts?.let { parts ->
            val it = args.iterator()
            val texts = parts.map { p -> p?.let(::quote) ?: paren(it.next()) }
            return (if (parts.first() == null) "\"\" + " else "") + texts.joinToString(" + ")
        }
        if (sig.owner == "com.oracle.svm.enterprise.core.sboutlining.c" && sig.name == "concat") {
            val first = params.first()
            val parts = args.mapIndexed { i, s -> if (params[i] == "java.lang.Object" || params[i] == "java.lang.String") s else paren(s) }
            return (if (first != "java.lang.Object" && first != "java.lang.String") "\"\" + " else "") + parts.joinToString(" + ")
        }
        r.callerOwner?.let { owner ->
            // Verify after pruning and constructor merging, using exactly the
            // allocations that this emitter will materialize as Java new.
            if (!CallerSensitiveBridges.initializedBefore(ssa, r.site, owner, calls) { site ->
                    live.any { value -> value in names && names[value] != "this" &&
                        (value.def as? Expr.CallResult)?.let { it.call === site && it.loc == abi.intRetLoc } == true }
                } && !ClassInitializationAbsence.of(binary).requireAbsent(owner))
                throw Unsupported("caller-sensitive bridge lacks initialization proof for $owner")
            val bridge = CallerSensitiveBridges.name(sig)
            if (binary.svmMapping().methodsOf(owner, bridge).isNotEmpty())
                throw Unsupported("caller-sensitive bridge conflicts with a mapped method")
            facts.recordCallerBridge(owner, sig)
            return "$owner.$bridge(${args.joinToString()})"
        }
        // Only an actual mapped call (or a proved constructor factory) grants
        // access to a declaration. An allocation stub is not a Java method.
        r.site.target?.let { target ->
            val mapped = binary.svmMapping().getMethodInfo(target)
            if (mapped?.className == sig.owner && mapped.methodName == sig.name ||
                sig.name == "<init>" && facts.isConstructorTarget(sig.owner, target)) {
                facts.recordMethodAccess(target, sig.owner, ctorOwner ?: self.owner)
                if (sig.name == "<init>") facts.recordConstructorAccess(sig.owner, sig.params, ctorOwner ?: self.owner)
            }
        }
        // 构造工厂(静态)的实参就是构造参数；与分配合并的实例 <init> 去掉接收者
        if (r.delegation == "inlined-box") return "${sig.owner}.valueOf(${render(r.args[0], sig.params[0])})"
        // 内联短字符串：LATIN1 字节或已证明的 UTF-16 代码单元
        if (r.delegation == "inlined-string") {
            val chars = r.args.mapIndexed { i, e ->
                if (sig.params[i] == "char") render(e, "char")
                else (stripAll(e) as? Expr.Const)?.let { "(char) ${it.value and 0xff}" } ?: "(char) (${paren(render(e, "byte"))} & 0xff)"
            }
            return if (chars.size == 1) "String.valueOf(${chars.single()})" else "new String(new char[] {${chars.joinToString()}})"
        }
        if (r.delegation in setOf("implicit-cast", "throw-cast")) {
            val owner = ctorOwner ?: self.owner
            if (binary.svmMapping().methodsOf(owner, ImplicitClassCasts.helper).isNotEmpty())
                throw Unsupported("cast exception helper conflicts with a mapped method")
            return ImplicitClassCasts.call(args[0], args[1])
        }
        if (r.delegation == "implicit-div") return "new java.lang.ArithmeticException(\"/ by zero\")"
        if (r.delegation == "implicit-npe") return "new java.lang.NullPointerException()"
        if (r.delegation == "implicit-icce") return "new java.lang.IncompatibleClassChangeError()"
        if (r.delegation == "implicit-oob") return "new java.lang.ArrayIndexOutOfBoundsException(\"Index \" + ${paren(args[0])} + \" out of bounds for length \" + ${paren(args[1])})"
        if (r.delegation == "throw") {
            val tpl = r.site.target?.let { facts.factoryThrowTemplate(it) }
            if (tpl != null) {
                var rendered: String = tpl
                for (i in args.indices) rendered = rendered.replace("arg$i", paren(args[i]))
                return "new ${sourceType(sig.returnType)}($rendered)"
            }
            return "new ${sourceType(sig.returnType)}(${args.joinToString()})"
        }
        if (name == "<init>" && r.delegation == "init" && r.constructorParent != null) {
            if (RuntimeDependencies.contains(binary, sig.owner)) {
                val hasAccessibleCtor = RuntimeDependencies.methods(binary, sig.owner).orEmpty().any {
                    it.name == "<init>" &&
                        RuntimeDependencies.isNewAccessible(binary, ctorOwner ?: self.owner, sig.owner, it.descriptor) &&
                        Signatures.fromDescriptor(sig.owner, "<init>", it.descriptor, false, true).params == sig.params
                }
                if (!hasAccessibleCtor) throw Unsupported("delegated external constructor ${sig.owner}(${sig.params.joinToString()})")
                return "new ${sourceType(sig.owner)}(${args.drop(1).joinToString()})"
            }
            return ConstructorDelegation.allocation(sig.owner, r.constructorParent, args.drop(1))
        }
        if (name == "<init>" && r.delegation == "init") return if (r.constructorBridge)
            ConstructorSuperChain.allocation(sig.owner) else "new ${sourceType(sig.owner)}(${args.drop(1).joinToString()})"
        // 构造方法里对父类构造的调用(接收者就是 this)：super(...)
        if (name == "<init>" && !sig.isStatic && self.name == "<init>" && r.delegation == null &&
            stripAll(r.args[0]).let { it is Expr.Entry && it.loc == abi.intArg(0) } && hubs.hub(self.owner)?.superName == sig.owner)
            return "super(${args.drop(1).joinToString()})"
        if (name == "<init>" && !sig.isStatic && r.delegation !in setOf("alloc", "alloc-reflected")) throw Unsupported("constructor call on an allocated object")
        if (name == "<init>") {
            if (r.delegation == "alloc" && r.sig.params.isEmpty() && Signatures.isUserClass(binary, sig.owner)) facts.recordNoArgNew(sig.owner, ctorOwner ?: self.owner)
            else if (r.delegation == "alloc-reflected" && Signatures.isUserClass(binary, sig.owner)) facts.recordConstructorAccess(sig.owner, sig.params, ctorOwner ?: self.owner)
            return "new ${sourceType(sig.owner)}(${args.joinToString()})"
        }
        if (r.delegation == "empty-consumer-factory") return "${sourceType(sig.owner)}.$name(v -> {})"
        if (sig.isStatic) return "${sourceType(sig.owner)}.$name(${args.joinToString()})"
        val recvText = args.first()
        val ownerSource = sourceType(effectiveOwner)
        val needsCast = if (effectiveOwner == "java.lang.Object" || recvText.startsWith("(($ownerSource) ") || recvText.startsWith("((${effectiveOwner}) ")) false else {
            val from = runCatching { exprType(r.args.first(), HashSet()) }.getOrNull()
            recvText == "null" || (from != null && !hubs.isSubtype(from, effectiveOwner) && !RuntimeDependencyFields.isAssignable(binary, from, effectiveOwner))
        }
        val recv = if (needsCast) "(($ownerSource) ${paren(recvText)})" else paren(recvText)
        return "$recv.$name(${args.drop(1).joinToString()})"
    }

    /** 一次调用的语句：有人用结果就赋给结果变量，否则单独成句 */
    private fun emitCall(st: Stmt.Call, r: CorePipeline.ResolvedCall, out: MutableList<JStmt>) {
        if (r.delegation == "factory-super") return // Emitted before all local declarations.
        if (r.delegation in CONSTRUCTED && r.boxAt != null) return
        // 构造方法里对象本身的分配：就是 this，不是语句
        if (ctorOwner != null && r.delegation == "alloc" && r.sig.owner == ctorOwner) return
        // 合并后的构造调用：结果就是那次分配的结果
        val resultSite = if (r.delegation == "init") r.allocation!! else st.site
        val result = names.keys.firstOrNull { it.def is Expr.CallResult && (it.def as Expr.CallResult).call === resultSite &&
            (it.def as Expr.CallResult).loc == (if (r.sig.returnType in FLOATS && r.delegation == null) abi.fpRetLoc else abi.intRetLoc) }
        val text = callText(r)
        val resultType = if ((r.delegation == "init" && r.sig.name == "<init>") || r.delegation == "inlined-box") r.sig.owner else if (r.delegation == "inlined-concat") "java.lang.String" else r.sig.returnType
        if (result != null) out.add(JStmt.Assign(names.getValue(result), convert(text, resultType, types.getValue(result), null)))
        // 没人用的分配(比如只为初始化字段而建的内部缓冲区)、没人用的异常对象不是 Java 语句
        else if (r.delegation == "alloc" || r.sig.owner == "<new>" || r.delegation?.startsWith("implicit-") == true) return
        else out.add(JStmt.Eval(text))
    }

    private inner class Emitter : Structurer.Emitter {
        override fun body(node: Long): List<JStmt> {
            val saved = currentBlock
            currentBlock = node
            try { return body0(node) } finally { currentBlock = saved }
        }

        private fun body0(node: Long): List<JStmt> {
            val out = ArrayList<JStmt>()
            val b = ssa.blocks.getValue(node)
            for (st in b.stmts) when (st) {
                is Stmt.Assign -> {
                    val v = st.value
                    if (v !in names || v.def is Expr.CallResult) continue
                    out.add(JStmt.Assign(names.getValue(v), try { render(v.def!!, types.getValue(v)) } catch (u: Unsupported) {
                        if (System.getenv("NIA_CORE_TRACE") == "1") io.vlinx.logging.Logger.INFO("render-fail ${v.name}:${types[v]} = ${v.def}"); throw u }))
                }
                is Stmt.Call -> {
                    val r = calls[st.site] ?: continue
                    if (r.delegation in setOf("monitor-enter", "monitor-exit")) {
                        out.add(JStmt.Monitor(r.delegation == "monitor-enter", st.site.address,
                            render(r.args.single(), "java.lang.Object")))
                        continue
                    }
                    // 与构造调用合并的分配、内联装箱的分配：由构造处输出
                    if (r.delegation == "alloc-merged" || r.delegation == "dropped") continue
                    // 抛出：在出口(或去往处理块的边上)输出
                    if (r.delegation in THROWING) continue
                    val exName = exceptionNames[st.site]
                    if (exName != null) {
                        val inner = ArrayList<JStmt>()
                        emitCall(st, r, inner)
                        // 每次执行前清空：同一处调用在循环里再次执行时，不能沿用上一轮捕获的异常
                        out.add(JStmt.Assign(exName, "null"))
                        out.add(JStmt.Try(inner, "java.lang.Throwable", "t$exName", listOf(JStmt.Assign(exName, "t$exName"))))
                        continue
                    }
                    if (declaresCheckedException(r.sig)) {
                        val inner = ArrayList<JStmt>()
                        emitCall(st, r, inner)
                        if (inner.isNotEmpty()) {
                            val tVar = "nia\$ex_${st.site.address.toString(16)}"
                            out.add(JStmt.Try(inner, "java.lang.Throwable", tVar, listOf(JStmt.Throw("nia\$sneakyThrow($tVar)"))))
                        }
                        continue
                    }
                    emitCall(st, r, out)
                }
                is Stmt.Store -> {
                    if (threadMemory(st.target)) continue
                    // 内联装箱的构造写入：在这里给分配结果赋值
                    val box = calls.values.firstOrNull { it.delegation in CONSTRUCTED && it.boxAt === st }
                    if (box != null) {
                        val result = names.keys.firstOrNull { it.def is Expr.CallResult && (it.def as Expr.CallResult).call === box.site &&
                            (it.def as Expr.CallResult).loc == abi.intRetLoc }
                        val text = callText(box)
                        val boxType = if (box.delegation == "inlined-concat" || box.delegation == "inlined-string") "java.lang.String" else box.sig.owner
                        if (result != null) out.add(JStmt.Assign(names.getValue(result), convert(text, boxType, types.getValue(result), null)))
                        else if (box.delegation == "alloc-reflected") out.add(JStmt.Eval(text))
                        continue
                    }
                    out.addAll(store(st))
                }
                is Stmt.Intrinsic -> throw Unsupported("intrinsic ${st.name}")
                else -> {}
            }
            return out
        }

        override fun terminator(node: Long): Structurer.Term {
            val saved = currentBlock
            currentBlock = node
            try { return terminator0(node) } finally { currentBlock = saved }
        }

        private fun terminator0(node: Long): Structurer.Term {
            val b = ssa.blocks.getValue(node)
            forced[node]?.let { return Structurer.Term.Goto(it) }
            return when (val last = b.stmts.lastOrNull()) {
                is Stmt.Branch -> Structurer.Term.Cond(cond(last.cond), last.taken, last.fallthrough)
                // 构造方法不返回值(工厂返回的就是 this)
                is Stmt.Return -> Structurer.Term.Exit(listOf(JStmt.Return(when (if (ctorOwner != null) "void" else self.returnType) {
                    "void" -> null
                    "double", "float" -> render(last.env[abi.fpRetLoc] ?: throw Unsupported("return value"), self.returnType)
                    else -> render(last.env[abi.intRetLoc] ?: throw Unsupported("return value"), self.returnType)
                })))
                is Stmt.Terminate -> {
                    // 抛出：本方法有处理块就去处理块(异常对象在处理块的 phi 上)，否则 throw 出方法
                    val call = b.stmts.lastOrNull { it is Stmt.Call } as? Stmt.Call ?: throw Unsupported("terminate at 0x${last.address.toString(16)}")
                    val r = calls[call.site]?.takeIf { it.delegation in THROWING } ?: throw Unsupported("terminate at 0x${last.address.toString(16)}")
                    call.site.handlers.singleOrNull()?.let { h -> return Structurer.Term.Goto(h) }
                    // 没有处理块却还有后继：异常边没认出来，不能当作抛出方法
                    if (succ(node).isNotEmpty() || b.succ.isNotEmpty()) throw Unsupported("throw at 0x${call.site.address.toString(16)} has successors ${b.succ.map { it.toString(16) }} but no handler (${call.site.handlers})")
                    val (text, type) = caught(Expr.Caught(call.site), null)
                    Structurer.Term.Exit(listOf(JStmt.Throw(throwText(text, type))))
                }
                else -> {
                    val tc = SsaBuilder.trailingCall(b) ?: return Structurer.Term.Goto(succ(node).singleOrNull() ?: throw Unsupported("block 0x${node.toString(16)} has no single successor"))
                    val h = tc.site.handlers.singleOrNull()
                    val ex = exceptionNames[tc.site]
                    if (h != null && ex != null) {
                        val normal = succ(node).singleOrNull { it != h } ?: throw Unsupported("call with exception edge has no normal successor")
                        Structurer.Term.Cond("$ex != null", h, normal)
                    } else Structurer.Term.Goto(succ(node).singleOrNull() ?: throw Unsupported("block 0x${node.toString(16)} has no single successor"))
                }
            }
        }

        override fun edge(from: Long, to: Long): List<JStmt> {
            // Phi inputs are evaluated on the predecessor's path. A field read
            // inlined into an edge move still needs its dominating type guards.
            val saved = currentBlock
            val savedEdge = currentEdge
            currentBlock = from
            currentEdge = Pair(from, to)
            try { return edge0(from, to) } finally { currentBlock = saved; currentEdge = savedEdge }
        }

        private fun edge0(from: Long, to: Long): List<JStmt> {
            val phis = ssa.blocks.getValue(to).phis.filter { it in names }
            if (phis.isEmpty()) return emptyList()
            val values = phis.map { p -> p to render(p.phiInputs!![from] ?: throw Unsupported("phi input"), types.getValue(p)) }
                .filter { (p, text) -> text != names.getValue(p) }
            if (values.size <= 1) return values.map { (p, text) -> JStmt.Assign(names.getValue(p), text) }
            // 并行赋值：先全部求值到临时变量
            val temps = values.map { (p, text) -> Triple(p, "t${temp++}", text) }
            return temps.map { (p, t, text) -> JStmt.Declare(sourceType(types.getValue(p)), t, text) } +
                temps.map { (p, t, _) -> JStmt.Assign(names.getValue(p), t) }
        }
    }

    // ---------------------------------------------------------------- java.lang.String 内部字段

    /** String 的字段布局：value(压缩引用)在 +4，coder(字节)在 +12。优先用本方法里的字符串字面量核验，否则用镜像堆里的 String 实例一次性核验。 */
    private val stringLayoutVerified: Boolean by lazy {
        val literals = ArrayList<Long>()
        fun scan(e: Expr?) { if (e != null) SsaBuilder.rewrite(e) { n ->
            val x = stripAll(n)
            if (x is Expr.Binary && x.op == BinOp.ADD && stripAll(x.a).let { it is Expr.Entry && it.loc == abi.heapBaseLoc } && stripAll(x.b) is Expr.Const) {
                val off = (stripAll(x.b) as Expr.Const).value
                if (off > 0L && off < binary.getHeapEndOffset() && (off and 7L) == 0L &&
                    binary.heapObjectClassName(off) == "java.lang.String" &&
                    binary.getInstanceFromHeap(off)?.value is StringInstanceInfo
                ) literals.add(off)
            }
            null } }
        for (v in ssa.values) { scan(v.def); v.phiInputs?.values?.forEach(::scan) }
        for (b in ssa.blocks.values) for (st in b.stmts) if (st is Stmt.Call) st.site.env.values.forEach(::scan)
        if (literals.isNotEmpty()) {
            literals.all { off ->
                val text = (binary.getInstanceFromHeap(off)?.value as StringInstanceInfo).value
                val array = (binary.readIntFromHeap(off + 4).toLong() and 0xffffffffL) * 8
                val coder = binary.readIntFromHeap(off + 12) and 0xff
                val length = binary.readIntFromHeap(array + 4)
                val ok = coder == 0 && length == text.length || coder == 1 && length == text.length * 2
                if (System.getenv("NIA_SIG_DEBUG") == "1") io.vlinx.logging.Logger.INFO("string-layout \"$text\" coder=$coder length=$length ok=$ok")
                ok
            }
        } else {
            verifyBinaryStringLayout(binary)
        }
    }

    private fun isStringRef(base: Expr, type: String): Boolean =
        type == "java.lang.String" || guardedType(base, type) == "java.lang.String"

    private fun castIfGuardedString(base: Expr, text: String, type: String): String =
        if (type == "java.lang.String") text else "((java.lang.String) ${paren(text)})"

    /** String 内部 final 字段的读取(value 引用、coder、value 数组长度、解码后的 value 数组基址) */
    private fun stringInternal(e: Expr): Boolean {
        val stripped = stripAll(e)
        if (stripped is Expr.Binary && stripped.op == BinOp.ADD &&
            stripAll(stripped.a).let { it is Expr.Entry && it.loc == abi.heapBaseLoc }
        ) {
            val mul = stripAll(stripped.b) as? Expr.Binary
            if (mul != null && mul.op == BinOp.MUL && stripAll(mul.b) == Expr.Const(8, 8) &&
                stringFieldBase(stripped) && stringLayoutVerified
            ) return true
        }
        val x = peel(e, 1)
        if (x !is Expr.Load) return false
        if (stringValueLength(x) != null || stringCoder(x) != null) return true
        val a = address(x.address) ?: return false
        val (_, type) = refOf(a) ?: return false
        return x.width == 4 && a.index == null && a.offset == 4L && isStringRef(a.base, type) && stringLayoutVerified
    }

    /** r14 + load4[s + 4]*8：String s 的 value 数组 */
    private fun stringFieldBase(decoded: Expr.Binary): Boolean {
        val mul = stripAll(decoded.b) as? Expr.Binary ?: return false
        val field = stripAll(mul.a).let { if (it is Expr.Ext && !it.signed) stripAll(it.a) else it } as? Expr.Load ?: return false
        val fa = address(field.address) ?: return false
        val (_, type) = refOf(fa.base) ?: return false
        return fa.index == null && fa.offset == 4L && field.width == 4 && isStringRef(fa.base, type)
    }

    /** load4[s + 4] 解码后的 value 数组的长度：返回字符串 s 的文本 */
    private fun stringValueLength(e: Expr): String? = stringValueLengthField(e)?.second

    private fun stringValueLengthField(e: Expr): Pair<Expr, String>? {
        val l = peel(e, 4) as? Expr.Load ?: return null
        if (l.width != 4) return null
        val arr = address(l.address) ?: return null
        if (arr.index != null || arr.offset != 4L) return null
        // 基址是 r14 + (load4[s + 4] << 3)
        val b = stripAll(arr.base)
        if (b !is Expr.Binary || b.op != BinOp.ADD) return null
        val mul = stripAll(b.b) as? Expr.Binary ?: return null
        if (stripAll(b.a).let { !(it is Expr.Entry && it.loc == abi.heapBaseLoc) } || mul.op != BinOp.MUL || stripAll(mul.b) != Expr.Const(8, 8)) return null
        val field = stripAll(mul.a).let { if (it is Expr.Ext && !it.signed) stripAll(it.a) else it } as? Expr.Load ?: return null
        val fa = address(field.address) ?: return null
        if (fa.index != null || fa.offset != 4L || field.width != 4) return null
        val (text, type) = refOf(fa.base) ?: return null
        return if (isStringRef(fa.base, type) && stringLayoutVerified) fa.base to castIfGuardedString(fa.base, text, type) else null
    }

    /** load1s[s + 12]：字符串 s 的 coder */
    private fun stringCoder(e: Expr): String? = stringCoderField(e)?.second

    private fun stringCoderField(e: Expr): Pair<Expr, String>? {
        val l = peel(e, 1) as? Expr.Load ?: return null
        if (l.width != 1) return null
        val a = address(l.address) ?: return null
        if (a.index != null || a.offset != 12L) return null
        val (text, type) = refOf(a) ?: return null
        return if (isStringRef(a.base, type) && stringLayoutVerified) a.base to castIfGuardedString(a.base, text, type) else null
    }

    /**
     * 内联的 Integer.valueOf 的缓存分支：load4[r14 + K + i*4] 读的是镜像堆里 Integer[] 缓存的第 i + j 个元素。
     * 从堆里核对：K 处往回确有 Integer[] 数组，第 k 个元素的值字段都等于 k - j。成立时这次读取就是 Integer.valueOf(i)。
     */
    private val integerCacheMemo = HashMap<Long, Boolean>()
    private fun integerCacheIndex(l: Expr.Load): Expr? {
        if (l.width != 4) return null
        val terms = ArrayList<Expr>()
        fun flatten(x0: Expr) { val x = stripUse(x0); if (x is Expr.Binary && x.op == BinOp.ADD) { flatten(x.a); flatten(x.b) } else terms.add(x) }
        flatten(l.address)
        if (terms.size != 3) return null
        if (terms.none { it is Expr.Entry && it.loc == abi.heapBaseLoc }) return null
        val k = terms.firstNotNullOfOrNull { it as? Expr.Const }?.value ?: return null
        val scaled = terms.firstOrNull { it is Expr.Binary && it.op == BinOp.MUL && stripUse(it.b) == Expr.Const(4, 8) } as? Expr.Binary ?: return null
        val ok = integerCacheMemo.getOrPut(k) { integerCacheAt(k) }
        return if (ok) scaled.a else null
    }

    private fun integerCacheAt(k: Long): Boolean = try {
        (0..1024).any { j ->
            val arr = k - 8 - 4L * j
            val info = if (arr > 0) binary.getInstanceFromHeap(arr)?.value as? io.vlinx.image.analyzer.ir0.analysis.data.instance.InstanceInfo else null
            if (info == null || !info.className.contains("Integer") || !(info.className.startsWith("[") || info.className.endsWith("[]"))) return@any false
            val length = binary.readIntFromHeap(arr + 4)
            if (length <= j || length > 65536) return@any false
            val elems = (0 until length).map { i -> (binary.readIntFromHeap(arr + 8 + 4L * i).toLong() and 0xffffffffL) * 8 }
            listOf(4L, 8L, 12L, 16L).any { f -> elems.withIndex().all { (i, ref) -> ref != 0L && binary.readIntFromHeap(ref + f) == i - j } }
        }
    } catch (t: Throwable) { false }

    // ---------------------------------------------------------------- 浮点

    private val FLOATS = setOf("double", "float")
    /** A zeroed vector copied into a scalar lane carries positive-zero bits, not a double-valued cast. */
    private fun scalarZeroBits(e: Expr): Boolean {
        if (e.width !in setOf(4, 8)) return false
        var x = e
        val seen = HashSet<SsaValue>()
        while (true) x = when (x) {
            is Expr.Use -> if (seen.add(x.value)) x.value.def ?: return false else return false
            is Expr.Trunc -> x.a
            is Expr.Ext -> x.a
            is Expr.Const -> return x.value == 0L
            else -> return false
        }
    }

    private fun floatType(width: Int) = if (width == 4) "float" else "double"
    private fun floatWidth(t: String) = if (t == "float") 4 else 8
    /** 不能直接写成 Java 运算、要按求值核验还原成 Math 函数的种类 */
    private val IDIOM_KINDS = setOf("blendv", "max", "min", "and", "andn", "or", "xor", "round0", "round1", "round2", "round3") +
        listOf("eq", "lt", "le", "unord", "neq", "nlt", "nle", "ord").map { "cmp$it" }

    /** 常量池里的常量(可经 xmm 低位写入)：任何位置读都一样 */
    private fun constantPoolLoad(e: Expr?): Boolean {
        var x = e ?: return false
        while (true) x = when (x) { is Expr.Insert -> x.b; is Expr.Trunc -> x.a; is Expr.Ext -> if (x.width == 16 && !x.signed) x.a else break; else -> break }
        return x is Expr.Load && stripAll(x.address) is Expr.Const
    }

    private fun idiomPart(e: Expr): Boolean {
        var x = e
        while (true) x = when (x) { is Expr.Insert -> x.b; is Expr.Trunc -> x.a; is Expr.Ext -> if (x.width == 16 && !x.signed) x.a else break; else -> break }
        return x is Expr.Float && x.kind in IDIOM_KINDS
    }

    private fun floatLiteral(bits: Long, want: String): String = if (want == "float") {
        val f = java.lang.Float.intBitsToFloat(bits.toInt())
        when { f.isNaN() -> "Float.NaN"; f == Float.POSITIVE_INFINITY -> "Float.POSITIVE_INFINITY"; f == Float.NEGATIVE_INFINITY -> "Float.NEGATIVE_INFINITY"; else -> "${f}f" }
    } else {
        val d = java.lang.Double.longBitsToDouble(bits)
        when { d.isNaN() -> "Double.NaN"; d == Double.POSITIVE_INFINITY -> "Double.POSITIVE_INFINITY"; d == Double.NEGATIVE_INFINITY -> "Double.NEGATIVE_INFINITY"
            else -> d.toString().let { if (d < 0 || it.startsWith("-")) "($it)" else it } }
    }

    /** Integer consumers may read the same constant pool as floating-point instructions. */
    private fun integerConstant(l: Expr.Load, want: String): String? {
        if (want !in setOf("int", "long", "short", "byte", "char", "boolean") || l.width !in setOf(1, 2, 4, 8)) return null
        val addr = (stripAll(l.address) as? Expr.Const)?.value ?: return null
        if (!binary.isReadOnlyMemory(addr, l.width)) return null
        return constantBits(addr, l.width)?.let { literal(it, want, l.width) }
    }

    /** 常量池里的浮点常量(rip 相对地址的装载) */
    private fun floatConstant(l: Expr.Load, want: String): String {
        val addr = (stripAll(l.address) as Expr.Const).value
        val bits = constantBits(addr, l.width) ?: throw Unsupported("floating constant at 0x${addr.toString(16)}")
        return convert(floatLiteral(bits, floatType(l.width)), floatType(l.width), want, null)
    }

    /** 写入的常量值的字节(小端)：立即数，或从常量池整块读出的值(经 Insert 写入向量寄存器) */
    private fun constStoreBytes(v: Expr, width: Int): ByteArray? {
        val x = stripAll(v)
        if (x is Expr.Const && width <= 8) return ByteArray(width) { i -> (x.value ushr (8 * i)).toByte() }
        var y: Expr = x
        while (y is Expr.Insert && y.b.width >= width) y = stripAll(y.b)
        if (y is Expr.Trunc) y = stripAll(y.a)
        if (y is Expr.Const && y.width >= width && y.value in setOf(0L, -1L)) {
            val byte = y.value.toByte()
            return ByteArray(width) { byte }
        }
        val l = y as? Expr.Load ?: return null
        if (l.width < width) return null
        val addr = (stripAll(l.address) as? Expr.Const)?.value ?: return null
        return try { binary.readMemory(addr, width) } catch (t: Throwable) { null }
    }

    private fun constantBits(addr: Long, width: Int): Long? = try {
        val data = binary.readMemory(addr, width)
        var v = 0L
        for (i in 0 until width) v = v or ((data[i].toLong() and 0xff) shl (8 * i))
        v
    } catch (t: Throwable) { null }

    private fun renderFloat(x: Expr.Float, want: String): String {
        val t = floatType(x.width)
        fun arg(i: Int, type: String = t) = paren(render(x.args[i], type))
        val (text, type) = when (x.kind) {
            "add" -> "(${arg(0)} + ${arg(1)})" to t
            "sub" -> "(${arg(0)} - ${arg(1)})" to t
            "mul" -> "(${arg(0)} * ${arg(1)})" to t
            "div" -> "(${arg(0)} / ${arg(1)})" to t
            "sqrt" -> (if (t == "float") "((float) Math.sqrt(${render(x.args[0], t)}))" else "Math.sqrt(${render(x.args[0], t)})") to t
            "neg" -> "(-${arg(0)})" to t
            "abs" -> "Math.abs(${render(x.args[0], t)})" to t
            "i2f" -> { val it0 = if (x.args[0].width == 8 && !holdsInt(x.args[0])) "long" else "int"; "(($t) ${paren(render(x.args[0], it0))})" to t }
            // Java 的强制转换语义(NaN → 0、溢出取极值)；Graal 为此补的修正代码对 Java 的结果不起作用
            "f2i" -> { val it1 = intType(x.width); "(($it1) ${paren(render(x.args[0], floatType(x.args[0].width)))})" to it1 }
            "f2f" -> "(($t) ${paren(render(x.args[0], floatType(x.args[0].width)))})" to t
            else -> (floatIdiom(x) ?: throw Unsupported("floating ${x.kind}: ${deep(x)}")) to t
        }
        return convert(text, type, want, null)
    }

    /**
     * ucomisd a, b：大于 A、大于等于 AE 在无序(NaN)时为假，与 Java 相同；
     * 等于 E、小于 B、小于等于 BE 在无序时为真，要写成对应 Java 比较的否定。
     */
    private fun floatCond(e: Expr): String? {
        val c = stripUse(e) as? Expr.Cond ?: return null
        val flags = stripUse(c.flags) as? Expr.Flags ?: return null
        if (flags.kind != FlagKind.FCMP && flags.kind != FlagKind.ARM_FCMP) return null
        val t = floatType(flags.operandWidth)
        val a = paren(render(flags.a, t)); val b = paren(render(flags.b, t))
        if (flags.kind == FlagKind.ARM_FCMP) {
            return when (c.cc) {
                Cc.E -> "$a == $b"
                Cc.NE -> "$a != $b"
                Cc.G -> "$a > $b"
                Cc.GE -> "$a >= $b"
                Cc.L -> "!($a >= $b)"
                Cc.LE -> "!($a > $b)"
                Cc.B, Cc.S -> "$a < $b"
                Cc.AE, Cc.NS -> "!($a < $b)"
                Cc.BE -> "$a <= $b"
                Cc.A -> "!($a <= $b)"
                Cc.O -> "($a != $a || $b != $b)"
                Cc.NO -> "($a == $a && $b == $b)"
                else -> throw Unsupported("floating condition ${c.cc}")
            }
        }
        return when (c.cc) {
            Cc.A -> "$a > $b"; Cc.AE -> "$a >= $b"
            Cc.B -> "!($a >= $b)"; Cc.BE -> "!($a > $b)"
            Cc.E -> "!($a < $b || $a > $b)"; Cc.NE -> "($a < $b || $a > $b)"
            Cc.P -> "($a != $a || $b != $b)"; Cc.NP -> "($a == $a && $b == $b)"
            else -> throw Unsupported("floating condition ${c.cc}")
        }
    }

    /**
     * Math 函数的降级序列：把表达式里不属于降级序列的子表达式当作输入(至多两个)，
     * 用 NaN、±0、无穷与普通数实际求值，与候选 Math 函数逐一比对，唯一一致才还原。
     */
    private fun floatIdiom(root: Expr.Float): String? {
        val w = root.width
        val leaves = ArrayList<Expr>()
        fun collect(e: Expr) {
            val x = if (e is Expr.Use && e.value !in names && e.value.def != null) e.value.def!! else e
            when {
                x is Expr.Float && x.kind in IDIOM_KINDS -> x.args.forEach(::collect)
                x is Expr.Insert && x.width == 16 -> collect(x.b)
                x is Expr.Trunc && x.a.let { a -> stripAll(a).let { it is Expr.Insert || it is Expr.Float } } -> collect(x.a)
                x is Expr.Const -> {}
                x is Expr.Load && stripAll(x.address) is Expr.Const -> {}
                else -> if (leaves.none { it == e }) leaves.add(e)
            }
        }
        collect(root)
        if (leaves.isEmpty() || leaves.size > 2) return null
        // XOR masks can cancel after loop unrolling. Prove the identity from
        // the bits and one input occurrence, including signed zero/NaN bits.
        // Do not infer identity merely from the finite Math probe values.
        fun xorForm(e: Expr): Pair<Int, Long>? {
            if (e == leaves.singleOrNull()) return 1 to 0L
            return when (val x = stripUse(e)) {
                is Expr.Insert -> if (x.b.width >= w) xorForm(x.b) else null
                is Expr.Trunc -> if (x.width == w) xorForm(x.a) else null
                is Expr.Const -> if (x.width >= w) 0 to if (w == 4) x.value and 0xffffffffL else x.value else null
                is Expr.Load -> {
                    val addr = (stripAll(x.address) as? Expr.Const)?.value ?: return null
                    if (x.width < w || !binary.isReadOnlyMemory(addr, w)) null
                    else constantBits(addr, w)?.let { 0 to it }
                }
                is Expr.Float -> if (x.kind == "xor" && x.width == w) {
                    val a = xorForm(x.args[0]) ?: return null
                    val b = xorForm(x.args[1]) ?: return null
                    (a.first + b.first) to (a.second xor b.second)
                } else null
                else -> null
            }
        }
        if (leaves.size == 1 && root.kind == "xor" && xorForm(root) == (1 to 0L))
            return render(leaves.single(), floatType(w))
        // 常量池里的常量也可能是实参(Math.max(x, 1.5))
        val constants = ArrayList<Expr.Load>()
        fun consts(e: Expr) { SsaBuilder.rewrite(e) { n ->
            if (n is Expr.Load && stripAll(n.address) is Expr.Const && constants.none { it.address == n.address }) constants.add(n)
            if (n is Expr.Use && n.value !in names && n.value.def != null && leaves.none { it == n }) consts(n.value.def!!)
            null } }
        consts(root)
        fun eval(e: Expr, env: Map<Expr, Long>): Long? {
            env[e]?.let { return it }
            val x = if (e is Expr.Use && e.value !in names && e.value.def != null) e.value.def!! else e
            if (x !== e) env[x]?.let { return it }
            fun d(v: Long) = if (w == 4) java.lang.Float.intBitsToFloat(v.toInt()).toDouble() else java.lang.Double.longBitsToDouble(v)
            fun bits(v: Double) = if (w == 4) java.lang.Float.floatToRawIntBits(v.toFloat()).toLong() and 0xffffffffL else java.lang.Double.doubleToRawLongBits(v)
            val mask = if (w == 4) 0xffffffffL else -1L
            return when (x) {
                is Expr.Const -> x.value and mask
                is Expr.Load -> constantBits((stripAll(x.address) as? Expr.Const)?.value ?: return null, w)
                is Expr.Insert -> eval(x.b, env)
                is Expr.Trunc -> eval(x.a, env)?.let { it and mask }
                is Expr.Float -> {
                    val a = x.args.map { eval(it, env) ?: return null }
                    when (x.kind) {
                        "max" -> if (d(a[0]) > d(a[1])) a[0] else a[1]
                        "min" -> if (d(a[0]) < d(a[1])) a[0] else a[1]
                        "blendv" -> if ((if (w == 4) (a[2] shr 31) and 1L else (a[2] ushr 63)) != 0L) a[1] else a[0]
                        "and" -> a[0] and a[1]; "andn" -> a[0].inv() and a[1] and mask; "or" -> a[0] or a[1]; "xor" -> (a[0] xor a[1]) and mask
                        "round0" -> bits(Math.rint(d(a[0]))); "round1" -> bits(Math.floor(d(a[0]))); "round2" -> bits(Math.ceil(d(a[0])))
                        "round3" -> bits(d(a[0]).let { if (it < 0) Math.ceil(it) else Math.floor(it) })
                        "sqrt" -> bits(Math.sqrt(d(a[0])))
                        "add" -> bits(d(a[0]) + d(a[1])); "sub" -> bits(d(a[0]) - d(a[1])); "mul" -> bits(d(a[0]) * d(a[1])); "div" -> bits(d(a[0]) / d(a[1]))
                        else -> if (x.kind.startsWith("cmp")) {
                            val p = d(a[0]); val q = d(a[1]); val un = p.isNaN() || q.isNaN()
                            val r = when (x.kind.removePrefix("cmp")) { "eq" -> !un && p == q; "lt" -> !un && p < q; "le" -> !un && p <= q; "unord" -> un
                                "neq" -> un || p != q; "nlt" -> un || !(p < q); "nle" -> un || !(p <= q); "ord" -> !un; else -> return null }
                            if (r) mask else 0L
                        } else return null
                    }
                }
                else -> null
            }
        }
        val specials = listOf(Double.NaN, 0.0, -0.0, Double.POSITIVE_INFINITY, Double.NEGATIVE_INFINITY, 1.5, -1.5, 2.5, -2.5, 3.0, 1e300, -1e-300, 0.49999999999999994, 4.5, -7.0)
        fun bits(v: Double) = if (w == 4) java.lang.Float.floatToRawIntBits(v.toFloat()).toLong() and 0xffffffffL else java.lang.Double.doubleToRawLongBits(v)
        fun d(v: Long) = if (w == 4) java.lang.Float.intBitsToFloat(v.toInt()).toDouble() else java.lang.Double.longBitsToDouble(v)
        fun same(p: Long, q: Long) = p == q || d(p).isNaN() && d(q).isNaN()
        val t = floatType(w)
        // 单个输入时，另一个实参可以是常量
        if (leaves.size == 1 && constants.isNotEmpty()) {
            for (c in constants) {
                val cv = d(constantBits((stripAll(c.address) as Expr.Const).value, w) ?: continue)
                for ((name, f) in listOf("Math.max" to { p: Double, q: Double -> Math.max(p, q) }, "Math.min" to { p: Double, q: Double -> Math.min(p, q) })) {
                    val ok = specials.all { v ->
                        val env = HashMap<Expr, Long>(); env[leaves[0]] = bits(v)
                        val got = eval(root, env) ?: return@all false
                        same(got, if (w == 4) bits(f(v, cv).toFloat().toDouble()) else bits(f(v, cv)))
                    }
                    if (ok) return "$name(${render(leaves[0], t)}, ${floatLiteral(bits(cv), t)})".let { if (t == "float") "((float) $it)" else it }
                }
            }
        }
        val hypotheses: List<Pair<String, (List<Double>) -> Double>> = if (leaves.size == 1) listOf(
            "Math.abs(#0)" to { v: List<Double> -> Math.abs(v[0]) }, "(-#0)" to { v -> -v[0] },
            "Math.floor(#0)" to { v -> Math.floor(v[0]) }, "Math.ceil(#0)" to { v -> Math.ceil(v[0]) }, "Math.rint(#0)" to { v -> Math.rint(v[0]) })
        else listOf("Math.max(#0, #1)" to { v: List<Double> -> Math.max(v[0], v[1]) }, "Math.max(#1, #0)" to { v -> Math.max(v[1], v[0]) },
            "Math.min(#0, #1)" to { v -> Math.min(v[0], v[1]) }, "Math.min(#1, #0)" to { v -> Math.min(v[1], v[0]) })
        val tuples = if (leaves.size == 1) specials.map { listOf(it) } else specials.flatMap { p -> specials.map { q -> listOf(p, q) } }
        val passing = hypotheses.filter { (_, f) ->
            tuples.all { vs ->
                val env = HashMap<Expr, Long>(); leaves.forEachIndexed { i, l -> env[l] = bits(vs[i]) }
                val got = eval(root, env) ?: return@all false
                val want0 = if (w == 4) bits(f(vs).toFloat().toDouble()) else bits(f(vs))
                same(got, want0)
            }
        }
        // max(a,b) 与 max(b,a) 行为相同，取第一个
        val chosen = passing.firstOrNull()?.first ?: return null
        return chosen.replace("#0", render(leaves[0], t)).let { if (leaves.size > 1) it.replace("#1", render(leaves[1], t)) else it }
            .let { if (t == "float" && it.startsWith("Math.")) "((float) $it)" else it }
    }

    // ---------------------------------------------------------------- 静态字段

    private val staticDecls = LinkedHashMap<String, String>()
    /**
     * 恢复出的静态字段只在一个类里声明(镜像里不记字段属于哪个类)：统一放在 main 所在的类，
     * 各处都用 类名.字段 引用。各自声明一份会变成几份互不相干的存储。
     */
    private val staticHome: String by lazy { StaticFields.mainOwner(binary) ?: self.owner }
    private fun staticRef(name: String) = "$staticHome.$name"
    private val staticTypes = HashMap<String, String>()

    /** r14 + C，C 落在静态字段数组里 */
    private fun staticOf(address: Expr, width: Int = 0): StaticFields.Field? {
        val terms = ArrayList<Expr>()
        fun flatten(x0: Expr) { val x = stripAll(x0); if (x is Expr.Binary && x.op == BinOp.ADD) { flatten(x.a); flatten(x.b) } else terms.add(x) }
        flatten(address)
        val base = terms.singleOrNull { it is Expr.Entry && it.loc == abi.heapBaseLoc } ?: return null
        val rest = terms.filter { it !== base }
        if (rest.isEmpty() || rest.any { it !is Expr.Const }) return null
        val c = rest.sumOf { (it as Expr.Const).value }
        return StaticFields.of(binary).locate(c, width)
    }

    private fun initialStaticReferenceType(f: StaticFields.Field): String? =
        when (val t = StaticFields.of(binary).initialType(f)) {
            "?" -> heapUserObject(f)?.second
            else -> t
        }

    /** Reference declarations combine image initial values with proven runtime stores. */
    private fun staticType(f: StaticFields.Field, width: Int): String {
        // Floating-use facts may arrive while this emitter collects fields.
        // Do not retain an earlier width-only integer declaration.
        val type = when (f.kind) {
            StaticFields.Kind.PRIMITIVE -> StaticFloatingFields.type(width, facts.staticFloatingWidths(f.offset), staticTypes[f.name])
                ?: throw Unsupported("conflicting static field widths ${f.name}: $width / ${facts.staticFloatingWidths(f.offset)}")
            StaticFields.Kind.OBJECT -> {
                initialStaticReferenceType(f)?.let { facts.recordStaticReference(f.offset, it) }
                val observed = facts.staticReferenceTypes(f.offset)
                if (observed.isEmpty()) {
                    if (StaticFields.of(binary).initialType(f) == "?") throw Unsupported("static field ${f.name} holds a non-literal object")
                    // Null image contents do not prove Object as a runtime type.
                    // Publishing that fallback while collecting facts would
                    // permanently widen returns and forwarded arguments before
                    // another block or method supplies the actual store type.
                    if (collectingFacts) return "?"
                    "java.lang.Object"
                } else ProgramFacts.common(binary, observed) ?: throw Unsupported("conflicting static reference types ${f.name}: $observed")
            }
        }
        if (f.kind == StaticFields.Kind.PRIMITIVE && staticTypes[f.name] == type) return type
        val init = heapUserObject(f)?.let { (obj, _) -> "nia\$obj_${obj.toString(16)}()" }
            ?: StaticFields.of(binary).initializer(f, if (f.kind == StaticFields.Kind.OBJECT) 4 else width, type)
            ?: throw Unsupported("static field ${f.name} initial value")
        staticTypes[f.name] = type
        staticDecls[f.name] = "public static ${sourceType(type)} ${f.name} = $init;"
        return type
    }

    /**
     * 静态字段里构建时建好的用户对象(有字段)：登记它，main 所在类里生成方法按堆里的字段值重建；
     * 同时按堆里的实际值登记代码访问过的那些字段的类型(对象从没被代码写过)。返回 (堆偏移, 类)。
     */
    private fun heapUserObject(f: StaticFields.Field): Pair<Long, String>? {
        if (f.kind != StaticFields.Kind.OBJECT) return null
        val obj = try { (binary.readIntFromHeap(f.offset).toLong() and 0xffffffffL) * 8 } catch (t: Throwable) { return null }
        if (obj == 0L) return null
        val cls = binary.heapObjectClassName(obj) ?: return null
        if (!Signatures.isUserClass(binary, cls) || Enums.of(binary).info(cls) != null || hubs.instanceSize(cls) == null) return null
        registerHeapObject(obj, cls)
        return obj to cls
    }

    private fun registerHeapObject(obj: Long, cls: String) {
        facts.recordHeapObject(obj, cls)
        facts.recordNoArgNew(cls, StaticFields.mainOwner(binary) ?: self.owner)
        for ((off, w, ref) in facts.accessedFields(cls)) {
            val t = if (ref) {
                val k = try { (binary.readIntFromHeap(obj + off).toLong() and 0xffffffffL) * 8 } catch (t: Throwable) { continue }
                if (k == 0L) "const" else binary.heapObjectClassName(k)?.let { c -> if (c == "java.lang.String" || Signatures.isUserClass(binary, c)) c else null } ?: continue
            } else "const"
            fieldOwner(cls, off)?.let { facts.recordFieldStore(it, off, w, t) }
        }
    }

    /** trunc4((ref - r14) >>> 3)：压缩引用还原成引用；保持空值的写法 ref 为空 ? 0 : 压缩(ref) 也认 */
    private fun decompressed(e: Expr): Expr? {
        // 压缩值的低 32 位经零扩展、截断(不少于 4 字节)来回搬动都不变
        fun low(y0: Expr): Expr { var y = stripAll(y0); while (y is Expr.Trunc && y.width >= 4 || y is Expr.Ext && !y.signed) y = stripAll(if (y is Expr.Trunc) y.a else (y as Expr.Ext).a); return y }
        val s0 = low(e)
        if (s0 is Expr.Select) {
            val yes = stripAll(s0.yes); val no = stripAll(s0.no)
            if ((no as? Expr.Const)?.value == 0L) return decompressed(s0.yes)
            if ((yes as? Expr.Const)?.value == 0L) return decompressed(s0.no)
        }
        val x = s0
        if (!(x is Expr.Binary && (x.op == BinOp.SHR || x.op == BinOp.SAR) && stripAll(x.b) == Expr.Const(3, 8))) return null
        val sub = stripAll(x.a)
        if (!(sub is Expr.Binary && sub.op == BinOp.SUB && stripAll(sub.b).let { it is Expr.Entry && it.loc == abi.heapBaseLoc })) return null
        return sub.a
    }

    /** 剥掉不丢信息的扩展与截断(截断宽度不小于 keep 字节)，直到内存读取 */
    private fun peel(e: Expr, keep: Int): Expr {
        var x = stripAll(e)
        while (true) x = when {
            x is Expr.Ext -> stripAll(x.a)
            x is Expr.Trunc && x.width >= keep -> stripAll(x.a)
            else -> return x
        }
    }

    /** 数组元素写入：ref[index] = value；新分配对象的初始化写入(零状态)不产生语句 */
    private fun store(st: Stmt.Store): List<JStmt> {
        staticOf(st.target, st.width)?.let { f ->
            val type = staticType(f, st.width)
            val text = if (f.kind == StaticFields.Kind.OBJECT) {
                compressedValue(st.value, type)
            } else if (type in FLOATS) StaticFloatingFields.fromBits(render(st.value, if (type == "float") "int" else "long"), type)
            else render(st.value, type)
            return listOf(JStmt.Assign(staticRef(f.name), text))
        }
        val a = address(st.target) ?: throw Unsupported("store address ${deep(st.target)}")
        val (ref, type) = refOf(a) ?: throw Unsupported("store base ${deep(a.base)}")
        if (!type.endsWith("[]")) {
            // Stores need the same dominating hub evidence as field reads.
            // Different implementations may use the same offset for unrelated
            // fields, so the interface's static type cannot choose the layout.
            val receiverType = guardedType(a.base, type) ?: type
            val receiver = if (receiverType == type) ref else "((${sourceType(receiverType)}) $ref)"
            val userObject = Signatures.isUserClass(binary, receiverType)
            if (if (userObject) objectZeroInit(st, a) else freshObject(a.base) && zeroState(st.value)) return emptyList()
            if (a.index == null && (RuntimeDependencies.contains(binary, receiverType) ||
                    ((hubs.isInterface(receiverType) == true || hubs.isAbstract(receiverType) == true) &&
                        hubs.subtypes(receiverType).any { RuntimeDependencies.contains(binary, it.name) }))
            ) {
                val depFields = RuntimeDependencyFields.of(binary)
                val (effectiveOwner, field) = depFields.fieldAt(receiverType, a.offset, st.width)?.let { receiverType to it }
                    ?: depFields.uniqueSubtypeField(receiverType, a.offset, st.width, hubs)?.let { it.owner to it }
                    ?: (null to null)
                if (effectiveOwner != null && field != null) {
                    val valType = resolvedStoreValueType(st.value, field.descriptor)
                    depFields.pureSetter(effectiveOwner, a.offset, st.width, valType, ctorOwner ?: self.owner)?.let { setter ->
                        val paramType = setter.paramTypes.single()
                        val targetExpr = if (effectiveOwner == receiverType) paren(receiver) else "((${sourceType(effectiveOwner)}) ${paren(receiver)})"
                        val argText = when {
                            paramType == "boolean" && field.descriptor == "Ljava/lang/Boolean;" -> {
                                val k = (peel(st.value, 4) as? Expr.Const)?.value
                                val heapBool = if (k != null && k > 0L) {
                                    PlatformStaticFactories.readHeapBoolean(binary, (k and 0xFFFF_FFFFL) shl 3)
                                } else null
                                heapBool?.toString() ?: "(${compressedValue(st.value, "java.lang.Boolean")}).booleanValue()"
                            }
                            isRef(paramType) -> compressedValue(st.value, paramType)
                            else -> render(st.value, paramType)
                        }
                        return listOf(JStmt.Eval("$targetExpr.${setter.methodName}($argText)"))
                    }
                }
                val storeCaller = ctorOwner ?: self.owner
                // Inline-stack-proved pure setter fallback: when GraalVM inlined every call to a pure
                // 1-field setter (e.g. `AbstractBeanDefinition.setRole`, `HttpSecurityConfiguration.set*`) so no standalone
                // symbol survived for field-offset proving, verify directly from `st.address`'s inline stack
                // paired with the exact JAR bytecode `aload_0; <x>load_1; putfield f; return`.
                val inlineStack = mapping.getInlineStack(st.address).orEmpty().ifEmpty {
                    // GraalVM only records inline stacks at safepoints/calls, not plain `mov` stores;
                    // when a normalizing setter (e.g. `DataBinder.setDisallowedFields`) called a static helper
                    // earlier in the same basic block or a dominating predecessor (across TLAB array allocation splits),
                    // recover the inlined setter frame from that nearest dominating non-SVM call.
                    var prevCall: Stmt.Call? = null
                    val blk = currentBlock?.let { ssa.blocks[it] }
                    val stIdx = blk?.stmts?.indexOfFirst { it === st } ?: -1
                    if (stIdx > 0) {
                        prevCall = blk!!.stmts.subList(0, stIdx).lastOrNull {
                            it is Stmt.Call && !it.site.target?.let(mapping::getMethodName).orEmpty().startsWith("com.oracle.svm.")
                        } as? Stmt.Call
                    }
                    if (prevCall == null && blk != null) {
                        var curDom = blk.idom
                        var hops = 0
                        while (curDom != null && hops++ < 6 && prevCall == null) {
                            val dBlk = ssa.blocks[curDom] ?: break
                            prevCall = dBlk.stmts.lastOrNull {
                                it is Stmt.Call && !it.site.target?.let(mapping::getMethodName).orEmpty().startsWith("com.oracle.svm.")
                            } as? Stmt.Call
                            val nextDom = dBlk.idom
                            if (nextDom == curDom) break
                            curDom = nextDom
                        }
                    }
                    prevCall?.let { c ->
                        mapping.getInlineStack(c.address + callSize).orEmpty().ifEmpty { mapping.getInlineStack(c.address).orEmpty() }
                    }.orEmpty()
                }
                if (inlineStack.isNotEmpty()) {
                    val inlineCandidates = ArrayList<Pair<io.vlinx.image.analyzer.codegen.PlatformBytecode.Method, io.vlinx.image.analyzer.codegen.PlatformBytecode.Member>>()
                    for (frame in inlineStack) {
                        if (!RuntimeDependencies.contains(binary, frame.className)) continue
                        if (!depFields.isSubclassOrSame(receiverType, frame.className)) continue
                        val ms = RuntimeDependencies.methods(binary, frame.className).orEmpty()
                        for (m in ms) {
                            if (m.name != frame.methodName) continue
                            if ((m.access and 0x0001) == 0 &&
                                !RuntimeDependencies.isMethodAccessible(binary, storeCaller, frame.className, m.name, m.descriptor)
                            ) continue
                            if (frame.sourceLineNumber > 0 && m.sourceLines.isNotEmpty() && frame.sourceLineNumber !in m.sourceLines) continue
                            val mem = RuntimeDependencyFields.pureSetterMember(frame.className, m)
                                ?: RuntimeDependencyFields.nullGuardedSetterMember(frame.className, m)
                                ?: RuntimeDependencyFields.fluentCheckedSetterMember(frame.className, m)
                                ?: run {
                                    // Single-field normalizing void setter (e.g. `DataBinder.setDisallowedFields(String...)`
                                    // which maps each element via static `canonicalPropertyName` and executes a sole `putfield` on `this`).
                                    val (ps, rt) = RuntimeDependencyFields.parseMethodDescriptor(m.descriptor) ?: return@run null
                                    if (rt != "void" || ps.size != 1 || m.hasExceptionHandlers) return@run null
                                    val ins = m.instructions
                                    if (ins.any { it.opcode in setOf(179, 182, 183, 185, 186) }) return@run null
                                    val solePut = ins.filter { it.opcode == 181 }.mapNotNull { it.member }.distinct().singleOrNull()
                                        ?.takeIf { it.owner == frame.className && RuntimeDependencyFields.descriptorType(it.descriptor) == ps[0] }
                                    solePut
                                } ?: continue
                            val w = RuntimeDependencyFields.storageWidth(mem.descriptor) ?: continue
                            if (w != st.width) continue
                            val pType = RuntimeDependencyFields.parseMethodDescriptor(m.descriptor)?.first?.singleOrNull() ?: continue
                            val valType = resolvedStoreValueType(st.value, mem.descriptor)
                            val fieldJavaType = RuntimeDependencyFields.descriptorType(mem.descriptor)
                            val isBoxedBool = fieldJavaType == "java.lang.Boolean" && pType == "boolean"
                            if (valType != null && !depFields.isAssignable(valType, pType) && !(isBoxedBool && valType == "java.lang.Boolean")) continue
                            inlineCandidates.add(m to mem)
                        }
                    }
                    val uniqueSetter = inlineCandidates.distinctBy { "${it.first.name}${it.first.descriptor}" }.singleOrNull()
                    if (uniqueSetter != null) {
                        val (setterM, mem) = uniqueSetter
                        val paramType = RuntimeDependencyFields.parseMethodDescriptor(setterM.descriptor)!!.first.single()
                        val targetExpr = paren(receiver)
                        val argText = when {
                            paramType == "boolean" && mem.descriptor == "Ljava/lang/Boolean;" -> {
                                val k = (peel(st.value, 4) as? Expr.Const)?.value
                                val heapBool = if (k != null && k > 0L) {
                                    PlatformStaticFactories.readHeapBoolean(binary, (k and 0xFFFF_FFFFL) shl 3)
                                } else null
                                heapBool?.toString() ?: "(${compressedValue(st.value, "java.lang.Boolean")}).booleanValue()"
                            }
                            isRef(paramType) -> compressedValue(st.value, paramType)
                            else -> render(st.value, paramType)
                        }
                        return listOf(JStmt.Eval("$targetExpr.${setterM.name}($argText)"))
                    }
                }
                // Autowired-lambda-proved pure setter fallback: when Spring AOT's `AutowiredMethodArgumentsResolver.forMethod(methodName, ...)`
                // paired `self.owner` with `methodName` and GraalVM inlined the pure 1-field setter directly into the lambda body.
                val awMethodName = facts.autowiredMethodsForLambda(self.owner).singleOrNull()
                if (awMethodName != null && RuntimeDependencies.contains(binary, receiverType)) {
                    val awCandidates = ArrayList<Pair<io.vlinx.image.analyzer.codegen.PlatformBytecode.Method, io.vlinx.image.analyzer.codegen.PlatformBytecode.Member>>()
                    for (c in hubs.superChain(receiverType)) {
                        if (!RuntimeDependencies.contains(binary, c)) continue
                        for (m in RuntimeDependencies.methods(binary, c).orEmpty()) {
                            if (m.name != awMethodName) continue
                            if ((m.access and 0x0001) == 0 &&
                                !RuntimeDependencies.isMethodAccessible(binary, storeCaller, c, m.name, m.descriptor)
                            ) continue
                            val mem = RuntimeDependencyFields.pureSetterMember(c, m)
                                ?: RuntimeDependencyFields.nullGuardedSetterMember(c, m)
                                ?: RuntimeDependencyFields.fluentCheckedSetterMember(c, m) ?: continue
                            val w = RuntimeDependencyFields.storageWidth(mem.descriptor) ?: continue
                            if (w != st.width) continue
                            val pType = RuntimeDependencyFields.parseMethodDescriptor(m.descriptor)?.first?.singleOrNull() ?: continue
                            val valType = resolvedStoreValueType(st.value, mem.descriptor)
                            if (valType != null && valType != "java.lang.Object" && !depFields.isAssignable(valType, pType)) continue
                            awCandidates.add(m to mem)
                        }
                    }
                    val uniqueAw = awCandidates.distinctBy { "${it.first.name}${it.first.descriptor}" }.singleOrNull()
                    if (uniqueAw != null) {
                        val (setterM, _) = uniqueAw
                        val paramType = RuntimeDependencyFields.parseMethodDescriptor(setterM.descriptor)!!.first.single()
                        val targetExpr = paren(receiver)
                        val argText = if (isRef(paramType)) compressedValue(st.value, paramType) else render(st.value, paramType)
                        return listOf(JStmt.Eval("$targetExpr.${setterM.name}($argText)"))
                    }
                }
                // Unique-field-type pure setter fallback: when a `--runtime-classpath` class has
                // exactly ONE instance field of width `st.width` assignable from the proved stored value type
                // (e.g. `LocaleChangeInterceptor.paramName: String` with `setParamName("lang")`),
                // and that field has a unique accessible pure setter, lift the store to that setter.
                if (RuntimeDependencies.contains(binary, receiverType) && st.width == 4) {
                    val vType = resolvedStoreValueType(st.value, "Ljava/lang/Object;")
                    if (vType != null && vType != "java.lang.Object" && isRef(vType)) {
                        val matchingFields = hubs.superChain(receiverType).flatMap { c ->
                            RuntimeDependencies.fields(binary, c).orEmpty()
                                .filter { (it.access and 0x0008) == 0 && RuntimeDependencyFields.storageWidth(it.descriptor) == st.width }
                                .mapNotNull { f ->
                                    val ft = RuntimeDependencyFields.descriptorType(f.descriptor) ?: return@mapNotNull null
                                    if (ft != "java.lang.Object" && depFields.isAssignable(vType, ft)) Triple(c, f.name, f.descriptor) else null
                                }
                        }
                        val soleField = matchingFields.singleOrNull()
                        if (soleField != null) {
                            val (fOwner, fName, fDesc) = soleField
                            val matchingSetters = hubs.superChain(receiverType).flatMap { c ->
                                RuntimeDependencies.methods(binary, c).orEmpty().mapNotNull { m ->
                                    if ((m.access and 0x0001) == 0 &&
                                        !RuntimeDependencies.isMethodAccessible(binary, storeCaller, c, m.name, m.descriptor)
                                    ) return@mapNotNull null
                                    val mem = RuntimeDependencyFields.pureSetterMember(c, m)
                                        ?: RuntimeDependencyFields.nullGuardedSetterMember(c, m)
                                        ?: RuntimeDependencyFields.fluentCheckedSetterMember(c, m) ?: return@mapNotNull null
                                    if (mem.owner == fOwner && mem.name == fName && mem.descriptor == fDesc) m else null
                                }
                            }.distinctBy { "${it.name}${it.descriptor}" }
                            val soleSetter = matchingSetters.singleOrNull()
                            if (soleSetter != null) {
                                val paramType = RuntimeDependencyFields.parseMethodDescriptor(soleSetter.descriptor)?.first?.singleOrNull()
                                if (paramType != null && isRef(paramType)) {
                                    val argText = compressedValue(st.value, paramType)
                                    return listOf(JStmt.Eval("${paren(receiver)}.${soleSetter.name}($argText)"))
                                }
                            }
                        }
                    }
                }
                // Bytecode-proved direct write to a source-accessible non-private field on a `--runtime-classpath` class
                // (e.g. Spring AOT `*__Autowiring` writing a same-package package-private field proved via
                // `AutowiredFieldValueResolver.forField(fieldName)`).
            }
            if (RuntimeDependencies.contains(binary, receiverType) || receiverType == "java.lang.Object") {
                val depFields = RuntimeDependencyFields.of(binary)
                val storeCaller = ctorOwner ?: self.owner
                run {
                    val afvrFieldNames = calls.values.mapNotNull { rc ->
                        if (rc.sig.owner == "org.springframework.beans.factory.aot.AutowiredFieldValueResolver" &&
                            rc.sig.name in setOf("forField", "forRequiredField") && rc.args.size == 1
                        ) {
                            (heapConstant(rc.args[0]) as? StringInstanceInfo)?.value
                        } else null
                    }.distinct()
                    val candidateOwners: List<String> = when {
                        RuntimeDependencies.contains(binary, receiverType) -> listOf(receiverType)
                        receiverType == "java.lang.Object" && afvrFieldNames.isNotEmpty() -> {
                            val pkg = storeCaller.substringBeforeLast('.', "")
                            RuntimeDependencies.classesInPackage(binary, pkg)
                        }
                        else -> emptyList()
                    }
                    if (candidateOwners.isNotEmpty()) {
                        data class FieldWriteCand(val owner: String, val fieldName: String, val fieldType: String, val descriptor: String)
                        val cands = ArrayList<FieldWriteCand>()
                        val callerPkg = storeCaller.substringBeforeLast('.', "")
                        for (candOwner in candidateOwners) {
                            if (!RuntimeDependencies.isSourceAccessible(binary, storeCaller, candOwner)) continue
                            val ownFields = RuntimeDependencies.fields(binary, candOwner).orEmpty().filter { (it.access and 0x0008) == 0 }
                            val knownAtOff = depFields.fieldAt(candOwner, a.offset, st.width)
                            val matchingFields = ownFields.filter { f ->
                                val isPrivate = (f.access and 0x0002) != 0
                                val isFinal = (f.access and 0x0010) != 0
                                val isPublic = (f.access and 0x0001) != 0
                                val samePkg = candOwner.substringBeforeLast('.', "") == callerPkg
                                if (isPrivate || isFinal || (!isPublic && !samePkg)) return@filter false
                                val fw = RuntimeDependencyFields.storageWidth(f.descriptor) ?: return@filter false
                                if (fw != st.width) return@filter false
                                val ft = RuntimeDependencyFields.descriptorType(f.descriptor) ?: return@filter false
                                val vt = resolvedStoreValueType(st.value, f.descriptor)
                                if (vt != null && !depFields.isAssignable(vt, ft)) return@filter false
                                if (knownAtOff != null) {
                                    f.name == knownAtOff.name
                                } else {
                                    // Unproved offset: only allow when this is the class's sole instance field at +4
                                    // (superclass Object has no fields) and fieldName is proved by AutowiredFieldValueResolver.
                                    a.offset == 4L && ownFields.size == 1 &&
                                        RuntimeDependencies.superClass(binary, candOwner) == "java.lang.Object" &&
                                        f.name in afvrFieldNames
                                }
                            }
                            for (f in matchingFields) {
                                val ft = RuntimeDependencyFields.descriptorType(f.descriptor) ?: continue
                                cands.add(FieldWriteCand(candOwner, f.name, ft, f.descriptor))
                            }
                        }
                        val uniqueField = cands.distinctBy { "${it.owner}.${it.fieldName}" }.singleOrNull()
                        if (uniqueField != null) {
                            val castRecv = if (receiverType == uniqueField.owner || depFields.isSubclassOrSame(receiverType, uniqueField.owner)) {
                                paren(receiver)
                            } else {
                                "((${RuntimeDependencies.sourceTypeName(binary, uniqueField.owner)}) ${paren(receiver)})"
                            }
                            val argText = if (isRef(uniqueField.fieldType)) compressedValue(st.value, uniqueField.fieldType) else render(st.value, uniqueField.fieldType)
                            return listOf(JStmt.Assign("$castRecv.${uniqueField.fieldName}", argText))
                        }
                    }
                }
            }
            // 用户代码写不到 JDK 类或外部运行时依赖类的内部字段：未匹配到纯 setter 时严格失败退出，不泄漏 .f_xx
            if (!Signatures.isUserClass(binary, receiverType) || RuntimeDependencies.contains(binary, receiverType))
                throw Unsupported("field store on $receiverType+${a.offset} at 0x${st.address.toString(16)} [未还原的内联外部调用: 写 $receiverType 的内部字段]")
            val ft = userField(receiverType, a) ?: throw Unsupported("field store on $receiverType+${a.offset} at 0x${st.address.toString(16)}: ${deep(st.value)}")
            if (elementWidth(ft) != st.width) throw Unsupported("store width ${st.width} into field of type $ft")
            val target = "${fieldReceiver(receiver, receiverType, a.offset)}.${Enums.of(binary).fieldName(receiverType, a.offset)}"
            return listOf(JStmt.Assign(target, if (isRef(ft)) compressedValue(st.value, ft) else render(st.value, ft)))
        }
        if (zeroInit(st, a)) return emptyList()
        val elem = elementType(type)
        val w = elementWidth(elem).toLong()
        // 数组初始化器：一次写入若干个相邻的基本类型元素(常量打包)，按元素拆开
        // 常量可以是立即数，也可以是从常量池整块读进向量寄存器再写出(16/32 字节)
        val packed = if (w < st.width && !isRef(elem)) constStoreBytes(st.value, st.width) else null
        if (packed != null && a.index == null && a.offset >= 8 && (a.offset - 8) % w == 0L && st.width % w == 0L) {
            val first = (a.offset - 8) / w
            return (0 until (st.width / w).toInt()).map { i ->
                var raw = 0L
                for (b in 0 until w.toInt()) raw = raw or ((packed[i * w.toInt() + b].toLong() and 0xff) shl (8 * b))
                val text = if (elem in FLOATS) floatLiteral(raw, elem) else literal(SsaBuilder.truncate(raw, w.toInt()), elem, w.toInt())
                JStmt.Assign("$ref[${first + i}]", text.let { t -> if (elem in setOf("byte", "short")) "(($elem) $t)" else t })
            }
        }
        if (w != st.width.toLong() && !(isRef(elem) && st.width == 4)) throw Unsupported("store width ${st.width} into $type")
        val index = when {
            a.index == null && a.offset >= 8 && (a.offset - 8) % w == 0L -> ((a.offset - 8) / w).toString()
            a.index != null && a.scale == w && a.offset == 8L -> render(a.index, "int")
            // 数据区起点与下标里的常量合在一起：下标 = 变址 + (偏移 - 8) / 宽度
            a.index != null && a.scale == w && (a.offset - 8) % w == 0L -> ((a.offset - 8) / w).let { adj -> "${render(a.index, "int")} ${if (adj < 0) "-" else "+"} ${kotlin.math.abs(adj)}" }
            a.index != null && a.scale == 1L && w > 1 -> byteOffsetIndex(a, w)
            else -> throw Unsupported("store offset ${a.offset} into $type")
        }
        if (isRef(elem)) {
            // 数组运行时类型可能窄于写入值的静态类型。通过 Object[] 写入，保留 JVM 的
            // ArrayStoreException 检查；把值强转为元素类型会错误地改成 ClassCastException。
            // 引用数组(包括多维基本类型数组)均可安全上转为 Object[]。
            val target = if (type == "java.lang.Object[]") ref else "((java.lang.Object[]) $ref)"
            return listOf(JStmt.Assign("$target[$index]", compressedValue(st.value, "java.lang.Object")))
        }
        return listOf(JStmt.Assign("$ref[$index]", render(st.value, elem)))
    }

    /** 写入的压缩引用还原成引用本身(null、镜像堆常量、解码前的引用) */
    private fun compressedValue(v: Expr, type: String): String {
        // The destination already proves a reference slot. Decode both arms of
        // a conditional move independently, retaining its condition and nulls.
        val value = peel(v, 4)
        if (value is Expr.Select)
            return "(${cond(value.cond)} ? ${compressedValue(value.yes, type)} : ${compressedValue(value.no, type)})"
        val k = (value as? Expr.Const)?.value
        return when {
            k == 0L -> "null"
            k != null -> render(Expr.Binary(BinOp.ADD, Expr.Entry(abi.heapBaseLoc, 8), Expr.Const((k and 0xffffffffL) * 8, 8), 8), type)
            else -> decompressed(v)?.let { reference ->
                val declared = exprType(reference, HashSet())
                val guarded = if (isRef(declared)) guardedType(reference, declared) ?: nullableGuardedType(reference, declared) else null
                // The field may use the precise type proved at this store,
                // while the captured exception variable remains Throwable.
                // Emit the cast only with that dominating type-test evidence.
                if (guarded != null && !hubs.isSubtype(declared, type) && hubs.isSubtype(guarded, type))
                    "((${sourceType(type)}) ${paren(render(reference, declared))})"
                else render(reference, type)
            }
                // 原样拷贝另一个引用字段/元素的压缩值(没有解码再编码)：读出的值已落成变量就用变量
                ?: nullTestable(v)?.let { (n, t) -> convert(n, t, type, null) }
                ?: (peel(v, 4) as? Expr.Load)?.takeIf { it.width == 4 }?.let { l -> elementOrField(l)?.takeIf { isRef(it.second) }?.let { (text, t) -> convert(text, t, type, null) } }
                ?: throw Unsupported("reference store ${deep(v)}")
        }
    }

    /** 新数组(new T[n] 的结果)：沿复制与单输入 phi 回溯到数组分配桩的调用结果 */
    private fun freshArray(base: Expr): CallSite? {
        var x = stripAll(base)
        if (x is Expr.Use && x.value.isPhi) x = x.value.phiInputs!!.values.map { stripAll(it) }.distinct().singleOrNull() ?: return null
        val r = x as? Expr.CallResult ?: return null
        return r.call.takeIf { calls.entries.firstOrNull { it.key === r.call }?.value?.sig?.owner == "<new>" }
    }

    /** New-array zeros are redundant only before writes to this allocation. */
    private fun zeroInit(st: Stmt.Store, a: Address): Boolean {
        if ((stripAll(st.value) as? Expr.Const)?.value != 0L || a.offset < 8) return false
        val site = freshArray(a.base) ?: return false
        return allocationZeroInit(st, a, site, ::freshArray)
    }

    /** A later reset is not initialization merely because its receiver came from new. */
    private fun objectZeroInit(st: Stmt.Store, a: Address): Boolean {
        if (!zeroState(st.value, userObject = true) || a.index != null || a.offset < 4) return false
        val site = freshObjectSite(a.base) ?: return false
        return allocationZeroInit(st, a, site, ::freshObjectSite)
    }

    private fun allocationZeroInit(st: Stmt.Store, a: Address, site: CallSite,
                                   allocationOf: (Expr) -> CallSite?): Boolean {
        val prior = InitializationWindow.prior(ssa.blocks, reachable, st, site, succ) ?: return false
        fun mentionsAllocation(expression: Expr): Boolean {
            val values = HashSet<SsaValue>()
            val work = ArrayDeque(listOf(expression))
            while (work.isNotEmpty()) {
                var found = false
                SsaBuilder.rewrite(work.removeLast()) { node ->
                    if (node is Expr.CallResult && node.call === site) found = true
                    if (node is Expr.Use && values.add(node.value)) {
                        node.value.def?.let(work::add)
                        node.value.phiInputs?.values?.forEach(work::add)
                    }
                    null
                }
                if (found) return true
            }
            return false
        }
        val saved = currentBlock
        try {
            for (point in prior) {
                currentBlock = point.block
                when (val other = point.statement) {
                    is Stmt.Call -> {
                        val call = calls[other.site]
                        // Other raw allocations cannot mutate this object. A
                        // user/constructor call may, so retain subsequent zeros.
                        if (call?.delegation !in setOf("alloc", "alloc-merged", "alloc-reflected") && call?.sig?.owner != "<new>") return false
                    }
                    is Stmt.Intrinsic -> return false
                    is Stmt.Store -> {
                        if (threadMemory(other.target) || zeroState(other.value, userObject = true)) continue
                        val oa = try { address(other.target) } catch (u: Unsupported) { null }
                        if (oa != null && allocationOf(oa.base) === site) {
                            if (oa.index != null || a.index != null || oa.offset < a.offset + st.width && a.offset < oa.offset + other.width) return false
                        } else if (mentionsAllocation(other.value) || mentionsAllocation(other.target)) {
                            // Publication or an unresolved alias prevents a
                            // proof that the destination still holds zero.
                            return false
                        }
                    }
                    else -> {}
                }
            }
            return true
        } finally { currentBlock = saved }
    }

    /** 基址是 new C() 的结果 */
    private fun freshObject(base: Expr): Boolean = freshObjectSite(base) != null

    private fun resolvedStoreValueType(value: Expr, fieldDesc: String): String? {
        if (!fieldDesc.startsWith("L") && !fieldDesc.startsWith("[")) return null
        val peeled = peel(value, 4)
        if (peeled is Expr.Const) {
            val k = peeled.value and 0xffffffffL
            if (k == 0L) return null
            val inst = try { binary.getInstanceFromHeap(k * 8)?.value } catch (_: Throwable) { null }
            if (inst is io.vlinx.image.analyzer.ir0.analysis.data.instance.ClassInstanceInfo) return "java.lang.Class"
            return try { binary.heapObjectClassName(k * 8) } catch (_: Throwable) { null }
        }
        decompressed(value)?.let { reference ->
            val declared = runCatching { exprType(reference, HashSet()) }.getOrNull() ?: return@let
            if (isRef(declared)) return guardedType(reference, declared) ?: declared
        }
        nullTestable(value)?.second?.takeIf(::isRef)?.let { return it }
        (peeled as? Expr.Load)?.takeIf { it.width == 4 }?.let { l ->
            elementOrField(l, false)?.second?.takeIf(::isRef)?.let { return it }
        }
        return runCatching { exprType(value, HashSet()) }.getOrNull()?.takeIf { it != "?" && it != "const" && isRef(it) }
    }

    private fun freshObjectSite(base: Expr, seen: MutableSet<SsaValue> = HashSet()): CallSite? {
        var x = base
        while (x is Expr.Use && !x.value.isPhi && x.value.def != null) {
            if (!seen.add(x.value)) return null
            x = x.value.def!!
        }
        if (x is Expr.Use && x.value.isPhi) {
            if (!seen.add(x.value)) return null
            val ins = x.value.phiInputs?.values ?: return null
            if (ins.isEmpty()) return null
            val sites = ins.map { freshObjectSite(it, HashSet(seen)) ?: return null }.distinct()
            return sites.singleOrNull()
        }
        val result = x as? Expr.CallResult ?: return null
        return result.call.takeIf { site ->
            calls[site]?.delegation.let { it == "alloc" || it == "alloc-merged" || it == "alloc-reflected" }
        }
    }

    private fun stripAll(e: Expr): Expr { var x = e; while (x is Expr.Use && x.value.def != null) x = x.value.def!!; return x }

    /** 零值常量，或由新分配的数组(未写过内容)编码得到的引用 */
    private fun zeroState(v: Expr, userObject: Boolean = false): Boolean {
        val x = stripAll(v)
        if (x is Expr.Const) return x.value == 0L
        // 用户对象的字段里放一个新数组是真正的赋值(this.data = new int[n])，不是初始状态
        if (userObject) return false
        var fromArray = false; var other = false
        val seen = HashSet<SsaValue>()
        fun visit(e: Expr) {
            SsaBuilder.rewrite(e) { n ->
                when (n) {
                    is Expr.Use -> { if (seen.add(n.value)) n.value.def?.let(::visit) ?: run { other = true } }
                    is Expr.CallResult -> if (calls.entries.firstOrNull { it.key === n.call }?.value?.sig?.owner == "<new>") fromArray = true else other = true
                    is Expr.Load -> other = true
                    else -> {}
                }
                null
            }
        }
        visit(x)
        return fromArray && !other && arrayStoresAbsent()
    }

    /** 新数组没有元素写入：本方法里任何一次内存写入的地址都不由数组分配桩的结果算出 */
    private val arrayStoresAbsentMemo: Boolean by lazy {
        reachable.none { b -> ssa.blocks.getValue(b).stmts.any { st ->
            st is Stmt.Store && !threadMemory(st.target) && address(st.target)?.let { zeroInit(st, it) } != true && run {
                var hit = false
                SsaBuilder.rewrite(st.target) { n -> val m = stripAll(n)
                    if (m is Expr.CallResult && calls.entries.firstOrNull { it.key === m.call }?.value?.sig?.owner == "<new>") hit = true; null }
                hit
            }
        } }
    }
    private fun arrayStoresAbsent(): Boolean = arrayStoresAbsentMemo

    /** 调试：把未物化的 Use 展开，显示完整表达式 */
    private fun deep(e: Expr, depth: Int = 0): String = if (depth > 6) "…" else SsaBuilder.rewrite(e) { n ->
        if (n is Expr.Use && n.value !in names && n.value.def != null) Expr.Unknown("[" + n.value.name + "=" + deep(n.value.def!!, depth + 1) + "]", n.width) else null
    }.toString()

    private val BOXES = mapOf("java.lang.Integer" to "int", "java.lang.Long" to "long", "java.lang.Short" to "short", "java.lang.Byte" to "byte",
        "java.lang.Character" to "char", "java.lang.Boolean" to "boolean", "java.lang.Double" to "double", "java.lang.Float" to "float")

    private fun threadMemory(e: Expr): Boolean {
        var found = false
        SsaBuilder.rewrite(e) { n -> if (n is Expr.Entry && n.loc == abi.threadLoc) found = true; null }
        return found
    }

    companion object {
        private val arrayListSizeOffsets = java.util.WeakHashMap<BinaryFile, Long>()
        private val binaryStringLayoutVerified = java.util.WeakHashMap<BinaryFile, Boolean>()
        private val base64DecoderFieldOffsets = java.util.WeakHashMap<BinaryFile, Pair<Long, Long>>()

        private fun verifyBase64DecoderBytecode(home: String): Boolean {
            val base64Cls = "java.util.Base64"
            val decCls = "java.util.Base64\$Decoder"
            val decDesc = "Ljava/util/Base64\$Decoder;"
            val b64Methods = io.vlinx.image.analyzer.codegen.PlatformBytecode.methodsFromJdk(base64Cls, home) ?: return false
            fun isStaticDecoderGetter(name: String, fieldName: String): Boolean {
                val ins = b64Methods.singleOrNull {
                    it.name == name && it.descriptor == "()$decDesc" &&
                        (it.access and 0x0009) == 0x0009 && !it.hasExceptionHandlers
                }?.instructions ?: return false
                return ins.size == 2 &&
                    ins[0].opcode == 178 && ins[0].member?.let {
                        it.owner == decCls && it.name == fieldName && it.descriptor == decDesc
                    } == true &&
                    ins[1].opcode == 176
            }
            if (!isStaticDecoderGetter("getDecoder", "RFC4648")) return false
            if (!isStaticDecoderGetter("getUrlDecoder", "RFC4648_URLSAFE")) return false
            if (!isStaticDecoderGetter("getMimeDecoder", "RFC2045")) return false

            val decInfo = io.vlinx.image.analyzer.codegen.PlatformBytecode.classInfoFromJdk(decCls, home) ?: return false
            if (decInfo.superName?.replace('/', '.') != "java.lang.Object") return false
            val instFields = decInfo.fields.filter { (it.access and 0x0008) == 0 }
            if (instFields.size != 2 || instFields.map { it.name to it.descriptor }.toSet() != setOf("isURL" to "Z", "isMIME" to "Z")) {
                return false
            }

            val ctor = decInfo.methods.singleOrNull {
                it.name == "<init>" && it.descriptor == "(ZZ)V" && !it.hasExceptionHandlers
            }?.instructions ?: return false
            if (ctor.size != 9) return false
            val isLocal0 = { i: io.vlinx.image.analyzer.codegen.PlatformBytecode.Instruction -> i.opcode == 42 || (i.opcode == 25 && i.local == 0) }
            val isIntLocal1 = { i: io.vlinx.image.analyzer.codegen.PlatformBytecode.Instruction -> i.opcode == 27 || (i.opcode == 21 && i.local == 1) }
            val isIntLocal2 = { i: io.vlinx.image.analyzer.codegen.PlatformBytecode.Instruction -> i.opcode == 28 || (i.opcode == 21 && i.local == 2) }
            val ctorOk = isLocal0(ctor[0]) &&
                ctor[1].opcode == 183 && ctor[1].member?.let {
                    it.owner == "java.lang.Object" && it.name == "<init>" && it.descriptor == "()V"
                } == true &&
                isLocal0(ctor[2]) && isIntLocal1(ctor[3]) &&
                ctor[4].opcode == 181 && ctor[4].member?.let {
                    it.owner == decCls && it.name == "isURL" && it.descriptor == "Z"
                } == true &&
                isLocal0(ctor[5]) && isIntLocal2(ctor[6]) &&
                ctor[7].opcode == 181 && ctor[7].member?.let {
                    it.owner == decCls && it.name == "isMIME" && it.descriptor == "Z"
                } == true &&
                ctor[8].opcode == 177
            if (!ctorOk) return false

            val clinit = decInfo.methods.singleOrNull {
                it.name == "<clinit>" && it.descriptor == "()V" && !it.hasExceptionHandlers
            }?.instructions ?: return false
            val constructed = HashMap<String, MutableSet<Pair<Int, Int>>>()
            for (idx in 0..(clinit.size - 6)) {
                val i0 = clinit[idx]
                val i1 = clinit[idx + 1]
                val i2 = clinit[idx + 2]
                val i3 = clinit[idx + 3]
                val i4 = clinit[idx + 4]
                val i5 = clinit[idx + 5]
                if (i0.opcode == 187 && i0.classConstant == decCls &&
                    i1.opcode == 89 &&
                    i2.intConstant != null && i3.intConstant != null &&
                    i4.opcode == 183 && i4.member?.let {
                        it.owner == decCls && it.name == "<init>" && it.descriptor == "(ZZ)V"
                    } == true &&
                    i5.opcode == 179 && i5.member?.let { it.owner == decCls && it.descriptor == decDesc } == true
                ) {
                    val fname = i5.member!!.name
                    constructed.getOrPut(fname) { LinkedHashSet() }.add(i2.intConstant!! to i3.intConstant!!)
                }
            }
            return constructed["RFC4648"] == setOf(0 to 0) &&
                constructed["RFC4648_URLSAFE"] == setOf(1 to 0) &&
                constructed["RFC2045"] == setOf(0 to 1)
        }

        private fun base64DecoderOffsets(binary: BinaryFile): Pair<Long, Long>? = synchronized(base64DecoderFieldOffsets) {
            if (base64DecoderFieldOffsets.containsKey(binary)) {
                return@synchronized base64DecoderFieldOffsets[binary]?.takeIf { it.first > 0L && it.second > 0L }
            }
            val proved = proveBase64DecoderOffsets(binary)
            base64DecoderFieldOffsets[binary] = proved ?: (-1L to -1L)
            proved
        }

        private fun proveBase64DecoderOffsets(binary: BinaryFile): Pair<Long, Long>? {
            val home = PlatformJdk.homeFor(binary) ?: return null
            if (!verifyBase64DecoderBytecode(home)) return null
            val decCls = "java.util.Base64\$Decoder"
            val decSize = Hubs.of(binary).fixedFieldsSize(decCls) ?: return null
            if (decSize < 6 || decSize > 64) return null

            val mapping = binary.svmMapping()
            val candidates = mapping.methodsOfClass(decCls).filter {
                it.methodName == "decode" || it.methodName == "decode0" || it.methodName == "decodedOutLength"
            }
            if (candidates.isEmpty()) return null

            fun classifyTable(tableOff: Long): String? {
                if (tableOff <= 0L || tableOff + 8L + 1024L > binary.getHeapEndOffset()) return null
                if (try { binary.heapObjectClassName(tableOff) != "[I" } catch (_: Throwable) { true }) return null
                if (binary.readHeapWord(tableOff, 4L) != 256) return null
                val bytes = try { binary.readHeapBytes(tableOff + 8L, 1024) } catch (_: Throwable) { return null }
                val buf = java.nio.ByteBuffer.wrap(bytes).order(java.nio.ByteOrder.LITTLE_ENDIAN)
                fun at(ch: Char): Int = buf.getInt(ch.code * 4)
                if (at('A') != 0 || at('Z') != 25 || at('a') != 26 || at('z') != 51 ||
                    at('0') != 52 || at('9') != 61 || at('=') != -2
                ) return null
                return when {
                    at('+') == 62 && at('/') == 63 && at('-') == -1 && at('_') == -1 -> "std"
                    at('-') == 62 && at('_') == 63 && at('+') == -1 && at('/') == -1 -> "url"
                    else -> null
                }
            }

            fun addConstPair(e: Expr, roots: ExpressionRoots): Pair<Expr, Long> {
                var cur = e
                var off = 0L
                for (_step in 0 until 16) {
                    val r = roots.resolve(cur)
                    if (r is Expr.Binary && r.op == BinOp.ADD && r.width == 8) {
                        val rc = roots.resolve(r.b) as? Expr.Const
                        val lc = roots.resolve(r.a) as? Expr.Const
                        if (rc != null) {
                            off += rc.value
                            cur = r.a
                        } else if (lc != null) {
                            off += lc.value
                            cur = r.b
                        } else {
                            return r to off
                        }
                    } else {
                        return r to off
                    }
                }
                return roots.resolve(cur) to off
            }

            val abi = TargetAbi.of(binary)
            val rdi = Expr.Entry(abi.intArg(0), 8)
            val rsp = Expr.Entry(abi.spLoc, 8)
            val r14 = Expr.Entry(abi.heapBaseLoc, 8)

            fun resolveBase64Table(e: Expr, roots: ExpressionRoots): String? {
                var cur = roots.resolve(e)
                while (true) {
                    val cc = cur
                    cur = when (cc) {
                        is Expr.Ext -> roots.resolve(cc.a)
                        is Expr.Trunc -> roots.resolve(cc.a)
                        else -> break
                    }
                }
                val fc = cur
                val (base, off) = addConstPair(fc, roots)
                if (base == r14 && off > 0L) return classifyTable(off)
                if (fc is Expr.Binary && fc.op == BinOp.ADD && fc.width == 8) {
                    val scaled = when {
                        roots.resolve(fc.a) == r14 -> roots.resolve(fc.b)
                        roots.resolve(fc.b) == r14 -> roots.resolve(fc.a)
                        else -> null
                    } as? Expr.Binary
                    if (scaled != null) {
                        val isShift3 = scaled.op == BinOp.SHL && (roots.resolve(scaled.b) as? Expr.Const)?.value == 3L
                        val isMul8 = scaled.op == BinOp.MUL && (roots.resolve(scaled.b) as? Expr.Const)?.value == 8L
                        if (isShift3 || isMul8) {
                            return resolveBase64Table(scaled.a, roots)
                        }
                    }
                }
                if (fc is Expr.Load && fc.width == 4) {
                    val (lb, loff) = addConstPair(fc.address, roots)
                    if (lb == r14 && loff > 0L) {
                        val raw = binary.readHeapWord(loff, 0L) ?: return null
                        if (raw != 0) return classifyTable((raw.toLong() and 0xFFFF_FFFFL) shl 3)
                    }
                }
                if (fc is Expr.Const && fc.value > 0L) {
                    return classifyTable((fc.value and 0xFFFF_FFFFL) shl 3)
                }
                return null
            }

            val urlOffs = LinkedHashSet<Long>()
            val allByteOffs = LinkedHashSet<Long>()

            for (mi in candidates) {
                val flow = io.vlinx.image.analyzer.ir1.analysis.NativeStaticInitialization.graph(binary, mi.address, true) ?: continue
                val ssa = try { SsaBuilder(flow, abi) { mapping.getMethodName(it) }.build() } catch (_: Throwable) { continue }
                val roots = ExpressionRoots()

                val spillStores = HashMap<Long, MutableList<Expr>>()
                for (b in ssa.blocks.values) {
                    for (st in b.stmts) {
                        if (st is Stmt.Store && st.width == 8) {
                            val (tb, toff) = addConstPair(st.target, roots)
                            if (tb == rsp) spillStores.getOrPut(toff) { ArrayList() }.add(st.value)
                        }
                    }
                }
                val rdiSpills = spillStores.filterValues { vs -> vs.isNotEmpty() && vs.all { roots.resolve(it) == rdi } }.keys

                fun isThisBase(e: Expr): Boolean {
                    val r = roots.resolve(e)
                    if (r == rdi) return true
                    if (r is Expr.Load && r.width == 8) {
                        val (lb, loff) = addConstPair(r.address, roots)
                        if (lb == rsp && loff in rdiSpills) return true
                    }
                    return false
                }

                fun extractThisByteLoad(e: Expr): Long? {
                    var cur = roots.resolve(e)
                    for (_step in 0 until 8) {
                        cur = when (val c = cur) {
                            is Expr.Ext -> roots.resolve(c.a)
                            is Expr.Trunc -> roots.resolve(c.a)
                            is Expr.Binary -> if (c.op == BinOp.AND) {
                                val rb = roots.resolve(c.b) as? Expr.Const
                                val ra = roots.resolve(c.a) as? Expr.Const
                                when {
                                    rb != null && rb.value in setOf(1L, 0xffL) -> roots.resolve(c.a)
                                    ra != null && ra.value in setOf(1L, 0xffL) -> roots.resolve(c.b)
                                    else -> break
                                }
                            } else break
                            else -> break
                        }
                    }
                    val ld = cur as? Expr.Load ?: return null
                    if (ld.width != 1) return null
                    val (base, off) = addConstPair(ld.address, roots)
                    return if (isThisBase(base) && off in 4L until decSize.toLong()) off else null
                }

                fun isZeroConst(e: Expr): Boolean {
                    var cur = roots.resolve(e)
                    while (true) {
                        val cc = cur
                        cur = when (cc) {
                            is Expr.Ext -> roots.resolve(cc.a)
                            is Expr.Trunc -> roots.resolve(cc.a)
                            else -> break
                        }
                    }
                    return (cur as? Expr.Const)?.value == 0L
                }

                fun condZeroTestByteOffset(condExpr: Expr): Pair<Long, Boolean>? {
                    val cond = roots.resolve(condExpr) as? Expr.Cond ?: return null
                    if (cond.cc != Cc.E && cond.cc != Cc.NE) return null
                    val flags = roots.resolve(cond.flags) as? Expr.Flags ?: return null
                    val off = when (flags.kind) {
                        FlagKind.CMP -> when {
                            isZeroConst(flags.b) -> extractThisByteLoad(flags.a)
                            isZeroConst(flags.a) -> extractThisByteLoad(flags.b)
                            else -> null
                        }
                        FlagKind.TEST -> when {
                            roots.resolve(flags.a) == roots.resolve(flags.b) -> extractThisByteLoad(flags.a)
                            (roots.resolve(flags.b) as? Expr.Const)?.value in setOf(1L, 0xffL) -> extractThisByteLoad(flags.a)
                            (roots.resolve(flags.a) as? Expr.Const)?.value in setOf(1L, 0xffL) -> extractThisByteLoad(flags.b)
                            else -> null
                        }
                        FlagKind.RESULT -> extractThisByteLoad(flags.a)
                        else -> null
                    } ?: return null
                    return off to (cond.cc == Cc.E)
                }

                fun scanExpr(e: Expr) {
                    SsaBuilder.rewrite(e) { n ->
                        if (n is Expr.Load && n.width == 1) {
                            val (base, off) = addConstPair(n.address, roots)
                            if (isThisBase(base) && off in 4L until decSize.toLong()) allByteOffs.add(off)
                        } else if (n is Expr.Select) {
                            val tested = condZeroTestByteOffset(n.cond)
                            if (tested != null) {
                                val (off, trueWhenZero) = tested
                                val zeroExpr = if (trueWhenZero) n.yes else n.no
                                val nonZeroExpr = if (trueWhenZero) n.no else n.yes
                                if (resolveBase64Table(zeroExpr, roots) == "std" &&
                                    resolveBase64Table(nonZeroExpr, roots) == "url"
                                ) {
                                    urlOffs.add(off)
                                }
                            }
                        }
                        null
                    }
                }

                fun blockTables(blk: SsaBlock): Set<String> {
                    val found = LinkedHashSet<String>()
                    fun walk(e: Expr) {
                        resolveBase64Table(e, roots)?.let(found::add)
                        SsaBuilder.rewrite(e) { n ->
                            resolveBase64Table(n, roots)?.let(found::add)
                            null
                        }
                    }
                    for (st in blk.stmts) {
                        when (st) {
                            is Stmt.Assign -> st.value.def?.let(::walk)
                            is Stmt.Store -> { walk(st.target); walk(st.value) }
                            is Stmt.Branch -> walk(st.cond)
                            is Stmt.Call -> st.site.env.values.forEach(::walk)
                            is Stmt.Return -> st.env.values.forEach(::walk)
                            else -> Unit
                        }
                    }
                    return found
                }

                for (b in ssa.blocks.values) {
                    for (st in b.stmts) {
                        when (st) {
                            is Stmt.Assign -> st.value.def?.let(::scanExpr)
                            is Stmt.Store -> { scanExpr(st.target); scanExpr(st.value) }
                            is Stmt.Branch -> {
                                scanExpr(st.cond)
                                val tested = condZeroTestByteOffset(st.cond)
                                if (tested != null) {
                                    val (off, trueWhenZero) = tested
                                    val zeroTarget = if (trueWhenZero) st.taken else st.fallthrough
                                    val nonZeroTarget = if (trueWhenZero) st.fallthrough else st.taken
                                    val zSucc = ssa.blocks[zeroTarget]?.succ?.singleOrNull()
                                    val nzSucc = ssa.blocks[nonZeroTarget]?.succ?.singleOrNull()
                                    var matched = false
                                    fun checkPhiJoin(joinId: Long, zPred: Long, nzPred: Long): Boolean {
                                        val jBlk = ssa.blocks[joinId] ?: return false
                                        return jBlk.phis.any { phi ->
                                            val ins = phi.phiInputs ?: return@any false
                                            val zExpr = ins[zPred] ?: return@any false
                                            val nzExpr = ins[nzPred] ?: return@any false
                                            resolveBase64Table(zExpr, roots) == "std" &&
                                                resolveBase64Table(nzExpr, roots) == "url"
                                        }
                                    }
                                    if (zSucc != null && zSucc == nzSucc && checkPhiJoin(zSucc, zeroTarget, nonZeroTarget)) {
                                        matched = true
                                    } else if (nzSucc == zeroTarget && checkPhiJoin(zeroTarget, b.start, nonZeroTarget)) {
                                        matched = true
                                    } else if (zSucc == nonZeroTarget && checkPhiJoin(nonZeroTarget, zeroTarget, b.start)) {
                                        matched = true
                                    } else {
                                        val zBlk = ssa.blocks[zeroTarget]
                                        val nzBlk = ssa.blocks[nonZeroTarget]
                                        if (zBlk != null && nzBlk != null) {
                                            val zTabs = blockTables(zBlk)
                                            val nzTabs = blockTables(nzBlk)
                                            if (zTabs == setOf("std") && nzTabs == setOf("url")) matched = true
                                        }
                                    }
                                    if (matched) urlOffs.add(off)
                                }
                            }
                            is Stmt.Call -> st.site.env.values.forEach(::scanExpr)
                            is Stmt.Return -> st.env.values.forEach(::scanExpr)
                            else -> Unit
                        }
                    }
                }
            }

            val isUrlOff = urlOffs.singleOrNull() ?: return null
            val isMimeOff = (allByteOffs - isUrlOff).singleOrNull() ?: return null
            return isUrlOff to isMimeOff
        }

        /**
         * Verifies the image-wide `java.lang.String` layout (`value` compressed ref at +4, `coder` byte at +12)
         * against real `java.lang.String` instances stored in `.svm_heap` (e.g. DynamicHub class-name strings),
         * requiring at least 3 non-empty strings and zero mismatches.
         */
        private fun verifyBinaryStringLayout(binary: BinaryFile): Boolean = synchronized(binaryStringLayoutVerified) {
            binaryStringLayoutVerified.getOrPut(binary) {
                val hubs = Hubs.of(binary)
                val samples = LinkedHashSet<Long>()
                for (hub in hubs.allHubs().take(64)) {
                    for (slot in 4L..64L step 4L) {
                        val ref = binary.readHeapReference(hub.offset, slot) ?: continue
                        if (ref > 0L && ref < binary.getHeapEndOffset() && (ref and 7L) == 0L &&
                            binary.heapObjectClassName(ref) == "java.lang.String"
                        ) {
                            val s = runCatching { binary.getInstanceFromHeap(ref)?.value as? StringInstanceInfo }.getOrNull()
                            if (s != null && s.value.isNotEmpty()) {
                                samples.add(ref)
                                if (samples.size >= 8) break
                            }
                        }
                    }
                    if (samples.size >= 8) break
                }
                samples.size >= 3 && samples.all { off ->
                    runCatching {
                        val text = (binary.getInstanceFromHeap(off)?.value as StringInstanceInfo).value
                        val array = (binary.readIntFromHeap(off + 4).toLong() and 0xffffffffL) * 8
                        val coder = binary.readIntFromHeap(off + 12) and 0xff
                        val length = binary.readIntFromHeap(array + 4)
                        (coder == 0 && length == text.length) || (coder == 1 && length == text.length * 2)
                    }.getOrDefault(false)
                }
            }
        }

        private fun arrayListSizeOffset(binary: BinaryFile): Long? = synchronized(arrayListSizeOffsets) {
            if (arrayListSizeOffsets.containsKey(binary)) return@synchronized arrayListSizeOffsets[binary]?.takeIf { it > 0L }
            val proved = run {
                val abi = TargetAbi.of(binary)
                val mapping = binary.svmMapping()
                val m = mapping.methodsOf("java.util.ArrayList", "size").singleOrNull() ?: return@run null
                val flow = io.vlinx.image.analyzer.ir1.analysis.NativeStaticInitialization.graph(binary, m.address, true) ?: return@run null
                val ssa = try { SsaBuilder(flow, abi) { mapping.getMethodName(it) }.build() } catch (_: Throwable) { return@run null }
                val roots = ExpressionRoots()
                val rdi = Expr.Entry(ssa.abi.intArg(0), 8)
                val offs = LinkedHashSet<Long>()
                for (b in ssa.blocks.values) {
                    for (st in b.stmts) {
                        if (st is Stmt.Call) return@run null
                        if (st is Stmt.Return) {
                            var r = roots.resolve(st.env[ssa.abi.intRetLoc] ?: return@run null)
                            while (r is Expr.Trunc || r is Expr.Ext) {
                                r = roots.resolve(if (r is Expr.Trunc) r.a else (r as Expr.Ext).a)
                            }
                            val ld = r as? Expr.Load ?: return@run null
                            if (ld.width != 4) return@run null
                            val addr = roots.resolve(ld.address) as? Expr.Binary ?: return@run null
                            if (addr.op != BinOp.ADD) return@run null
                            val b0 = roots.resolve(addr.a); val c0 = roots.resolve(addr.b)
                            val off = when {
                                b0 == rdi && c0 is Expr.Const -> c0.value
                                c0 == rdi && b0 is Expr.Const -> b0.value
                                else -> return@run null
                            }
                            if (off >= 4L) offs.add(off) else return@run null
                        }
                    }
                }
                offs.singleOrNull()
            }
            arrayListSizeOffsets[binary] = proved ?: -1L
            proved
        }
    }
}
