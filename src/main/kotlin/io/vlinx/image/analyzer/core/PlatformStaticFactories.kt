package io.vlinx.image.analyzer.core

import io.vlinx.image.analyzer.binfile.BinaryFile
import io.vlinx.image.analyzer.codegen.PlatformBytecode
import io.vlinx.image.analyzer.ir1.analysis.NativeStaticInitialization
import java.util.WeakHashMap

/**
 * Proves factory-equivalent JDK allocations (`Duration.ofSeconds`, `ConcurrentHashMap.newKeySet`)
 * from JDK classfile bytecode paired with SVM `FactoryMethodHolder` native machine code.
 */
internal object PlatformStaticFactories {
    data class DurationLayout(val secsOff: Long, val nanosOff: Long, val size: Int)
    data class KeySetViewLayout(val mapOff: Long, val valOff: Long, val size: Int, val boolValueOff: Long)
    data class ResolvableTypeLayout(val resolvedOff: Long, val typeOff: Long, val size: Int, val stubName: String)
    data class Base64EncoderLayout(val isUrlOff: Long, val newlineOff: Long, val linemaxOff: Long, val doPaddingOff: Long, val size: Int)
    data class List12Layout(val e0Off: Long?, val e1Off: Long, val emptyCompressed: Long?, val size: Int)

    private class BinaryProofs(
        val duration: DurationLayout?,
        val keySetView: KeySetViewLayout?,
        val boolValueOff: Long?,
        val resolvableType: ResolvableTypeLayout?,
        val patternCompileVerified: Boolean,
        val base64Encoder: Base64EncoderLayout?,
        val list12Verified: Boolean,
        val list12: List12Layout?
    )

    private val cache = WeakHashMap<BinaryFile, BinaryProofs>()

    private fun proofsFor(binary: BinaryFile): BinaryProofs = synchronized(cache) {
        cache.getOrPut(binary) {
            TargetAbi.withAbi(TargetAbi.of(binary)) {
                val home = PlatformJdk.homeFor(binary)
                val boolOff = home?.let { proveBooleanValueOffset(binary, it) }
                val patternOk = home != null && verifyPatternCompileBytecode(home)
                val list12Ok = home != null && verifyList12Bytecode(home)
                BinaryProofs(
                    proveDuration(binary),
                    proveKeySetView(binary),
                    boolOff,
                    proveResolvableType(binary),
                    patternOk,
                    proveBase64Encoder(binary),
                    list12Ok,
                    if (list12Ok) proveList12(binary, home!!) else null
                )
            }
        }
    }

    fun durationLayout(binary: BinaryFile): DurationLayout? = proofsFor(binary).duration

    fun keySetViewLayout(binary: BinaryFile): KeySetViewLayout? = proofsFor(binary).keySetView

    fun booleanValueOffset(binary: BinaryFile): Long? = proofsFor(binary).boolValueOff

    fun resolvableTypeLayout(binary: BinaryFile): ResolvableTypeLayout? = proofsFor(binary).resolvableType

    fun isPatternCompileVerified(binary: BinaryFile): Boolean = proofsFor(binary).patternCompileVerified

    fun base64EncoderLayout(binary: BinaryFile): Base64EncoderLayout? = proofsFor(binary).base64Encoder

    fun isList12Verified(binary: BinaryFile): Boolean = proofsFor(binary).list12Verified

    fun list12Layout(binary: BinaryFile): List12Layout? = proofsFor(binary).list12

    fun readHeapBoolean(binary: BinaryFile, objOffset: Long): Boolean? {
        if (objOffset <= 0L) return null
        val cls = try { binary.heapObjectClassName(objOffset) } catch (_: Throwable) { null } ?: return null
        if (cls != "java.lang.Boolean") return null
        val off = booleanValueOffset(binary) ?: return null
        return try {
            (binary.readHeapBytes(objOffset + off, 1)[0].toInt() and 0xff) != 0
        } catch (_: Throwable) {
            null
        }
    }

    private fun dbg(msg: String) {
        if (System.getenv("NIA_CTOR_DEBUG") == "1") io.vlinx.logging.Logger.INFO("static-factory: $msg")
    }

    private fun proveDuration(binary: BinaryFile): DurationLayout? {
        val home = PlatformJdk.homeFor(binary) ?: return null.also { dbg("dur no home") }
        val methods = PlatformBytecode.methodsFromJdk("java.time.Duration", home) ?: return null.also { dbg("dur no methods") }
        val fields = PlatformBytecode.fieldsFromJdk("java.time.Duration", home) ?: return null.also { dbg("dur no fields") }
        if (!verifyDurationBytecode(methods, fields)) return null.also { dbg("dur verifyBytecode false") }

        val stub = PlatformConstructorFactories.nameFor(binary, "java.time.Duration", listOf("long", "int")) ?: return null
        val mi = findFactoryMethod(binary, stub) ?: return null.also { dbg("dur no factory $stub") }
        val hubs = Hubs.of(binary)
        val size = hubs.instanceSize("java.time.Duration") ?: return null.also { dbg("dur no size") }
        val ssa = buildFactorySsa(binary, mi.address) ?: return null.also { dbg("dur no ssa") }
        val roots = ExpressionRoots()
        val matcher = findFactoryAllocMatcher(ssa, binary, "java.time.Duration", hubs, roots) ?: return null.also { dbg("dur no matcher") }

        val abi = TargetAbi.of(binary)
        var secsOff: Long? = null
        var nanosOff: Long? = null
        for (blk in ssa.blocks.values) {
            for (st in blk.stmts) {
                if (st !is Stmt.Store) continue
                val off = matcher.storeFieldOffset(st.target) ?: continue
                if (off == 0L) continue
                if (off < 4L || off + st.width > size) return null.also { dbg("dur bad off=$off w=${st.width}") }
                when {
                    st.width == 8 && isEntryParam(ssa, st.value, ssa.abi.javaIntParams[0], roots) -> {
                        if (secsOff != null && secsOff != off) return null.also { dbg("dur multi secs") }
                        secsOff = off
                    }
                    st.width == 4 && isEntryParam(ssa, st.value, ssa.abi.javaIntParams[1], roots) -> {
                        if (nanosOff != null && nanosOff != off) return null.also { dbg("dur multi nanos") }
                        nanosOff = off
                    }
                    isZeroConst(st.value, roots) -> Unit
                    else -> return null.also { dbg("dur unexpected store off=$off w=${st.width} v=${st.value}") }
                }
            }
        }
        val sOff = secsOff ?: return null.also { dbg("dur missing secsOff") }
        val nOff = nanosOff ?: return null.also { dbg("dur missing nanosOff") }
        if (sOff + 8 > nOff && nOff + 4 > sOff) return null
        if (hasUnexpectedFactoryCalls(binary, ssa, matcher.allocSites)) return null.also { dbg("dur unexpected calls") }
        dbg("dur PROVED secs=$sOff nanos=$nOff size=$size")
        return DurationLayout(sOff, nOff, size)
    }

    private fun proveKeySetView(binary: BinaryFile): KeySetViewLayout? {
        val home = PlatformJdk.homeFor(binary) ?: return null
        if (!verifyKeySetViewBytecode(home)) return null.also { dbg("ksv verifyBytecode false") }
        val boolValueOff = proveBooleanValueOffset(binary, home) ?: return null.also { dbg("ksv no boolValueOff") }

        val cls = "java.util.concurrent.ConcurrentHashMap\$KeySetView"
        val stub = PlatformConstructorFactories.nameFor(
            binary,
            cls,
            listOf("java.util.concurrent.ConcurrentHashMap", "java.lang.Object")
        ) ?: return null
        val mi = findFactoryMethod(binary, stub) ?: return null.also { dbg("ksv no factory $stub") }
        val hubs = Hubs.of(binary)
        val size = hubs.instanceSize(cls) ?: return null
        val ssa = buildFactorySsa(binary, mi.address) ?: return null
        val roots = ExpressionRoots()
        val matcher = findFactoryAllocMatcher(ssa, binary, cls, hubs, roots) ?: return null.also { dbg("ksv no matcher") }

        val abi = TargetAbi.of(binary)
        var mapOff: Long? = null
        var valOff: Long? = null
        for (blk in ssa.blocks.values) {
            for (st in blk.stmts) {
                if (st !is Stmt.Store) continue
                val off = matcher.storeFieldOffset(st.target) ?: continue
                if (off == 0L) continue
                if (off < 4L || off + st.width > size) return null.also { dbg("ksv bad off=$off") }
                when {
                    st.width == 4 && isCompressedEntryParam(ssa, st.value, ssa.abi.javaIntParams[0], roots) -> {
                        if (mapOff != null && mapOff != off) return null.also { dbg("ksv multi mapOff") }
                        mapOff = off
                    }
                    st.width == 4 && isCompressedEntryParam(ssa, st.value, ssa.abi.javaIntParams[1], roots) -> {
                        if (valOff != null && valOff != off) return null.also { dbg("ksv multi valOff") }
                        valOff = off
                    }
                    isZeroConst(st.value, roots) -> Unit
                    else -> return null.also { dbg("ksv unexpected store off=$off w=${st.width} v=${st.value}") }
                }
            }
        }
        val mOff = mapOff ?: return null.also { dbg("ksv missing mapOff") }
        val vOff = valOff ?: return null.also { dbg("ksv missing valOff") }
        if (mOff == vOff) return null
        if (hasUnexpectedFactoryCalls(binary, ssa, matcher.allocSites)) return null.also { dbg("ksv unexpected calls") }
        dbg("ksv PROVED map=$mOff val=$vOff size=$size boolOff=$boolValueOff")
        return KeySetViewLayout(mOff, vOff, size, boolValueOff)
    }

    private fun proveResolvableType(binary: BinaryFile): ResolvableTypeLayout? {
        val cls = "org.springframework.core.ResolvableType"
        val methods = RuntimeDependencies.methods(binary, cls) ?: return null.also { dbg("rt no methods") }
        if (!verifyResolvableTypeBytecode(methods)) return null.also { dbg("rt verifyBytecode false") }
        val stub = PlatformConstructorFactories.nameFor(binary, cls, listOf("java.lang.Class")) ?: return null
        val mi = findFactoryMethod(binary, stub) ?: return null.also { dbg("rt no factory $stub") }
        val hubs = Hubs.of(binary)
        val size = hubs.instanceSize(cls) ?: return null
        val ssa = buildFactorySsa(binary, mi.address) ?: return null
        val roots = ExpressionRoots()
        val matcher = findFactoryAllocMatcher(ssa, binary, cls, hubs, roots) ?: return null.also { dbg("rt no matcher") }

        fun isCompressedClassOrDefaultParam(e: Expr, visited: MutableSet<SsaValue> = HashSet(), depth: Int = 0): Boolean {
            if (depth > 8) return false
            var cur = roots.resolve(e)
            for (step in 0 until 6) {
                cur = when (val c = cur) {
                    is Expr.Trunc -> roots.resolve(c.a)
                    is Expr.Ext -> roots.resolve(c.a)
                    else -> break
                }
            }
            if (cur is Expr.Use) {
                val sv = cur.value
                if (!visited.add(sv)) return true
                if (sv.isPhi) {
                    val ins = sv.phiInputs?.values
                    return !ins.isNullOrEmpty() && ins.all { isCompressedClassOrDefaultParam(it, visited, depth + 1) }
                }
                return sv.def?.let { isCompressedClassOrDefaultParam(it, visited, depth + 1) } == true
            }
            val bin = cur as? Expr.Binary ?: return false
            if (bin.op != BinOp.SHR && bin.op != BinOp.SAR) return false
            if ((roots.resolve(bin.b) as? Expr.Const)?.value != 3L) return false
            val sub = roots.resolve(bin.a) as? Expr.Binary ?: return false
            if (sub.op != BinOp.SUB || roots.resolve(sub.b) != Expr.Entry(ssa.abi.heapBaseLoc, 8)) return false
            var src = roots.resolve(sub.a)
            while (src is Expr.Use && !src.value.isPhi && src.value.def != null) src = roots.resolve(src.value.def!!)
            val abi = TargetAbi.of(binary)
            if (src is Expr.Select) {
                val arms = listOf(roots.resolve(src.yes), roots.resolve(src.no))
                val hasParam = arms.any { isEntryParam(ssa, it, ssa.abi.javaIntParams[0], roots) }
                val allParamOrClass = arms.all { arm ->
                    isEntryParam(ssa, arm, ssa.abi.javaIntParams[0], roots) || run {
                        val (ab, ao) = addConst(arm, roots)
                        ab == Expr.Entry(ssa.abi.heapBaseLoc, 8) && ao > 0L &&
                            try { binary.heapObjectClassName(ao) == "java.lang.Class" } catch (_: Throwable) { false }
                    }
                }
                return hasParam && allParamOrClass
            }
            return isEntryParam(ssa, src, ssa.abi.javaIntParams[0], roots)
        }

        fun isCompressedObjectClassConst(e: Expr): Boolean {
            var cur = roots.resolve(e)
            for (step in 0 until 6) {
                cur = when (val c = cur) {
                    is Expr.Trunc -> roots.resolve(c.a)
                    is Expr.Ext -> roots.resolve(c.a)
                    else -> break
                }
            }
            val cv = (cur as? Expr.Const)?.value?.and(0xFFFF_FFFFL)?.takeIf { it > 0L } ?: return false
            val off = cv shl 3
            return try {
                hubs.hubAt(off)?.name == "java.lang.Object"
            } catch (_: Throwable) { false }
        }

        val classOffsets = ArrayList<Long>()
        for (blk in ssa.blocks.values) {
            for (st in blk.stmts) {
                if (st !is Stmt.Store) continue
                val off = matcher.storeFieldOffset(st.target) ?: continue
                if (off == 0L) continue
                if (off < 4L || off + st.width > size) return null.also { dbg("rt bad off=$off") }
                when {
                    st.width == 4 && (isCompressedClassOrDefaultParam(st.value) || isCompressedObjectClassConst(st.value)) -> classOffsets.add(off)
                    isZeroConst(st.value, roots) -> Unit
                    else -> return null.also { dbg("rt unexpected store off=$off w=${st.width} v=${st.value}") }
                }
            }
        }
        val distinct = classOffsets.distinct()
        if (distinct.size != 2) return null.also { dbg("rt unexpected classOffsets=$classOffsets") }
        if (hasUnexpectedFactoryCalls(binary, ssa, matcher.allocSites)) return null.also { dbg("rt unexpected calls") }

        val getTypeVerified = methods.count { it.name == "getType" } == 1 &&
            methods.singleOrNull {
                it.name == "getType" && it.descriptor == "()Ljava/lang/reflect/Type;" &&
                    (it.access and 0x0008) == 0 && !it.hasExceptionHandlers
            }?.instructions?.let { ins ->
                ins.size == 3 &&
                    (ins[0].opcode == 42 || (ins[0].opcode == 25 && ins[0].local == 0)) &&
                    ins[1].opcode == 180 && ins[1].member?.let {
                        it.owner == cls && it.name == "type" && it.descriptor == "Ljava/lang/reflect/Type;"
                    } == true &&
                    ins[2].opcode == 176
            } == true
        val typeOffFromGetter: Long? = if (getTypeVerified) {
            io.vlinx.image.analyzer.ir1.analysis.NativeHeapGetter.field(binary, cls, "getType", reference = true)
                ?.takeIf { it.bytes == 4 }
                ?.offset
        } else null
        if (typeOffFromGetter != null && typeOffFromGetter !in distinct) {
            return null.also { dbg("rt getType offset=$typeOffFromGetter not in $distinct") }
        }

        val resolve0Verified = methods.singleOrNull {
            it.name == "resolve" && it.descriptor == "()Ljava/lang/Class;" &&
                (it.access and 0x0008) == 0 && !it.hasExceptionHandlers
        }?.instructions?.let { ins ->
            ins.size == 3 &&
                (ins[0].opcode == 42 || (ins[0].opcode == 25 && ins[0].local == 0)) &&
                ins[1].opcode == 180 && ins[1].member?.let {
                    it.owner == cls && it.name == "resolved" && it.descriptor == "Ljava/lang/Class;"
                } == true &&
                ins[2].opcode == 176
        } == true
        val resolvedOffFromGetter: Long? = if (resolve0Verified) {
            val found = LinkedHashSet<Long>()
            for (rm in binary.svmMapping().methodsOfClass(cls).filter { it.methodName == "resolve" }) {
                val rSsa = buildFactorySsa(binary, rm.address) ?: continue
                if (rSsa.blocks.values.any { b -> b.stmts.any { it is Stmt.Call } }) continue
                val rRoots = ExpressionRoots()
                val rets = rSsa.blocks.values.flatMap { it.stmts.filterIsInstance<Stmt.Return>() }
                if (rets.isEmpty()) continue
                val retOffs = rets.mapNotNull { ret ->
                    val rax = ret.env[rSsa.abi.intRetLoc] ?: return@mapNotNull null
                    val r14 = Expr.Entry(rSsa.abi.heapBaseLoc, 8)
                    var cur = rRoots.resolve(rax)
                    val c0 = cur
                    if (c0 is Expr.Binary && c0.op == BinOp.ADD && c0.width == 8) {
                        val scaled = when {
                            rRoots.resolve(c0.a) == r14 -> rRoots.resolve(c0.b)
                            rRoots.resolve(c0.b) == r14 -> rRoots.resolve(c0.a)
                            else -> return@mapNotNull null
                        } as? Expr.Binary ?: return@mapNotNull null
                        val isShift3 = scaled.op == BinOp.SHL && (rRoots.resolve(scaled.b) as? Expr.Const)?.value == 3L
                        val isMul8 = scaled.op == BinOp.MUL && (rRoots.resolve(scaled.b) as? Expr.Const)?.value == 8L
                        if (!isShift3 && !isMul8) return@mapNotNull null
                        cur = rRoots.resolve(scaled.a)
                    }
                    while (true) {
                        val cc = cur
                        cur = when (cc) {
                            is Expr.Ext -> rRoots.resolve(cc.a)
                            is Expr.Trunc -> rRoots.resolve(cc.a)
                            else -> break
                        }
                    }
                    val ld = cur as? Expr.Load ?: return@mapNotNull null
                    if (ld.width != 4) return@mapNotNull null
                    val (b, o) = addConst(ld.address, rRoots)
                    if (b == Expr.Entry(rSsa.abi.intArg(0), 8) && o in distinct) o else null
                }
                if (retOffs.size == rets.size && retOffs.distinct().size == 1) {
                    found.add(retOffs.first())
                }
            }
            found.singleOrNull()
        } else null

        if (typeOffFromGetter != null && resolvedOffFromGetter != null && typeOffFromGetter == resolvedOffFromGetter) {
            return null.also { dbg("rt getter conflict off=$typeOffFromGetter") }
        }
        var typeOff: Long? = typeOffFromGetter ?: resolvedOffFromGetter?.let { r -> distinct.singleOrNull { it != r } }
        var resolvedOff: Long? = resolvedOffFromGetter ?: typeOffFromGetter?.let { t -> distinct.singleOrNull { it != t } }

        if (typeOff == null || resolvedOff == null) {
            val rtHub = hubs.hub(cls)
            if (rtHub != null) {
                val nonClassSeen = HashSet<Long>()
                val heapSize = binary.getHeapEndOffset()
                val chunk = 1 shl 20
                var at = binary.getHeapBaseOffset()
                while (at < heapSize) {
                    val len = minOf(chunk.toLong(), heapSize - at).toInt()
                    val data = try { binary.readHeapBytes(at, len) } catch (_: Throwable) { break }
                    var i = 0
                    while (i + size <= len) {
                        val hdr = (data[i].toLong() and 0xffL) or
                            ((data[i + 1].toLong() and 0xffL) shl 8) or
                            ((data[i + 2].toLong() and 0xffL) shl 16) or
                            ((data[i + 3].toLong() and 0xffL) shl 24)
                        if (hubs.hubOfHeader(hdr)?.offset == rtHub.offset) {
                            val objOff = at + i
                            val cn = try { binary.heapObjectClassName(objOff) } catch (_: Throwable) { null }
                            if (cn == cls) {
                                var validInstance = true
                                val nonClassAt = ArrayList<Long>()
                                for (off in distinct) {
                                    val raw = binary.readHeapWord(objOff, off)
                                    if (raw == null) { validInstance = false; break }
                                    if (raw == 0) continue
                                    val ref = binary.readHeapReference(objOff, off)
                                    val refCls = if (ref != null) {
                                        try { binary.heapObjectClassName(ref) } catch (_: Throwable) { null }
                                    } else null
                                    if (refCls == null || !hubs.isSubtype(refCls, "java.lang.reflect.Type")) {
                                        validInstance = false
                                        break
                                    }
                                    if (refCls != "java.lang.Class") nonClassAt.add(off)
                                }
                                if (validInstance) nonClassSeen.addAll(nonClassAt)
                            }
                        }
                        i += 8
                    }
                    at += len
                }
                val heapTypeOff = nonClassSeen.singleOrNull()
                if (heapTypeOff != null) {
                    typeOff = heapTypeOff
                    resolvedOff = distinct.singleOrNull { it != heapTypeOff }
                }
            }
        }
        val finalResolved = resolvedOff ?: return null.also { dbg("rt cannot distinguish resolved vs type in $distinct") }
        val finalType = typeOff ?: return null.also { dbg("rt cannot distinguish resolved vs type in $distinct") }
        if (finalResolved == finalType) return null
        dbg("rt PROVED resolved=$finalResolved type=$finalType size=$size")
        return ResolvableTypeLayout(finalResolved, finalType, size, stub)
    }

    private fun verifyResolvableTypeBytecode(methods: List<PlatformBytecode.Method>): Boolean {
        val cls = "org.springframework.core.ResolvableType"
        val forClass = methods.singleOrNull {
            it.name == "forClass" && it.descriptor == "(Ljava/lang/Class;)Lorg/springframework/core/ResolvableType;" &&
                (it.access and 0x0009) == 0x0009 && !it.hasExceptionHandlers
        }?.instructions ?: return false
        val forClassOk = forClass.size == 5 &&
            forClass[0].opcode == 187 &&
            forClass[1].opcode == 89 &&
            forClass[2].opcode in setOf(25, 42) && forClass[2].local == 0 &&
            forClass[3].opcode == 183 && forClass[3].member?.let {
                it.owner == cls && it.name == "<init>" && it.descriptor == "(Ljava/lang/Class;)V"
            } == true &&
            forClass[4].opcode == 176
        if (!forClassOk) return false

        val ctor = methods.singleOrNull {
            it.name == "<init>" && it.descriptor == "(Ljava/lang/Class;)V" && !it.hasExceptionHandlers
        }?.instructions ?: return false
        if (ctor.size < 25 || ctor.last().opcode != 177) return false
        if (ctor[0].opcode != 42 || ctor[0].local != 0 ||
            ctor[1].opcode != 183 || ctor[1].member?.let { it.owner == "java.lang.Object" && it.name == "<init>" && it.descriptor == "()V" } != true
        ) return false
        // Must only invoke Object.<init>, read local 1 with null-fallback Object.class, write `resolved` and copy `resolved` -> `type`, and null out the rest.
        if (ctor.any { it.opcode in setOf(182, 184, 185, 186, 187) }) return false
        if (ctor.any { it.opcode == 183 && it.member?.owner != "java.lang.Object" }) return false
        val puts = ctor.filter { it.opcode == 181 }.mapNotNull { it.member }
        if (puts.size != 6) return false
        return puts[0].owner == cls && puts[0].name == "resolved" && puts[0].descriptor == "Ljava/lang/Class;" &&
            puts[1].owner == cls && puts[1].name == "type" && puts[1].descriptor == "Ljava/lang/reflect/Type;" &&
            puts.drop(2).all { it.owner == cls }
    }

    private fun verifyPatternCompileBytecode(home: String): Boolean {
        val cls = "java.util.regex.Pattern"
        val methods = PlatformBytecode.methodsFromJdk(cls, home) ?: return false
        val c1 = methods.singleOrNull {
            it.name == "compile" && it.descriptor == "(Ljava/lang/String;)Ljava/util/regex/Pattern;" &&
                (it.access and 0x0009) == 0x0009 && !it.hasExceptionHandlers
        }?.instructions ?: return false
        val c1Ok = c1.size == 6 &&
            c1[0].opcode == 187 && c1[1].opcode == 89 &&
            (c1[2].opcode == 42 || (c1[2].opcode == 25 && c1[2].local == 0)) &&
            c1[3].opcode == 3 &&
            c1[4].opcode == 183 && c1[4].member?.let {
                it.owner == cls && it.name == "<init>" && it.descriptor == "(Ljava/lang/String;I)V"
            } == true &&
            c1[5].opcode == 176
        if (!c1Ok) return false

        val c2 = methods.singleOrNull {
            it.name == "compile" && it.descriptor == "(Ljava/lang/String;I)Ljava/util/regex/Pattern;" &&
                (it.access and 0x0009) == 0x0009 && !it.hasExceptionHandlers
        }?.instructions ?: return false
        return c2.size == 6 &&
            c2[0].opcode == 187 && c2[1].opcode == 89 &&
            (c2[2].opcode == 42 || (c2[2].opcode == 25 && c2[2].local == 0)) &&
            (c2[3].opcode == 27 || (c2[3].opcode == 21 && c2[3].local == 1)) &&
            c2[4].opcode == 183 && c2[4].member?.let {
                it.owner == cls && it.name == "<init>" && it.descriptor == "(Ljava/lang/String;I)V"
            } == true &&
            c2[5].opcode == 176
    }

    private fun verifyBase64EncoderBytecode(home: String): Boolean {
        val base64Cls = "java.util.Base64"
        val encCls = "java.util.Base64\$Encoder"
        val b64Methods = PlatformBytecode.methodsFromJdk(base64Cls, home) ?: return false
        fun isStaticEncoderGetter(name: String, fieldName: String): Boolean {
            val ins = b64Methods.singleOrNull {
                it.name == name && it.descriptor == "()Ljava/util/Base64\$Encoder;" &&
                    (it.access and 0x0009) == 0x0009 && !it.hasExceptionHandlers
            }?.instructions ?: return false
            return ins.size == 2 &&
                ins[0].opcode == 178 && ins[0].member?.let {
                    it.owner == encCls && it.name == fieldName && it.descriptor == "Ljava/util/Base64\$Encoder;"
                } == true &&
                ins[1].opcode == 176
        }
        if (!isStaticEncoderGetter("getEncoder", "RFC4648")) return false
        if (!isStaticEncoderGetter("getUrlEncoder", "RFC4648_URLSAFE")) return false

        val encInfo = PlatformBytecode.classInfoFromJdk(encCls, home) ?: return false
        if (encInfo.superName?.replace('/', '.') != "java.lang.Object") return false
        val instFields = encInfo.fields.filter { (it.access and 0x0008) == 0 }
        val expectedFields = setOf(
            "isURL" to "Z",
            "doPadding" to "Z",
            "linemax" to "I",
            "newline" to "[B"
        )
        if (instFields.size != 4 || instFields.map { it.name to it.descriptor }.toSet() != expectedFields) return false

        val ctor = encInfo.methods.singleOrNull {
            it.name == "<init>" && it.descriptor == "(Z[BIZ)V" && !it.hasExceptionHandlers
        }?.instructions ?: return false
        if (ctor.size != 15 || ctor[0].opcode != 42 ||
            ctor[1].opcode != 183 || ctor[1].member?.let { it.owner == "java.lang.Object" && it.name == "<init>" && it.descriptor == "()V" } != true ||
            ctor.last().opcode != 177
        ) return false
        val putMap = HashMap<String, Int>()
        var idx = 2
        while (idx + 2 < ctor.size - 1) {
            if (ctor[idx].opcode != 42 || ctor[idx + 2].opcode != 181) return false
            val load = ctor[idx + 1]
            val slot = when (load.opcode) {
                in 26..29 -> load.opcode - 26
                in 42..45 -> load.opcode - 42
                21, 25 -> load.local ?: -1
                else -> -1
            }
            val mem = ctor[idx + 2].member ?: return false
            if (mem.owner != encCls || slot !in 1..4) return false
            putMap[mem.name] = slot
            idx += 3
        }
        if (putMap != mapOf("isURL" to 1, "newline" to 2, "linemax" to 3, "doPadding" to 4)) return false

        val wp = encInfo.methods.singleOrNull {
            it.name == "withoutPadding" && it.descriptor == "()Ljava/util/Base64\$Encoder;" &&
                (it.access and 0x0001) != 0 && (it.access and 0x0408) == 0 && !it.hasExceptionHandlers
        }?.instructions ?: return false
        val wpOk = wp.size == 16 &&
            wp[0].opcode == 42 &&
            wp[1].opcode == 180 && wp[1].member?.let { it.owner == encCls && it.name == "doPadding" } == true &&
            wp[2].opcode == 154 &&
            wp[3].opcode == 42 && wp[4].opcode == 176 &&
            wp[5].opcode == 187 && wp[6].opcode == 89 &&
            wp[7].opcode == 42 && wp[8].opcode == 180 && wp[8].member?.name == "isURL" &&
            wp[9].opcode == 42 && wp[10].opcode == 180 && wp[10].member?.name == "newline" &&
            wp[11].opcode == 42 && wp[12].opcode == 180 && wp[12].member?.name == "linemax" &&
            wp[13].opcode == 3 &&
            wp[14].opcode == 183 && wp[14].member?.let { it.owner == encCls && it.name == "<init>" && it.descriptor == "(Z[BIZ)V" } == true &&
            wp[15].opcode == 176
        if (!wpOk) return false

        val clinit = encInfo.methods.singleOrNull { it.name == "<clinit>" && it.descriptor == "()V" }?.instructions ?: return false
        fun hasSingletonInit(fieldName: String, isUrlOp: Int, nlOp: Int, lmaxOp: Int, padOp: Int): Boolean {
            val psIdx = clinit.indexOfFirst { it.opcode == 179 && it.member?.let { m -> m.owner == encCls && m.name == fieldName } == true }
            if (psIdx < 7) return false
            return clinit[psIdx - 7].opcode == 187 &&
                clinit[psIdx - 6].opcode == 89 &&
                clinit[psIdx - 5].opcode == isUrlOp &&
                clinit[psIdx - 4].opcode == nlOp &&
                clinit[psIdx - 3].opcode == lmaxOp &&
                clinit[psIdx - 2].opcode == padOp &&
                clinit[psIdx - 1].opcode == 183 && clinit[psIdx - 1].member?.let {
                    it.owner == encCls && it.name == "<init>" && it.descriptor == "(Z[BIZ)V"
                } == true
        }
        return hasSingletonInit("RFC4648", 3, 1, 2, 4) &&
            hasSingletonInit("RFC4648_URLSAFE", 4, 1, 2, 4)
    }

    private fun proveBase64Encoder(binary: BinaryFile): Base64EncoderLayout? {
        val home = PlatformJdk.homeFor(binary) ?: return null
        val cls = "java.util.Base64\$Encoder"
        val hubs = Hubs.of(binary)
        val encHub = hubs.hub(cls) ?: return null
        val size = hubs.instanceSize(cls) ?: return null
        if (!verifyBase64EncoderBytecode(home)) return null.also { dbg("b64 verifyBytecode false") }

        // Primary: prove directly from `FactoryMethodHolder.Base64$Encoder_constructor_*`.
        val stub = PlatformConstructorFactories.nameFor(binary, cls, listOf("boolean", "byte[]", "int", "boolean"))
        val factoryMi = stub?.let { findFactoryMethod(binary, it) }
        if (factoryMi != null) {
            val ssa = buildFactorySsa(binary, factoryMi.address)
            if (ssa != null) {
                val roots = ExpressionRoots()
                val matcher = findFactoryAllocMatcher(ssa, binary, cls, hubs, roots)
                if (matcher != null && !hasUnexpectedFactoryCalls(binary, ssa, matcher.allocSites)) {
                    var isUrlOff: Long? = null
                    var nlOff: Long? = null
                    var lmOff: Long? = null
                    val abi = TargetAbi.of(binary)
                    var padOff: Long? = null
                    var ok = true
                    for (blk in ssa.blocks.values) {
                        for (st in blk.stmts) {
                            if (st !is Stmt.Store) continue
                            val off = matcher.storeFieldOffset(st.target) ?: continue
                            if (off == 0L) continue
                            if (off < 4L || off + st.width > size) { ok = false; break }
                            when {
                                st.width == 1 && isEntryParam(ssa, st.value, ssa.abi.javaIntParams[0], roots, binary = binary, allowBoolMask = true) -> {
                                    if (isUrlOff != null && isUrlOff != off) ok = false else isUrlOff = off
                                }
                                st.width == 4 && isCompressedEntryParam(ssa, st.value, ssa.abi.javaIntParams[1], roots) -> {
                                    if (nlOff != null && nlOff != off) ok = false else nlOff = off
                                }
                                st.width == 4 && isEntryParam(ssa, st.value, ssa.abi.javaIntParams[2], roots) -> {
                                    if (lmOff != null && lmOff != off) ok = false else lmOff = off
                                }
                                st.width == 1 && isEntryParam(ssa, st.value, ssa.abi.javaIntParams[3], roots, binary = binary, allowBoolMask = true) -> {
                                    if (padOff != null && padOff != off) ok = false else padOff = off
                                }
                                isZeroConst(st.value, roots) -> Unit
                                else -> ok = false
                            }
                            if (!ok) break
                        }
                        if (!ok) break
                    }
                    if (ok && isUrlOff != null && nlOff != null && lmOff != null && padOff != null &&
                        isUrlOff != padOff && nlOff != lmOff &&
                        isUrlOff !in nlOff until (nlOff + 4) && isUrlOff !in lmOff until (lmOff + 4) &&
                        padOff !in nlOff until (nlOff + 4) && padOff !in lmOff until (lmOff + 4)
                    ) {
                        dbg("b64 PROVED(stub) isUrl=$isUrlOff nl=$nlOff lm=$lmOff pad=$padOff size=$size")
                        return Base64EncoderLayout(isUrlOff, nlOff, lmOff, padOff, size)
                    }
                }
            }
        }

        // Secondary: prove from native `encodedOutLength` / `withoutPadding` + image heap `RFC4648`/`RFC4648_URLSAFE`/`RFC2045` singletons.
        val encInfo = PlatformBytecode.classInfoFromJdk(cls, home) ?: return null
        val mapping = binary.svmMapping()
        var doPaddingOff: Long? = null

        val eolBc = encInfo.methods.singleOrNull { it.name == "encodedOutLength" && it.descriptor == "(IZ)I" }
        val eolReadsOnlyDoPadding = eolBc != null && run {
            val boolGets = eolBc.instructions.filter { it.opcode == 180 && it.member?.owner == cls && it.member.descriptor == "Z" }
                .mapNotNull { it.member?.name }.distinct()
            boolGets == listOf("doPadding")
        }
        if (eolReadsOnlyDoPadding) {
            val eolMethods = mapping.methodsOf(cls, "encodedOutLength")
            val padOffs = LinkedHashSet<Long>()
            for (mi in eolMethods) {
                val ssa = buildFactorySsa(binary, mi.address) ?: continue
                val roots = ExpressionRoots()
                for (blk in ssa.blocks.values) {
                    for (st in blk.stmts) {
                        if (st !is Stmt.Assign) continue
                        var x = st.value.def?.let(roots::resolve) ?: continue
                        while (x is Expr.Ext || x is Expr.Trunc) {
                            x = roots.resolve(if (x is Expr.Ext) x.a else (x as Expr.Trunc).a)
                        }
                        val ld = x as? Expr.Load ?: continue
                        if (ld.width != 1) continue
                        val (base, off) = addConst(ld.address, roots)
                        if (base == Expr.Entry(ssa.abi.intArg(0), 8) && off in 4L until size.toLong()) {
                            padOffs.add(off)
                        }
                    }
                }
            }
            doPaddingOff = padOffs.singleOrNull()
        }
        if (doPaddingOff == null) {
            // Check `withoutPadding()` entry block first 1-byte load from `entry(arg0)` (which reads `this.doPadding`).
            val wpMethods = mapping.methodsOf(cls, "withoutPadding")
            val padOffs = LinkedHashSet<Long>()
            for (mi in wpMethods) {
                val ssa = buildFactorySsa(binary, mi.address) ?: continue
                val roots = ExpressionRoots()
                val entryBlk = ssa.effectiveEntryBlock() ?: continue
                for (st in entryBlk.stmts) {
                    if (st is Stmt.Call) break
                    if (st !is Stmt.Assign) continue
                    var x = st.value.def?.let(roots::resolve) ?: continue
                    while (x is Expr.Ext || x is Expr.Trunc) {
                        x = roots.resolve(if (x is Expr.Ext) x.a else (x as Expr.Trunc).a)
                    }
                    val ld = x as? Expr.Load ?: continue
                    if (ld.width != 1) continue
                    val (base, off) = addConst(ld.address, roots)
                    if (base == Expr.Entry(ssa.abi.intArg(0), 8) && off in 4L until size.toLong()) {
                        padOffs.add(off)
                        break
                    }
                }
            }
            doPaddingOff = padOffs.singleOrNull()
        }
        if (doPaddingOff == null && eolReadsOnlyDoPadding) {
            // Check `encode` / `encodeToString` where `encodedOutLength` was inlined on `entry(arg0)`.
            val abi = TargetAbi.of(binary)
            val padOffs = LinkedHashSet<Long>()
            for (mName in listOf("encode", "encodeToString")) {
                for (mi in mapping.methodsOf(cls, mName)) {
                    val flow = NativeStaticInitialization.graph(binary, mi.address, true) ?: continue
                    val ssa = try { SsaBuilder(flow, abi) { mapping.getMethodName(it) }.build() } catch (_: Throwable) { null } ?: continue
                    val roots = ExpressionRoots()
                    for (blk in ssa.blocks.values) {
                        for (st in blk.stmts) {
                            if (st !is Stmt.Assign) continue
                            var x = st.value.def?.let(roots::resolve) ?: continue
                            while (x is Expr.Ext || x is Expr.Trunc) {
                                x = roots.resolve(if (x is Expr.Ext) x.a else (x as Expr.Trunc).a)
                            }
                            val ld = x as? Expr.Load ?: continue
                            if (ld.width != 1) continue
                            val (base, off) = addConst(ld.address, roots)
                            if (base != Expr.Entry(ssa.abi.intArg(0), 8) || off !in 4L until size.toLong()) continue
                            val retIp = st.address + (flow.instructions[st.address]?.size ?: 1)
                            val stk = (mapping.getInlineStack(retIp) ?: mapping.getInlineStack(st.address)).orEmpty()
                            if (stk.any { it.className == cls && it.methodName == "encodedOutLength" }) {
                                padOffs.add(off)
                            }
                        }
                    }
                }
            }
            doPaddingOff = padOffs.singleOrNull()
        }

        // Scan image heap for `java.util.Base64$Encoder` singletons (`RFC4648`, `RFC4648_URLSAFE`, `RFC2045`).
        val heapInstances = ArrayList<Pair<Long, ByteArray>>()
        val heapSize = binary.getHeapEndOffset()
        val chunk = 1 shl 20
        var at = binary.getHeapBaseOffset()
        while (at < heapSize) {
            val len = minOf(chunk.toLong(), heapSize - at).toInt()
            val data = try { binary.readHeapBytes(at, len) } catch (_: Throwable) { break }
            var i = 0
            while (i + size <= len) {
                val hdr = (data[i].toLong() and 0xffL) or
                    ((data[i + 1].toLong() and 0xffL) shl 8) or
                    ((data[i + 2].toLong() and 0xffL) shl 16) or
                    ((data[i + 3].toLong() and 0xffL) shl 24)
                if (hubs.hubOfHeader(hdr)?.offset == encHub.offset) {
                    val objOff = at + i
                    val cn = try { binary.heapObjectClassName(objOff) } catch (_: Throwable) { null }
                    if (cn == cls) {
                        heapInstances.add(objOff to data.copyOfRange(i, i + size))
                    }
                }
                i += 8
            }
            at += len
        }
        if (heapInstances.isEmpty()) return null.also { dbg("b64 no heap instances") }

        fun readIntLE(bs: ByteArray, off: Int): Int =
            (bs[off].toInt() and 0xff) or
                ((bs[off + 1].toInt() and 0xff) shl 8) or
                ((bs[off + 2].toInt() and 0xff) shl 16) or
                ((bs[off + 3].toInt() and 0xff) shl 24)

        fun isCrlfByteArray(compressed: Int): Boolean {
            val u = compressed.toLong() and 0xFFFF_FFFFL
            if (u <= 0L) return false
            val hOff = u shl 3
            if (hOff + 10L > heapSize) return false
            val cn = try { binary.heapObjectClassName(hOff) } catch (_: Throwable) { null } ?: return false
            if (cn != "[B") return false
            return try {
                val arrLen = binary.readIntFromHeap(hOff + 4)
                if (arrLen != 2) false else {
                    val elems = binary.readHeapBytes(hOff + 8, 2)
                    elems[0].toInt() == 13 && elems[1].toInt() == 10
                }
            } catch (_: Throwable) { false }
        }

        val aligned4 = (4..(size - 4) step 4).toList()
        val linemaxOff = aligned4.filter { off ->
            heapInstances.any { (_, bs) -> readIntLE(bs, off) == -1 } &&
                heapInstances.none { (_, bs) ->
                    val v = readIntLE(bs, off)
                    v != -1 && v != 76 && v > 0 && isCrlfByteArray(v)
                }
        }.singleOrNull()?.toLong() ?: return null.also { dbg("b64 no unique linemaxOff") }

        var newlineOff: Long? = aligned4.filter { off ->
            off.toLong() != linemaxOff &&
                heapInstances.any { (_, bs) -> isCrlfByteArray(readIntLE(bs, off)) }
        }.singleOrNull()?.toLong()

        // If `RFC2045` (`linemax == 76`, `newline == CRLF`) is in the heap, its sole `1` byte outside
        // `linemax`/`newline` uniquely proves `doPaddingOff` (since `RFC2045` has `isURL = false, doPadding = true`).
        if (newlineOff != null) {
            val rfc2045s = heapInstances.filter { (_, bs) ->
                readIntLE(bs, linemaxOff.toInt()) == 76 && isCrlfByteArray(readIntLE(bs, newlineOff!!.toInt()))
            }
            if (rfc2045s.isNotEmpty()) {
                val oneBytes = (4 until size).filter { b ->
                    b !in linemaxOff.toInt() until (linemaxOff.toInt() + 4) &&
                        b !in newlineOff!!.toInt() until (newlineOff!!.toInt() + 4) &&
                        rfc2045s.all { (_, bs) -> (bs[b].toInt() and 0xff) == 1 }
                }
                val fromRfc2045 = oneBytes.singleOrNull()?.toLong()
                if (fromRfc2045 != null) {
                    if (doPaddingOff != null && doPaddingOff != fromRfc2045) return null
                    doPaddingOff = fromRfc2045
                }
            }
        }

        // Also check compiled `Base64.getEncoder()` / `Base64.getUrlEncoder()` for exact `RFC4648` / `RFC4648_URLSAFE` offsets.
        fun singletonFromGetter(getterName: String): ByteArray? {
            val mi = mapping.methodsOf("java.util.Base64", getterName).singleOrNull() ?: return null
            val ssa = buildFactorySsa(binary, mi.address) ?: return null
            val roots = ExpressionRoots()
            val rets = ssa.blocks.values.flatMap { it.stmts.filterIsInstance<Stmt.Return>() }
            if (rets.isEmpty()) return null
            val offs = rets.mapNotNull { ret ->
                val rax = ret.env[ssa.abi.intRetLoc] ?: return@mapNotNull null
                val (b, o) = addConst(rax, roots)
                if (b == Expr.Entry(ssa.abi.heapBaseLoc, 8) && o > 0L) o else null
            }.distinct()
            val targetOff = offs.singleOrNull() ?: return null
            return heapInstances.firstOrNull { it.first == targetOff }?.second
        }
        val rfc4648Bytes = singletonFromGetter("getEncoder")
        val rfc4648UrlBytes = singletonFromGetter("getUrlEncoder")
        if (rfc4648Bytes != null && readIntLE(rfc4648Bytes, linemaxOff.toInt()) == -1) {
            val oneBytes = (4 until size).filter { b ->
                b !in linemaxOff.toInt() until (linemaxOff.toInt() + 4) &&
                    (newlineOff == null || b !in newlineOff!!.toInt() until (newlineOff!!.toInt() + 4)) &&
                    (rfc4648Bytes[b].toInt() and 0xff) == 1
            }
            val fromRfc4648 = oneBytes.singleOrNull()?.toLong()
            if (fromRfc4648 != null) {
                if (doPaddingOff != null && doPaddingOff != fromRfc4648) return null
                doPaddingOff = fromRfc4648
            }
        }
        val padOff = doPaddingOff ?: return null.also { dbg("b64 no doPaddingOff") }

        var isUrlOff: Long? = null
        if (rfc4648UrlBytes != null && readIntLE(rfc4648UrlBytes, linemaxOff.toInt()) == -1 &&
            (rfc4648UrlBytes[padOff.toInt()].toInt() and 0xff) == 1
        ) {
            isUrlOff = (4 until size).filter { b ->
                b != padOff.toInt() &&
                    b !in linemaxOff.toInt() until (linemaxOff.toInt() + 4) &&
                    (newlineOff == null || b !in newlineOff!!.toInt() until (newlineOff!!.toInt() + 4)) &&
                    (rfc4648UrlBytes[b].toInt() and 0xff) == 1
            }.singleOrNull()?.toLong()
        }
        if (isUrlOff == null) {
            val urlCandidates = heapInstances.filter { (_, bs) ->
                readIntLE(bs, linemaxOff.toInt()) == -1 &&
                    (newlineOff == null || readIntLE(bs, newlineOff!!.toInt()) == 0) &&
                    (bs[padOff.toInt()].toInt() and 0xff) == 1
            }
            isUrlOff = (4 until size).filter { b ->
                b != padOff.toInt() &&
                    b !in linemaxOff.toInt() until (linemaxOff.toInt() + 4) &&
                    (newlineOff == null || b !in newlineOff!!.toInt() until (newlineOff!!.toInt() + 4)) &&
                    urlCandidates.any { (_, bs) -> (bs[b].toInt() and 0xff) == 1 } &&
                    urlCandidates.all { (_, bs) -> (bs[b].toInt() and 0xff) in 0..1 }
            }.singleOrNull()?.toLong()
        }
        val urlOff = isUrlOff ?: return null.also { dbg("b64 no isUrlOff") }

        if (newlineOff == null) {
            newlineOff = aligned4.filter { off ->
                off.toLong() != linemaxOff &&
                    padOff !in off.toLong() until (off + 4L) &&
                    urlOff !in off.toLong() until (off + 4L)
            }.singleOrNull()?.toLong()
        }
        val nlOff = newlineOff ?: return null.also { dbg("b64 no newlineOff") }
        if (urlOff == padOff || nlOff == linemaxOff ||
            urlOff in nlOff until (nlOff + 4) || urlOff in linemaxOff until (linemaxOff + 4) ||
            padOff in nlOff until (nlOff + 4) || padOff in linemaxOff until (linemaxOff + 4)
        ) return null
        dbg("b64 PROVED(heap) isUrl=$urlOff nl=$nlOff lm=$linemaxOff pad=$padOff size=$size")
        return Base64EncoderLayout(urlOff, nlOff, linemaxOff, padOff, size)
    }

    private fun verifyList12Bytecode(home: String): Boolean {
        val listCls = "java.util.List"
        val l12Cls = "java.util.ImmutableCollections\$List12"
        val listMethods = PlatformBytecode.methodsFromJdk(listCls, home) ?: return false
        val of1Ok = listMethods.any { m ->
            m.name == "of" && m.descriptor == "(Ljava/lang/Object;)Ljava/util/List;" &&
                (m.access and 0x0009) == 0x0009 && !m.hasExceptionHandlers &&
                m.instructions.size == 5 &&
                m.instructions[0].opcode == 187 && m.instructions[1].opcode == 89 &&
                (m.instructions[2].opcode == 42 || (m.instructions[2].opcode == 25 && m.instructions[2].local == 0)) &&
                m.instructions[3].opcode == 183 && m.instructions[3].member?.let {
                    it.owner == l12Cls && it.name == "<init>" && it.descriptor == "(Ljava/lang/Object;)V"
                } == true &&
                m.instructions[4].opcode == 176
        }
        val of2Ok = listMethods.any { m ->
            m.name == "of" && m.descriptor == "(Ljava/lang/Object;Ljava/lang/Object;)Ljava/util/List;" &&
                (m.access and 0x0009) == 0x0009 && !m.hasExceptionHandlers &&
                m.instructions.size == 6 &&
                m.instructions[0].opcode == 187 && m.instructions[1].opcode == 89 &&
                (m.instructions[2].opcode == 42 || (m.instructions[2].opcode == 25 && m.instructions[2].local == 0)) &&
                (m.instructions[3].opcode == 43 || (m.instructions[3].opcode == 25 && m.instructions[3].local == 1)) &&
                m.instructions[4].opcode == 183 && m.instructions[4].member?.let {
                    it.owner == l12Cls && it.name == "<init>" && it.descriptor == "(Ljava/lang/Object;Ljava/lang/Object;)V"
                } == true &&
                m.instructions[5].opcode == 176
        }
        if (!of1Ok || !of2Ok) return false

        val l12Info = PlatformBytecode.classInfoFromJdk(l12Cls, home) ?: return false
        val instFields = l12Info.fields.filter { (it.access and 0x0008) == 0 }
        if (instFields.size != 2 ||
            instFields.map { it.name to it.descriptor }.toSet() != setOf("e0" to "Ljava/lang/Object;", "e1" to "Ljava/lang/Object;")
        ) return false
        // Verify superclass chain has no instance fields.
        var sup = l12Info.superName?.replace('/', '.')
        var hops = 0
        while (sup != null && sup != "java.lang.Object" && hops++ < 16) {
            val sInfo = PlatformBytecode.classInfoFromJdk(sup, home) ?: return false
            if (sInfo.fields.any { (it.access and 0x0008) == 0 }) return false
            sup = sInfo.superName?.replace('/', '.')
        }
        if (sup != "java.lang.Object") return false

        val c1 = l12Info.methods.singleOrNull {
            it.name == "<init>" && it.descriptor == "(Ljava/lang/Object;)V" && !it.hasExceptionHandlers
        }?.instructions ?: return false
        val c1Puts = c1.filter { it.opcode == 181 }.mapNotNull { it.member }
        if (c1Puts.size != 2 || c1Puts[0].owner != l12Cls || c1Puts[0].name != "e0" ||
            c1Puts[1].owner != l12Cls || c1Puts[1].name != "e1"
        ) return false

        val c2 = l12Info.methods.singleOrNull {
            it.name == "<init>" && it.descriptor == "(Ljava/lang/Object;Ljava/lang/Object;)V" && !it.hasExceptionHandlers
        }?.instructions ?: return false
        val c2Puts = c2.filter { it.opcode == 181 }.mapNotNull { it.member }
        return c2Puts.size == 2 && c2Puts[0].owner == l12Cls && c2Puts[0].name == "e0" &&
            c2Puts[1].owner == l12Cls && c2Puts[1].name == "e1"
    }

    private fun proveList12(binary: BinaryFile, home: String): List12Layout? {
        val cls = "java.util.ImmutableCollections\$List12"
        val hubs = Hubs.of(binary)
        val size = hubs.instanceSize(cls) ?: return null
        var e0Off: Long? = null
        var e1Off: Long? = null
        var emptyCompressed: Long? = null

        fun isAllowedList12FactoryCall(name: String): Boolean =
            io.vlinx.image.analyzer.ir1.analysis.NativeTailSafepoint.isPreservingStub(name) ||
                io.vlinx.image.analyzer.meta.svm.SvmRuntimeStubs.isWriteBarrier(name) ||
                name == "com.oracle.svm.core.graal.snippets.StackOverflowCheckImpl.throwNewStackOverflowError" ||
                name == "com.oracle.svm.core.graal.snippets.StackOverflowCheckImpl.throwCachedStackOverflowError" ||
                name.startsWith("com.oracle.svm.core.snippets.ImplicitExceptions.throw") ||
                name == "java.util.Objects.requireNonNull"

        fun hasUnexpectedList12Calls(ssa: SsaFunction, allocSites: Set<CallSite>): Boolean {
            val mapping = binary.svmMapping()
            for (b in ssa.blocks.values) {
                for (st in b.stmts) {
                    if (st !is Stmt.Call || st.site in allocSites) continue
                    val name = st.site.target?.let(mapping::getMethodName) ?: return true
                    if (!isAllowedList12FactoryCall(name)) return true
                }
            }
            return false
        }

        // 1) Try 2-arg `FactoryMethodHolder.ImmutableCollections$List12_constructor_*` stub.
        val stub2 = PlatformConstructorFactories.nameFor(binary, cls, listOf("java.lang.Object", "java.lang.Object"))
        val mi2 = stub2?.let { findFactoryMethod(binary, it) }
        if (mi2 != null) {
            val ssa = buildFactorySsa(binary, mi2.address)
            if (ssa != null) {
                val roots = ExpressionRoots()
                val matcher = findFactoryAllocMatcher(ssa, binary, cls, hubs, roots)
                if (matcher != null && !hasUnexpectedList12Calls(ssa, matcher.allocSites)) {
                    var f0: Long? = null
                    var f1: Long? = null
                    var ok = true
                    for (blk in ssa.blocks.values) {
                        for (st in blk.stmts) {
                            if (st !is Stmt.Store) continue
                            val off = matcher.storeFieldOffset(st.target) ?: continue
                            if (off == 0L) continue
                            if (off < 4L || off + st.width > size) { ok = false; break }
                            val abi = TargetAbi.of(binary)
                            when {
                                st.width == 4 && isCompressedEntryParam(ssa, st.value, ssa.abi.javaIntParams[0], roots) -> {
                                    if (f0 != null && f0 != off) ok = false else f0 = off
                                }
                                st.width == 4 && isCompressedEntryParam(ssa, st.value, ssa.abi.javaIntParams[1], roots) -> {
                                    if (f1 != null && f1 != off) ok = false else f1 = off
                                }
                                isZeroConst(st.value, roots) -> Unit
                                else -> ok = false
                            }
                            if (!ok) break
                        }
                        if (!ok) break
                    }
                    if (ok && f0 != null && f1 != null && f0 != f1) {
                        e0Off = f0
                        e1Off = f1
                    }
                }
            }
        }

        // 2) Try 1-arg `FactoryMethodHolder.ImmutableCollections$List12_constructor_*` stub.
        val stub1 = PlatformConstructorFactories.nameFor(binary, cls, listOf("java.lang.Object"))
        val mi1 = stub1?.let { findFactoryMethod(binary, it) }
        if (mi1 != null) {
            val ssa = buildFactorySsa(binary, mi1.address)
            if (ssa != null) {
                val roots = ExpressionRoots()
                val matcher = findFactoryAllocMatcher(ssa, binary, cls, hubs, roots)
                if (matcher != null && !hasUnexpectedList12Calls(ssa, matcher.allocSites)) {
                    var f0: Long? = null
                    var f1: Long? = null
                    var emp: Long? = null
                    var ok = true
                    for (blk in ssa.blocks.values) {
                        for (st in blk.stmts) {
                            if (st !is Stmt.Store) continue
                            val off = matcher.storeFieldOffset(st.target) ?: continue
                            if (off == 0L) continue
                            if (off < 4L || off + st.width > size) { ok = false; break }
                            when {
                                st.width == 4 && isCompressedEntryParam(ssa, st.value, ssa.abi.javaIntParams[0], roots) -> {
                                    if (f0 != null && f0 != off) ok = false else f0 = off
                                }
                                isZeroConst(st.value, roots) -> Unit
                                st.width == 4 -> {
                                    var cur = roots.resolve(st.value)
                                    while (cur is Expr.Trunc || cur is Expr.Ext) {
                                        cur = roots.resolve(if (cur is Expr.Trunc) cur.a else (cur as Expr.Ext).a)
                                    }
                                    val c = (cur as? Expr.Const)?.value?.and(0xFFFF_FFFFL)
                                    val clsName = if (c != null && c > 0L) try { binary.heapObjectClassName(c shl 3) } catch (_: Throwable) { null } else null
                                    if (clsName == "java.lang.Object") {
                                        if ((f1 != null && f1 != off) || (emp != null && emp != c)) ok = false
                                        else { f1 = off; emp = c }
                                    } else ok = false
                                }
                                else -> ok = false
                            }
                            if (!ok) break
                        }
                        if (!ok) break
                    }
                    if (ok && f0 != null && f1 != null && emp != null && f0 != f1) {
                        if ((e0Off != null && e0Off != f0) || (e1Off != null && e1Off != f1)) return null
                        e0Off = f0
                        e1Off = f1
                        emptyCompressed = emp
                    }
                }
            }
        }

        // 3) Complement/fallback via `List12.size()` for `(e1Off, emptyCompressed)`.
        if (e1Off == null || emptyCompressed == null) {
            val sizeBc = PlatformBytecode.methodsFromJdk(cls, home)?.singleOrNull {
                it.name == "size" && it.descriptor == "()I" && !it.hasExceptionHandlers
            }
            val sizeBcOk = sizeBc != null && sizeBc.instructions.size in 6..10 &&
                sizeBc.instructions[0].opcode == 42 &&
                sizeBc.instructions[1].opcode == 180 && sizeBc.instructions[1].member?.name == "e1" &&
                sizeBc.instructions[2].opcode == 178 && sizeBc.instructions[2].member?.let {
                    it.owner == "java.util.ImmutableCollections" && it.name == "EMPTY"
                } == true
            val sizeAddr = if (sizeBcOk) binary.svmMapping().methodsOf(cls, "size").singleOrNull()?.address else null
            val sizeSsa = sizeAddr?.let { buildFactorySsa(binary, it) }
            if (sizeSsa != null) {
                val roots = ExpressionRoots()
                fun unwrap(e0: Expr): Expr {
                    var e = roots.resolve(e0)
                    while (e is Expr.Trunc || e is Expr.Ext) {
                        e = roots.resolve(if (e is Expr.Trunc) e.a else (e as Expr.Ext).a)
                    }
                    return e
                }
                fun rdiLoadOffset(e0: Expr): Long? {
                    val ld = unwrap(e0) as? Expr.Load ?: return null
                    if (ld.width != 4) return null
                    val (b, off) = addConst(ld.address, roots)
                    return if (b == Expr.Entry(sizeSsa.abi.intArg(0), 8) && off in 4L..(size - 4L)) off else null
                }
                val found = LinkedHashSet<Pair<Long, Long>>()
                for (b in sizeSsa.blocks.values) {
                    for (st in b.stmts) {
                        val fl = ((st as? Stmt.Assign)?.value?.def?.let(roots::resolve) as? Expr.Flags) ?: continue
                        if (fl.kind != FlagKind.CMP) continue
                        for ((lhs, rhs) in listOf(fl.a to fl.b, fl.b to fl.a)) {
                            val off = rdiLoadOffset(lhs) ?: continue
                            val c = (unwrap(rhs) as? Expr.Const)?.value?.and(0xFFFF_FFFFL) ?: continue
                            if (c <= 0L) continue
                            val cn = try { binary.heapObjectClassName(c shl 3) } catch (_: Throwable) { null }
                            if (cn == "java.lang.Object") found.add(off to c)
                        }
                    }
                }
                found.singleOrNull()?.let { (f1, emp) ->
                    if (e1Off != null && e1Off != f1) return null
                    if (emptyCompressed != null && emptyCompressed != emp) return null
                    e1Off = f1
                    emptyCompressed = emp
                }
            }
        }

        // 4) Complement `e0Off` from `List12.get(int)` (or exact 12-byte layout) when `e1Off` is proved.
        val resolvedE1 = e1Off ?: return null
        if (e0Off == null) {
            val getBc = PlatformBytecode.methodsFromJdk(cls, home)?.singleOrNull {
                it.name == "get" && it.descriptor == "(I)Ljava/lang/Object;" && !it.hasExceptionHandlers
            }
            val getBcOk = getBc != null && run {
                val gets = getBc.instructions.filter { it.opcode == 180 && it.member?.owner == cls }
                    .mapNotNull { it.member?.name }.toSet()
                gets == setOf("e0", "e1")
            }
            if (getBcOk) {
                val getAddr = binary.svmMapping().methodsOf(cls, "get").singleOrNull()?.address
                val getSsa = getAddr?.let { buildFactorySsa(binary, it) }
                if (getSsa != null) {
                    val roots = ExpressionRoots()
                    val otherOffs = LinkedHashSet<Long>()
                    for (b in getSsa.blocks.values) {
                        for (st in b.stmts) {
                            if (st !is Stmt.Assign) continue
                            var x = st.value.def?.let(roots::resolve) ?: continue
                            while (x is Expr.Ext || x is Expr.Trunc) {
                                x = roots.resolve(if (x is Expr.Ext) x.a else (x as Expr.Trunc).a)
                            }
                            val ld = x as? Expr.Load ?: continue
                            if (ld.width != 4) continue
                            val (base, off) = addConst(ld.address, roots)
                            if (base == Expr.Entry(getSsa.abi.intArg(0), 8) && off in 4L..(size - 4L) && off != resolvedE1) {
                                otherOffs.add(off)
                            }
                        }
                    }
                    e0Off = otherOffs.singleOrNull()
                }
            }
            if (e0Off == null && size == 12 && (resolvedE1 == 4L || resolvedE1 == 8L)) {
                e0Off = if (resolvedE1 == 4L) 8L else 4L
            }
        }
        if (e0Off != null && e0Off == resolvedE1) return null
        dbg("list12 PROVED e0=$e0Off e1=$resolvedE1 empty=${emptyCompressed?.toString(16)} size=$size")
        return List12Layout(e0Off, resolvedE1, emptyCompressed, size)
    }

    private fun verifyDurationBytecode(methods: List<PlatformBytecode.Method>, fields: List<PlatformBytecode.Field>): Boolean {
        val secField = fields.singleOrNull { it.name == "seconds" && it.descriptor == "J" && (it.access and 0x0008) == 0 } ?: return false
        val nanField = fields.singleOrNull { it.name == "nanos" && it.descriptor == "I" && (it.access and 0x0008) == 0 } ?: return false
        if (secField.name == nanField.name) return false

        val ctor = methods.singleOrNull { it.name == "<init>" && it.descriptor == "(JI)V" && !it.hasExceptionHandlers } ?: return false
        val ci = ctor.instructions
        if (ci.size < 9 || ci[0].opcode != 42 || ci[0].local != 0) return false
        if (ci[1].opcode != 183 || ci[1].member?.let { it.owner == "java.lang.Object" && it.name == "<init>" && it.descriptor == "()V" } != true) return false
        if (ci.last().opcode != 177) return false
        val putOrder = ArrayList<String>()
        var idx = 2
        while (idx + 2 < ci.size - 1) {
            val a0 = ci[idx]
            val load = ci[idx + 1]
            val put = ci[idx + 2]
            if (a0.opcode != 42 || a0.local != 0 || put.opcode != 181) return false
            val mem = put.member ?: return false
            if (mem.owner != "java.time.Duration") return false
            when {
                mem.name == "seconds" && mem.descriptor == "J" && load.opcode in setOf(22, 30, 31, 32, 33) && load.local == 1 -> putOrder.add("seconds")
                mem.name == "nanos" && mem.descriptor == "I" && load.opcode in setOf(21, 26, 27, 28, 29) && load.local == 3 -> putOrder.add("nanos")
                else -> return false
            }
            idx += 3
        }
        if (idx != ci.size - 1 || putOrder.toSet() != setOf("seconds", "nanos")) return false

        val create = methods.singleOrNull {
            it.name == "create" && it.descriptor == "(JI)Ljava/time/Duration;" &&
                (it.access and 0x0008) != 0 && !it.hasExceptionHandlers
        } ?: return false
        val hasNewCreate = create.instructions.any {
            it.opcode == 183 && it.member?.let { m -> m.owner == "java.time.Duration" && m.name == "<init>" && m.descriptor == "(JI)V" } == true
        } && create.instructions.all { ins ->
            ins.opcode !in 179..187 || ins.opcode == 187 ||
                (ins.opcode == 178 && ins.member?.let { m -> m.owner == "java.time.Duration" && m.name == "ZERO" } == true) ||
                (ins.opcode == 183 && ins.member?.let { m -> m.owner == "java.time.Duration" && m.name == "<init>" && m.descriptor == "(JI)V" } == true)
        }
        if (!hasNewCreate) return false

        val ofSeconds = methods.singleOrNull {
            it.name == "ofSeconds" && it.descriptor == "(JJ)Ljava/time/Duration;" &&
                (it.access and 0x0009) == 0x0009 && !it.hasExceptionHandlers
        } ?: return false
        val oi = ofSeconds.instructions
        if (oi.size < 2 || oi[oi.size - 1].opcode != 176) return false
        if (oi[oi.size - 2].opcode != 184 || oi[oi.size - 2].member?.let {
                it.owner == "java.time.Duration" && it.name == "create" && it.descriptor == "(JI)Ljava/time/Duration;"
            } != true) return false
        val allowedCalls = setOf(
            "java.lang.Math.floorDiv:(JJ)J",
            "java.lang.Math.addExact:(JJ)J",
            "java.lang.Math.floorMod:(JJ)J",
            "java.time.Duration.create:(JI)Ljava/time/Duration;"
        )
        return oi.all { ins ->
            when (ins.opcode) {
                20, 21, 22, in 26..33, 54, 55, in 59..66, 136, 176 -> true
                184 -> ins.member?.let { "${it.owner}.${it.name}:${it.descriptor}" in allowedCalls } == true
                else -> false
            }
        }
    }

    private fun verifyKeySetViewBytecode(home: String): Boolean {
        val chmMethods = PlatformBytecode.methodsFromJdk("java.util.concurrent.ConcurrentHashMap", home) ?: return false
        val absMapMethods = PlatformBytecode.methodsFromJdk("java.util.AbstractMap", home) ?: return false
        val cvMethods = PlatformBytecode.methodsFromJdk("java.util.concurrent.ConcurrentHashMap\$CollectionView", home) ?: return false
        val ksvMethods = PlatformBytecode.methodsFromJdk("java.util.concurrent.ConcurrentHashMap\$KeySetView", home) ?: return false

        fun isSuperOnlyInit(m: PlatformBytecode.Method?, superOwner: String): Boolean {
            val ins = m?.takeIf { !it.hasExceptionHandlers }?.instructions ?: return false
            return ins.size == 3 && ins[0].opcode == 42 && ins[0].local == 0 &&
                ins[1].opcode == 183 && ins[1].member?.let { it.owner == superOwner && it.name == "<init>" && it.descriptor == "()V" } == true &&
                ins[2].opcode == 177
        }
        val chmInit = chmMethods.singleOrNull { it.name == "<init>" && it.descriptor == "()V" }
        val absInit = absMapMethods.singleOrNull { it.name == "<init>" && it.descriptor == "()V" }
        if (!isSuperOnlyInit(chmInit, "java.util.AbstractMap") || !isSuperOnlyInit(absInit, "java.lang.Object")) return false

        val cvInit = cvMethods.singleOrNull {
            it.name == "<init>" && it.descriptor == "(Ljava/util/concurrent/ConcurrentHashMap;)V" && !it.hasExceptionHandlers
        }?.instructions ?: return false
        val cvOk = cvInit.size == 6 &&
            cvInit[0].opcode == 42 && cvInit[0].local == 0 &&
            cvInit[1].opcode == 183 && cvInit[1].member?.let { it.owner == "java.lang.Object" && it.name == "<init>" && it.descriptor == "()V" } == true &&
            cvInit[2].opcode == 42 && cvInit[2].local == 0 &&
            cvInit[3].opcode in setOf(25, 43) && cvInit[3].local == 1 &&
            cvInit[4].opcode == 181 && cvInit[4].member?.let {
                it.owner == "java.util.concurrent.ConcurrentHashMap\$CollectionView" &&
                    it.name == "map" && it.descriptor == "Ljava/util/concurrent/ConcurrentHashMap;"
            } == true &&
            cvInit[5].opcode == 177
        if (!cvOk) return false

        val ksvInit = ksvMethods.singleOrNull {
            it.name == "<init>" && it.descriptor == "(Ljava/util/concurrent/ConcurrentHashMap;Ljava/lang/Object;)V" && !it.hasExceptionHandlers
        }?.instructions ?: return false
        val ksvOk = ksvInit.size == 7 &&
            ksvInit[0].opcode == 42 && ksvInit[0].local == 0 &&
            ksvInit[1].opcode in setOf(25, 43) && ksvInit[1].local == 1 &&
            ksvInit[2].opcode == 183 && ksvInit[2].member?.let {
                it.owner == "java.util.concurrent.ConcurrentHashMap\$CollectionView" &&
                    it.name == "<init>" && it.descriptor == "(Ljava/util/concurrent/ConcurrentHashMap;)V"
            } == true &&
            ksvInit[3].opcode == 42 && ksvInit[3].local == 0 &&
            ksvInit[4].opcode in setOf(25, 44) && ksvInit[4].local == 2 &&
            ksvInit[5].opcode == 181 && ksvInit[5].member?.let {
                it.owner == "java.util.concurrent.ConcurrentHashMap\$KeySetView" &&
                    it.name == "value" && it.descriptor == "Ljava/lang/Object;"
            } == true &&
            ksvInit[6].opcode == 177
        if (!ksvOk) return false

        val newKeySet = chmMethods.singleOrNull {
            it.name == "newKeySet" &&
                it.descriptor == "()Ljava/util/concurrent/ConcurrentHashMap\$KeySetView;" &&
                (it.access and 0x0009) == 0x0009 && !it.hasExceptionHandlers
        }?.instructions ?: return false
        return newKeySet.size == 8 &&
            newKeySet[0].opcode == 187 &&
            newKeySet[1].opcode == 89 &&
            newKeySet[2].opcode == 187 &&
            newKeySet[3].opcode == 89 &&
            newKeySet[4].opcode == 183 && newKeySet[4].member?.let {
                it.owner == "java.util.concurrent.ConcurrentHashMap" && it.name == "<init>" && it.descriptor == "()V"
            } == true &&
            newKeySet[5].opcode == 178 && newKeySet[5].member?.let {
                it.owner == "java.lang.Boolean" && it.name == "TRUE" && it.descriptor == "Ljava/lang/Boolean;"
            } == true &&
            newKeySet[6].opcode == 183 && newKeySet[6].member?.let {
                it.owner == "java.util.concurrent.ConcurrentHashMap\$KeySetView" &&
                    it.name == "<init>" && it.descriptor == "(Ljava/util/concurrent/ConcurrentHashMap;Ljava/lang/Object;)V"
            } == true &&
            newKeySet[7].opcode == 176
    }

    private fun proveBooleanValueOffset(binary: BinaryFile, home: String): Long? {
        val fields = PlatformBytecode.fieldsFromJdk("java.lang.Boolean", home) ?: return null
        val instFields = fields.filter { (it.access and 0x0008) == 0 }
        if (instFields.singleOrNull()?.let { it.name == "value" && it.descriptor == "Z" } != true) return null
        val methods = PlatformBytecode.methodsFromJdk("java.lang.Boolean", home) ?: return null
        val ctor = methods.singleOrNull { it.name == "<init>" && it.descriptor == "(Z)V" && !it.hasExceptionHandlers } ?: return null
        val ci = ctor.instructions
        val ctorOk = ci.size == 6 &&
            ci[0].opcode == 42 && ci[0].local == 0 &&
            ci[1].opcode == 183 && ci[1].member?.let { it.owner == "java.lang.Object" && it.name == "<init>" && it.descriptor == "()V" } == true &&
            ci[2].opcode == 42 && ci[2].local == 0 &&
            ci[3].opcode in setOf(21, 27) && ci[3].local == 1 &&
            ci[4].opcode == 181 && ci[4].member?.let { it.owner == "java.lang.Boolean" && it.name == "value" && it.descriptor == "Z" } == true &&
            ci[5].opcode == 177
        if (!ctorOk) return null

        io.vlinx.image.analyzer.ir1.analysis.NativeHeapGetter.field(binary, "java.lang.Boolean", "booleanValue", false)
            ?.takeIf { it.bytes == 1 }
            ?.offset
            ?.let { return it }

        val hubs = Hubs.of(binary)
        val size = hubs.instanceSize("java.lang.Boolean") ?: return null
        val boolStub = PlatformConstructorFactories.nameFor(binary, "java.lang.Boolean", listOf("boolean"))
        val factoryMi = boolStub?.let { findFactoryMethod(binary, it) }
        if (factoryMi != null) {
            val ssa = buildFactorySsa(binary, factoryMi.address)
            if (ssa != null) {
                val roots = ExpressionRoots()
                val matcher = findFactoryAllocMatcher(ssa, binary, "java.lang.Boolean", hubs, roots)
                if (matcher != null && !hasUnexpectedFactoryCalls(binary, ssa, matcher.allocSites)) {
                    var foundOff: Long? = null
                    var bad = false
                    for (b in ssa.blocks.values) for (st in b.stmts) if (st is Stmt.Store) {
                        val off = matcher.storeFieldOffset(st.target) ?: continue
                        if (off == 0L) continue
                        if (off < 4L || off + st.width > size) { bad = true; continue }
                        if (st.width == 1 && isEntryParam(ssa, st.value, ssa.abi.javaIntParams[0], roots, binary = binary, allowBoolMask = true)) {
                            if (foundOff != null && foundOff != off) bad = true else foundOff = off
                        } else if (!isZeroConst(st.value, roots)) {
                            bad = true
                        }
                    }
                    if (!bad && foundOff != null) return foundOff
                }
            }
        }

        // Fallback: prove offset from `Boolean.booleanValue()Z` load in the binary (allowing prologue safepoint/stackoverflow checks).
        val bvCandidates = binary.svmMapping().getMappedMethods().values.filter {
            it.className == "java.lang.Boolean" && it.methodName == "booleanValue"
        }
        val mapping = binary.svmMapping()
        fun isAllowedRuntimeExit(addr: Long): Boolean {
            val name = mapping.getMethodName(addr) ?: return false
            return io.vlinx.image.analyzer.ir1.analysis.NativeTailSafepoint.isPreservingStub(name) ||
                name == "com.oracle.svm.core.graal.snippets.StackOverflowCheckImpl.throwNewStackOverflowError" ||
                name == "com.oracle.svm.core.graal.snippets.StackOverflowCheckImpl.throwCachedStackOverflowError"
        }
        val abi = TargetAbi.of(binary)
        for (mi in bvCandidates) {
            val flow = NativeStaticInitialization.graph(binary, mi.address, true) ?: continue
            val ssa = try {
                SsaBuilder(flow, abi) { mapping.getMethodName(it) }.build()
            } catch (_: Throwable) {
                null
            }
            if (ssa != null && !hasUnexpectedFactoryCalls(binary, ssa, emptySet()) &&
                ssa.blocks.values.none { b -> b.stmts.any { it is Stmt.Store && addConst(it.target, ExpressionRoots()).first != Expr.Entry(ssa.abi.spLoc, 8) } }
            ) {
                val rets = ssa.blocks.values.filter { b ->
                    mapping.getMethodName(b.start) !in setOf(
                        "com.oracle.svm.core.graal.snippets.StackOverflowCheckImpl.throwNewStackOverflowError",
                        "com.oracle.svm.core.graal.snippets.StackOverflowCheckImpl.throwCachedStackOverflowError"
                    )
                }.flatMap { it.stmts.filterIsInstance<Stmt.Return>() }
                if (rets.isNotEmpty()) {
                    val roots = ExpressionRoots()
                    val offs = rets.mapNotNull { ret ->
                        var x = ret.env[ssa.abi.intRetLoc]?.let(roots::resolve) ?: return@mapNotNull null
                        while (x is Expr.Ext || x is Expr.Trunc) {
                            x = roots.resolve(if (x is Expr.Ext) x.a else (x as Expr.Trunc).a)
                        }
                        val load = x as? Expr.Load ?: return@mapNotNull null
                        if (load.width != 1) return@mapNotNull null
                        val (base, off) = addConst(load.address, roots)
                        if (base == Expr.Entry(ssa.abi.intArg(0), 8) && off in 4L until size.toLong()) off else null
                    }
                    if (offs.size == rets.size && offs.distinct().size == 1) return offs.first()
                }
            }
            // Direct flow proof when prologue/safepoint tail `jcc` jumps create stub exits not handled cleanly by SsaBuilder.
            val abi = TargetAbi.of(binary)
            val insns = flow.instructions.values.toList()
            val badInsn = insns.any { i ->
                when {
                    io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow.isCall(i) ->
                        io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow.callTarget(i)?.let(::isAllowedRuntimeExit) != true
                    io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow.isUnconditionalJump(i) ||
                        io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow.isConditionalBranch(i) -> {
                        val tgt = io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow.branchTarget(i) ?: return@any true
                        tgt !in flow.instructions && !isAllowedRuntimeExit(tgt)
                    }
                    else -> false
                }
            }
            if (!badInsn && insns.any { it.op == "ret" }) {
                val memReads = insns.mapNotNull { i ->
                    val srcMem = i.args.lastOrNull()?.let {
                        if (i.arm64) io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow.arm64Memory(i, it)
                        else io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow.memory(it)
                    } ?: return@mapNotNull null
                    if (i.arm64 && i.op in setOf("str", "strb", "strh", "stp", "stur", "sturb", "sturh", "stlr", "stlrb", "stlrh")) return@mapNotNull null
                    if (srcMem.base == abi.threadReg || srcMem.base == abi.stackPtrReg) return@mapNotNull null
                    i to srcMem
                }
                val nonStackWrites = insns.filter { i ->
                    if (i.arm64) {
                        i.op in setOf("str", "strb", "strh", "stp", "stur", "sturb", "sturh", "stlr", "stlrb", "stlrh") &&
                            i.args.lastOrNull()?.let { io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow.arm64Memory(i, it) }
                                ?.let { it.base != abi.stackPtrReg && it.base != abi.threadReg } == true
                    } else {
                        i.op !in setOf("cmp", "test", "lea", "nop") &&
                            i.args.firstOrNull()?.let(io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow::memory)?.let { it.base != "rsp" && it.base != "r15" } == true
                    }
                }
                if (nonStackWrites.isEmpty() && memReads.size == 1) {
                    val (loadInsn, mem) = memReads.single()
                    val dst = loadInsn.args.firstOrNull()
                    val loadOk = if (loadInsn.arm64) {
                        loadInsn.op in setOf("ldrb", "ldurb", "ldrsb", "ldursb", "ldarb") &&
                            mem.base == abi.javaIntParams[0] && mem.index == null &&
                            mem.bytes == 1 && mem.offset in 4L until size.toLong() && dst in setOf("w0", "x0")
                    } else {
                        loadInsn.op in setOf("mov", "movzx") && mem.base == abi.intArgReg(0) && mem.index == null &&
                            mem.bytes == 1 && mem.offset in 4L until size.toLong() && dst in setOf("rax", "eax", "al")
                    }
                    if (loadOk) {
                        val afterLoad = insns.filter { it.address > loadInsn.address }
                        val untouched = afterLoad.none { i ->
                            val isBr = io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow.isConditionalBranch(i) ||
                                io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow.isUnconditionalJump(i)
                            !isBr && i.op !in setOf("add", "sub", "cmp", "test", "tst", "nop", "ret", "ldp")
                        }
                        if (untouched) return mem.offset
                    }
                }
            }
        }
        dbg("booleanValue() failed candidates=${bvCandidates.size}")
        return null
    }

    private fun findFactoryMethod(binary: BinaryFile, stub: String) =
        binary.svmMapping().getMappedMethods().values.singleOrNull {
            it.className == "com.oracle.svm.core.code.FactoryMethodHolder" && it.methodName == stub
        }

    private fun buildFactorySsa(binary: BinaryFile, address: Long): SsaFunction? {
        val flow = NativeStaticInitialization.graph(binary, address, true) ?: return null
        return try {
            SsaBuilder(flow, TargetAbi.of(binary)) { binary.svmMapping().getMethodName(it) }.build()
        } catch (_: Throwable) {
            null
        }
    }

    private data class FactoryAllocMatcher(
        val allocSites: Set<CallSite>,
        val storeFieldOffset: (Expr) -> Long?
    )

    private fun findFactoryAllocMatcher(
        ssa: SsaFunction,
        binary: BinaryFile,
        cls: String,
        hubs: Hubs,
        roots: ExpressionRoots
    ): FactoryAllocMatcher? {
        val clsHub = hubs.hub(cls) ?: return null
        val expectedHubTag = clsHub.offset shl 2
        val newAllocs = HashSet<CallSite>()
        val tlabAllocs = ArrayList<Pair<SsaValue, Long>>()

        fun directVal(e: Expr): SsaValue? {
            var cur = e
            for (step in 0 until 8) {
                val u = cur as? Expr.Use ?: return null
                val v = u.value
                val d = v.def
                if (d is Expr.Use) cur = d else return v
            }
            return null
        }

        fun hubTagConst(e: Expr): Long? {
            var cur = roots.resolve(e)
            for (step in 0 until 6) {
                cur = when (val c = cur) {
                    is Expr.Trunc -> roots.resolve(c.a)
                    is Expr.Ext -> roots.resolve(c.a)
                    is Expr.Binary -> when {
                        c.op == BinOp.OR && (roots.resolve(c.b) as? Expr.Const)?.value in 0L..7L -> roots.resolve(c.a)
                        c.op == BinOp.SHL && (roots.resolve(c.b) as? Expr.Const)?.value == 2L -> {
                            val sub = roots.resolve(c.a) as? Expr.Binary ?: return null
                            val r14 = Expr.Entry(ssa.abi.heapBaseLoc, 8)
                            if (sub.op != BinOp.SUB || roots.resolve(sub.b) != r14) return null
                            val (b2, o2) = addConst(sub.a, roots)
                            return if (b2 == r14 && o2 > 0L) (o2 shl 2) else null
                        }
                        else -> return null
                    }
                    else -> return (c as? Expr.Const)?.value?.and(0xFFFF_FFFFL)
                }
            }
            return null
        }

        fun isTlabLoad(v: SsaValue): Boolean {
            val d = v.def as? Expr.Load ?: return false
            if (d.width != 8) return false
            val (b, o) = addConst(d.address, roots)
            return b == Expr.Entry(ssa.abi.threadLoc, 8) && o == 40L
        }

        for (blk in ssa.blocks.values) {
            for (st in blk.stmts) {
                if (st is Stmt.Call) {
                    val name = st.site.target?.let { binary.svmMapping().getMethodName(it) }.orEmpty()
                    if (io.vlinx.image.analyzer.meta.svm.SvmRuntimeStubs.isSlowNewInstance(name) && st.site.env[ssa.abi.intArg(0)]?.let {
                            val (b, o) = addConst(it, roots)
                            (b == Expr.Entry(ssa.abi.heapBaseLoc, 8) && o == clsHub.offset) ||
                                hubTagConst(it) == expectedHubTag
                        } == true
                    ) {
                        newAllocs.add(st.site)
                    }
                } else if (st is Stmt.Store && st.width == 4) {
                    val (b, o) = addConst(st.target, roots, stopAtSsa = true)
                    val sv = directVal(b)
                    if (o >= 0L && sv != null && isTlabLoad(sv) && hubTagConst(st.value) == expectedHubTag) {
                        tlabAllocs.add(sv to o)
                    }
                }
            }
        }
        if (newAllocs.isEmpty() && tlabAllocs.isEmpty()) return null

        fun matchesSlow(e: Expr, depth: Int): Boolean {
            if (depth > 8) return false
            val sv = directVal(e)
            if (sv != null) {
                val d = sv.def
                if (d is Expr.CallResult) return d.loc == ssa.abi.intRetLoc && d.call in newAllocs
                if (sv.isPhi) {
                    val ins = sv.phiInputs?.values
                    return !ins.isNullOrEmpty() && ins.any { matchesSlow(it, depth + 1) }
                }
            }
            val r = roots.resolve(e)
            return r is Expr.CallResult && r.loc == ssa.abi.intRetLoc && r.call in newAllocs
        }

        fun matchesTlabBase(e: Expr, targetSv: SsaValue, depth: Int): Boolean {
            if (depth > 8) return false
            val sv = directVal(e) ?: return false
            if (sv === targetSv) return true
            if (sv.isPhi) {
                val ins = sv.phiInputs?.values
                return !ins.isNullOrEmpty() && ins.any { matchesTlabBase(it, targetSv, depth + 1) }
            }
            return false
        }

        fun storeFieldOffset(target: Expr): Long? {
            val (base, off) = addConst(target, roots, stopAtSsa = true)
            if (newAllocs.isNotEmpty() && matchesSlow(base, 0)) return off
            for ((sv, tOff) in tlabAllocs) {
                if (matchesTlabBase(base, sv, 0) && off >= tOff) return off - tOff
            }
            return null
        }

        return FactoryAllocMatcher(newAllocs, ::storeFieldOffset)
    }

    private fun hasUnexpectedFactoryCalls(binary: BinaryFile, ssa: SsaFunction, allocSites: Set<CallSite>): Boolean {
        val mapping = binary.svmMapping()
        for (b in ssa.blocks.values) {
            for (st in b.stmts) {
                if (st !is Stmt.Call) continue
                if (st.site in allocSites) continue
                val name = st.site.target?.let(mapping::getMethodName) ?: return true
                if (io.vlinx.image.analyzer.ir1.analysis.NativeTailSafepoint.isPreservingStub(name)) continue
                if (io.vlinx.image.analyzer.meta.svm.SvmRuntimeStubs.isWriteBarrier(name)) continue
                if (ClassInitialization.of(binary).isTypeReachedOnly(st.site)) continue
                if (name == "com.oracle.svm.core.graal.snippets.StackOverflowCheckImpl.throwNewStackOverflowError") continue
                return true
            }
        }
        return false
    }

    private fun isEntryParam(
        ssa: SsaFunction,
        e: Expr,
        reg: String,
        roots: ExpressionRoots,
        visited: MutableSet<SsaValue> = HashSet(),
        depth: Int = 0,
        binary: BinaryFile? = null,
        allowBoolMask: Boolean = false
    ): Boolean {
        if (depth > 8) return false
        var cur = roots.resolve(e)
        for (step in 0 until 8) {
            cur = when (val c = cur) {
                is Expr.Trunc -> roots.resolve(c.a)
                is Expr.Ext -> roots.resolve(c.a)
                is Expr.Binary -> {
                    if (allowBoolMask && c.op == BinOp.AND) {
                        when {
                            isOneMask(c.b, roots, binary) -> roots.resolve(c.a)
                            isOneMask(c.a, roots, binary) -> roots.resolve(c.b)
                            else -> break
                        }
                    } else {
                        break
                    }
                }
                else -> break
            }
        }
        if (cur is Expr.Entry && cur.loc == Loc.Reg(reg)) return true
        if (cur is Expr.Use) {
            val sv = cur.value
            if (!visited.add(sv)) return true
            if (sv.isPhi) {
                val ins = sv.phiInputs?.values
                return !ins.isNullOrEmpty() && ins.any { it !== cur } && ins.all {
                    isEntryParam(ssa, it, reg, roots, visited, depth + 1, binary, allowBoolMask)
                }
            }
            return sv.def?.let { isEntryParam(ssa, it, reg, roots, visited, depth + 1, binary, allowBoolMask) } == true
        }
        if (cur is Expr.Load) {
            val (lb, loff) = addConst(cur.address, roots)
            if (lb == Expr.Entry(ssa.abi.spLoc, 8)) {
                val stored = ArrayList<Expr>()
                for (b in ssa.blocks.values) for (st in b.stmts) if (st is Stmt.Store) {
                    val (sb, soff) = addConst(st.target, roots)
                    if (sb == Expr.Entry(ssa.abi.spLoc, 8) && soff == loff) stored.add(st.value)
                }
                return stored.isNotEmpty() && stored.all {
                    isEntryParam(ssa, it, reg, roots, visited, depth + 1, binary, allowBoolMask)
                }
            }
        }
        return false
    }

    private fun isOneMask(e: Expr, roots: ExpressionRoots, binary: BinaryFile?): Boolean {
        var cur = roots.resolve(e)
        for (step in 0 until 6) {
            cur = when (val c = cur) {
                is Expr.Trunc -> roots.resolve(c.a)
                is Expr.Ext -> roots.resolve(c.a)
                else -> break
            }
        }
        if (cur is Expr.Const) return cur.value == 1L
        if (cur is Expr.Load && binary != null && cur.width in setOf(1, 2, 4, 8)) {
            val (base, off) = addConst(cur.address, roots)
            val memAddr = when {
                base is Expr.Const -> base.value + off
                TargetAbi.isHeapBaseEntry(base) -> binary.svmHeapAddr - binary.getHeapBaseOffset() + off
                else -> null
            } ?: return false
            if (!binary.isReadOnlyMemory(memAddr, cur.width)) return false
            return try {
                val data = binary.readMemory(memAddr, cur.width)
                if (data.size < cur.width) return false
                var v = 0L
                for (i in 0 until cur.width) v = v or ((data[i].toLong() and 0xffL) shl (8 * i))
                v == 1L
            } catch (_: Throwable) {
                false
            }
        }
        return false
    }

    private fun isCompressedEntryParam(
        ssa: SsaFunction,
        e: Expr,
        reg: String,
        roots: ExpressionRoots,
        visited: MutableSet<SsaValue> = HashSet(),
        depth: Int = 0
    ): Boolean {
        if (depth > 8) return false
        var cur = roots.resolve(e)
        for (step in 0 until 6) {
            cur = when (val c = cur) {
                is Expr.Trunc -> roots.resolve(c.a)
                is Expr.Ext -> roots.resolve(c.a)
                is Expr.Select -> {
                    val y = roots.resolve(c.yes)
                    val n = roots.resolve(c.no)
                    if (isZeroConst(n, roots)) y else if (isZeroConst(y, roots)) n else return false
                }
                else -> break
            }
        }
        if (cur is Expr.Use) {
            val sv = cur.value
            if (!visited.add(sv)) return true
            if (sv.isPhi) {
                val ins = sv.phiInputs?.values
                return !ins.isNullOrEmpty() && ins.all { isCompressedEntryParam(ssa, it, reg, roots, visited, depth + 1) }
            }
            return sv.def?.let { isCompressedEntryParam(ssa, it, reg, roots, visited, depth + 1) } == true
        }
        val bin = cur as? Expr.Binary ?: return false
        if (bin.op != BinOp.SHR && bin.op != BinOp.SAR) return false
        if ((roots.resolve(bin.b) as? Expr.Const)?.value != 3L) return false
        val sub = roots.resolve(bin.a) as? Expr.Binary ?: return false
        if (sub.op != BinOp.SUB || roots.resolve(sub.b) != Expr.Entry(ssa.abi.heapBaseLoc, 8)) return false
        return isEntryParam(ssa, sub.a, reg, roots)
    }

    private fun isZeroConst(e: Expr, roots: ExpressionRoots): Boolean {
        var cur = roots.resolve(e)
        while (cur is Expr.Trunc || cur is Expr.Ext) {
            cur = roots.resolve(if (cur is Expr.Trunc) cur.a else (cur as Expr.Ext).a)
        }
        return (cur as? Expr.Const)?.value == 0L
    }

    private fun addConst(e: Expr, roots: ExpressionRoots, stopAtSsa: Boolean = false): Pair<Expr, Long> {
        var cur = e
        var off = 0L
        for (step in 0 until 16) {
            val r = if (stopAtSsa && cur is Expr.Use) cur else roots.resolve(cur)
            if (r is Expr.Binary && r.op == BinOp.ADD && r.width == 8) {
                val c = roots.resolve(r.b) as? Expr.Const
                if (c != null) {
                    off += c.value
                    cur = r.a
                } else return r to off
            } else {
                return r to off
            }
        }
        return cur to off
    }
}
