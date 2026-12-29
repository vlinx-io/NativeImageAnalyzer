package io.vlinx.image.analyzer.core

import io.vlinx.image.analyzer.binfile.BinaryFile
import io.vlinx.image.analyzer.ir1.analysis.NativeStaticInitialization
import java.util.WeakHashMap

/**
 * Binary-proved constructor metadata from `DynamicHub$ReflectionMetadata`,
 * locating the encoding array and hub/metadata index offsets directly from
 * `Class`/`DynamicHub` -> `ReflectionMetadataDecoderImpl.parseConstructors`.
 */
internal class EncodedReflectionConstructors private constructor(
    private val binary: BinaryFile,
    private val profile: Profile?
) {
    data class Parameter(
        val type: String,
        val name: String?,
        val annotations: List<String>
    )

    data class Constructor(
        val owner: String,
        val modifiers: Int,
        val parameters: List<Parameter>,
        val annotations: List<String>,
        val exceptions: List<String>,
        val accessor: Int
    ) {
        val isPublic: Boolean get() = (modifiers and 0x0001) != 0
    }

    private data class Profile(
        val hubField: Long,
        val indexField: Long,
        val encoding: ByteArray,
        val classNames: List<String>,
        val memberNames: List<String>,
        val otherStrings: List<String>,
        val hasConditions: Boolean,
        val hubModifiers: (String) -> Int?
    )

    private val cache = HashMap<String, List<Constructor>?>()

    fun forClass(className: String): List<Constructor>? {
        val p = profile ?: return null
        if (cache.containsKey(className)) return cache[className]
        val result = decodeClass(p, className)
        cache[className] = result
        return result
    }

    private fun decodeClass(p: Profile, className: String): List<Constructor>? {
        val hubs = Hubs.of(binary)
        val hub = hubs.hub(className) ?: return null
        val base = hubs.metadataObjectOf(hub.offset) ?: return null
        val meta = binary.readHeapReference(base, p.hubField) ?: return null
        if (binary.heapObjectClassName(meta) != "com.oracle.svm.core.hub.DynamicHub\$ReflectionMetadata") return null
        val index = binary.readHeapWord(meta, p.indexField) ?: return null
        if (index < 0 || index >= p.encoding.size) return null
        val records = ReflectionConstructorEncoding.constructors(
            p.encoding, index, p.classNames, p.memberNames, p.otherStrings, p.hasConditions
        ) ?: return null
        val out = ArrayList<Constructor>()
        for (rec in records) {
            if (!rec.complete || rec.heapObject != null) continue
            val rawParams = rec.parameters ?: continue
            val paramAnns = ReflectionAnnotationEncoding.parameters(
                p.encoding, rec.parameterAnnotations, rawParams.size,
                p.classNames, p.memberNames, p.hubModifiers, p.otherStrings
            ) ?: return null
            val ctorAnns = ReflectionAnnotationEncoding.annotations(
                p.encoding, rec.annotations, p.classNames, p.memberNames, p.hubModifiers, p.otherStrings
            ) ?: return null
            val exceptions = rec.exceptions.orEmpty().mapNotNull { normalizeType(it) }
            if (exceptions.size != rec.exceptions.orEmpty().size) return null
            val rparams = rec.reflectParameters
            val params = rawParams.mapIndexed { i, raw ->
                val type = normalizeType(raw) ?: return null
                val rname = rparams?.getOrNull(i)?.name?.takeIf(::isValidJavaIdentifier)
                Parameter(type, rname, paramAnns[i])
            }
            out.add(Constructor(className, rec.modifiers, params, ctorAnns, exceptions, rec.accessor ?: -1))
        }
        return out
    }

    companion object {
        private val instances = WeakHashMap<BinaryFile, EncodedReflectionConstructors>()

        fun of(binary: BinaryFile): EncodedReflectionConstructors = synchronized(instances) {
            instances.getOrPut(binary) { EncodedReflectionConstructors(binary, discover(binary)) }
        }

        private fun normalizeType(raw: String): String? {
            if (raw.isBlank() || "$$" in raw) return null
            if (!raw.startsWith("[")) {
                return if ('$' in raw) raw.replace('$', '.') else raw
            }
            var dims = 0
            var i = 0
            while (i < raw.length && raw[i] == '[') { dims++; i++ }
            if (i >= raw.length) return null
            val base = when (raw[i]) {
                'B' -> if (i + 1 == raw.length) "byte" else return null
                'C' -> if (i + 1 == raw.length) "char" else return null
                'D' -> if (i + 1 == raw.length) "double" else return null
                'F' -> if (i + 1 == raw.length) "float" else return null
                'I' -> if (i + 1 == raw.length) "int" else return null
                'J' -> if (i + 1 == raw.length) "long" else return null
                'S' -> if (i + 1 == raw.length) "short" else return null
                'Z' -> if (i + 1 == raw.length) "boolean" else return null
                'L' -> if (raw.endsWith(";") && raw.length > i + 2) raw.substring(i + 1, raw.length - 1).replace('$', '.') else return null
                else -> return null
            }
            return base + "[]".repeat(dims)
        }

        private val KEYWORDS = setOf(
            "abstract", "assert", "boolean", "break", "byte", "case", "catch", "char", "class", "const",
            "continue", "default", "do", "double", "else", "enum", "extends", "final", "finally", "float",
            "for", "goto", "if", "implements", "import", "instanceof", "int", "interface", "long", "native",
            "new", "package", "private", "protected", "public", "return", "short", "static", "strictfp",
            "super", "switch", "synchronized", "this", "throw", "throws", "transient", "try", "void",
            "volatile", "while", "true", "false", "null", "var", "yield", "record", "sealed", "permits"
        )

        fun isValidJavaIdentifier(s: String): Boolean =
            s.isNotEmpty() && s !in KEYWORDS && Character.isJavaIdentifierStart(s[0]) &&
                s.drop(1).all(Character::isJavaIdentifierPart)

        private fun discover(binary: BinaryFile): Profile? {
            val mapping = binary.svmMapping()
            val fields = mapping.getFields() ?: return null
            val hubs = Hubs.of(binary)
            val metaHub = hubs.hub("com.oracle.svm.core.hub.DynamicHub\$ReflectionMetadata") ?: return null
            val parseTarget = mapping.getMappedMethods().values.firstOrNull {
                it.qualifiedName == "com.oracle.svm.core.reflect.target.ReflectionMetadataDecoderImpl.parseConstructors" ||
                    it.qualifiedName == "com.oracle.svm.core.code.RuntimeMetadataDecoderImpl.parseConstructors"
            } ?: return null
            val isG25 = parseTarget.qualifiedName.startsWith("com.oracle.svm.core.code.RuntimeMetadataDecoderImpl.")
            val encoding = findEncodingArray(binary, parseTarget.address)
                ?: (if (isG25) findEncodingArrayFromSingleton(binary, hubs, "com.oracle.svm.core.code.RuntimeMetadataEncoding") else null)
                ?: return null
            val callers = mapping.getMappedMethods().values.filter {
                it.className in setOf("java.lang.Class", "com.oracle.svm.core.hub.DynamicHub") &&
                    it.methodName in setOf("getConstructors", "getDeclaredConstructors", "getDeclaredConstructors0")
            }
            val abi = TargetAbi.of(binary)
            val pairs = LinkedHashSet<Pair<Long, Long>>()
            for (caller in callers) {
                val flow = NativeStaticInitialization.graph(binary, caller.address, true) ?: continue
                val ssa = try { SsaBuilder(flow, abi) { mapping.getMethodName(it) }.build() } catch (_: Throwable) { continue }
                for (block in ssa.blocks.values) {
                    for (st in block.stmts) {
                        if (st !is Stmt.Call || st.site.target != parseTarget.address) continue
                        val indexExpr = st.site.env[ssa.abi.intArg(2)] ?: continue
                        val pair = matchMetadataSlot(binary, ssa, indexExpr, metaHub.offset) ?: continue
                        pairs.add(pair)
                    }
                }
            }
            val (hubField, indexField) = pairs.singleOrNull() ?: return null
            val otherStrings = if (isG25) fields.otherStrings else fields.memberNames
            return Profile(hubField, indexField, encoding, fields.classNames, fields.memberNames, otherStrings, isG25, hubs::modifiers)
        }

        private fun findEncodingArrayFromSingleton(binary: BinaryFile, hubs: Hubs, encodingType: String): ByteArray? {
            val encHub = hubs.hub(encodingType) ?: return null
            val size = hubs.instanceSize(encodingType)?.takeIf { it in 8..256 } ?: return null
            val heapBase = binary.getHeapBaseOffset()
            val heapEnd = binary.getHeapEndOffset()
            val chunk = 1 shl 20
            val found = ArrayList<Long>()
            var at = heapBase
            while (at < heapEnd) {
                val len = minOf(chunk.toLong(), heapEnd - at).toInt() and 7.inv()
                if (len <= 0) break
                val data = try { binary.readHeapBytes(at, len) } catch (_: Throwable) { break }
                var i = 0
                while (i + 4 <= len) {
                    val v = (data[i].toLong() and 0xff) or ((data[i + 1].toLong() and 0xff) shl 8) or
                        ((data[i + 2].toLong() and 0xff) shl 16) or ((data[i + 3].toLong() and 0xff) shl 24)
                    if ((((v and 0xffffffffL) ushr 5) shl 3) == encHub.offset) found.add(at + i)
                    i += 8
                }
                at += len
            }
            val obj = found.singleOrNull() ?: return null
            val arrRef = (4L..size.toLong() - 4 step 4).mapNotNull { off ->
                binary.readHeapReference(obj, off)?.takeIf { binary.heapObjectClassName(it) == "[B" }
            }.singleOrNull() ?: return null
            val len = binary.readIntFromHeap(arrRef + 4)
            if (len <= 0 || len > 32 * 1024 * 1024) return null
            return binary.readHeapBytes(arrRef + 8, len)
        }

        private fun findEncodingArray(binary: BinaryFile, parseAddr: Long): ByteArray? {
            val abi = TargetAbi.of(binary)
            val flow = NativeStaticInitialization.graph(binary, parseAddr, true) ?: return null
            val ssa = try { SsaBuilder(flow, abi).build() } catch (_: Throwable) { return null }
            val roots = ExpressionRoots()
            val r14 = Expr.Entry(ssa.abi.heapBaseLoc, 8)
            val rdx = Expr.Entry(ssa.abi.intArg(2), 8)
            fun staticByteArrayOffset(e: Expr): Long? {
                val x = roots.resolve(e) as? Expr.Binary ?: return null
                if (x.op != BinOp.ADD || x.width != 8) return null
                val scaled = when {
                    roots.resolve(x.a) == r14 -> roots.resolve(x.b)
                    roots.resolve(x.b) == r14 -> roots.resolve(x.a)
                    else -> return null
                } as? Expr.Binary ?: return null
                if (scaled.op != BinOp.MUL || roots.resolve(scaled.b) != Expr.Const(8, 8)) return null
                val inner = roots.resolve(scaled.a)
                val load = (if (inner is Expr.Ext && !inner.signed) roots.resolve(inner.a) else inner) as? Expr.Load ?: return null
                if (load.width != 4) return null
                val (base, off) = addConst(load.address)
                if (base != r14 || off <= 0) return null
                val arrRef = readStaticHeapReference(binary, off) ?: return null
                return arrRef.takeIf { binary.heapObjectClassName(it) == "[B" }
            }
            fun usesIndexParam(e: Expr): Boolean {
                var ok = false
                fun walk(cur: Expr, depth: Int = 0) {
                    if (depth > 8) return
                    when (val x = roots.resolve(cur)) {
                        rdx -> ok = true
                        is Expr.Ext -> walk(x.a, depth + 1)
                        is Expr.Trunc -> walk(x.a, depth + 1)
                        else -> {}
                    }
                }
                walk(e)
                return ok
            }
            val candidates = LinkedHashSet<Long>()
            for (b in ssa.blocks.values) {
                for (st in b.stmts) {
                    val v = (st as? Stmt.Assign)?.value?.def ?: continue
                    SsaBuilder.rewrite(v) { n ->
                        if (n is Expr.Load && n.width == 1) {
                            val terms = ArrayList<Expr>()
                            fun flatTop(x: Expr) {
                                val rx = roots.resolve(x)
                                val src = (x as? Expr.Use)?.let { roots.resolve(x) } ?: rx
                                if (src is Expr.Binary && src.op == BinOp.ADD && src.width == 8 &&
                                    staticByteArrayOffset(src) == null) {
                                    flatTop(src.a); flatTop(src.b)
                                } else terms.add(src)
                            }
                            flatTop(n.address)
                            if (terms.any { it == Expr.Const(8, 8) } && terms.any(::usesIndexParam)) {
                                terms.firstNotNullOfOrNull(::staticByteArrayOffset)?.let(candidates::add)
                            }
                        }
                        null
                    }
                }
            }
            val arrRef = candidates.singleOrNull() ?: return null
            val len = binary.readIntFromHeap(arrRef + 4)
            if (len <= 0 || len > 32 * 1024 * 1024) return null
            return binary.readHeapBytes(arrRef + 8, len)
        }

        /** Match `indexExpr = zext(load4[(r14 + indexField) + (zext(load4[entry(rdi) + hubField]) * 8)])`. */
        private fun matchMetadataSlot(binary: BinaryFile, ssa: SsaFunction, indexExpr: Expr, expectedMetaHub: Long): Pair<Long, Long>? {
            val roots = ExpressionRoots()
            fun peel(e: Expr): Expr {
                var cur = e
                repeat(16) {
                    val x = roots.resolve(cur)
                    cur = when {
                        x is Expr.Ext && !x.signed -> x.a
                        x is Expr.Trunc && x.width == 4 -> x.a
                        else -> return x
                    }
                }
                return cur
            }
            val loadIdx = peel(indexExpr) as? Expr.Load ?: return null
            if (loadIdx.width != 4) return null
            val (baseIdx, indexField) = addConst(loadIdx.address)
            if (indexField !in 4L..128L || indexField % 4L != 0L) return null
            val addMeta = roots.resolve(baseIdx) as? Expr.Binary ?: return null
            if (addMeta.op != BinOp.ADD) return null
            val r14 = Expr.Entry(ssa.abi.heapBaseLoc, 8)
            val arg0 = Expr.Entry(ssa.abi.intArg(0), 8)
            val scaledMeta = when {
                roots.resolve(addMeta.a) == r14 -> roots.resolve(addMeta.b)
                roots.resolve(addMeta.b) == r14 -> roots.resolve(addMeta.a)
                else -> return null
            } as? Expr.Binary ?: return null
            if (scaledMeta.op != BinOp.MUL || roots.resolve(scaledMeta.b) != Expr.Const(8, 8)) return null
            val loadHubMeta = peel(scaledMeta.a) as? Expr.Load ?: return null
            if (loadHubMeta.width != 4) return null
            val (hubBase, hubField) = addConst(loadHubMeta.address)
            if (hubField !in 4L..512L || hubField % 4L != 0L) return null
            val hubs = Hubs.of(binary)
            if (hubs.companionFieldOffset > 0) {
                val addComp = roots.resolve(hubBase) as? Expr.Binary ?: return null
                if (addComp.op != BinOp.ADD) return null
                val scaledComp = when {
                    roots.resolve(addComp.a) == r14 -> roots.resolve(addComp.b)
                    roots.resolve(addComp.b) == r14 -> roots.resolve(addComp.a)
                    else -> return null
                } as? Expr.Binary ?: return null
                if (scaledComp.op != BinOp.MUL || roots.resolve(scaledComp.b) != Expr.Const(8, 8)) return null
                val loadComp = peel(scaledComp.a) as? Expr.Load ?: return null
                if (loadComp.width != 4) return null
                val (compBase, compOff) = addConst(loadComp.address)
                if (compOff != hubs.companionFieldOffset.toLong() || peel(compBase) != arg0) return null
            } else {
                if (peel(hubBase) != arg0) return null
            }
            // Verify against actual heap DynamicHubs / DynamicHubCompanions that hubField points to ReflectionMetadata.
            val hasValidMeta = hubs.allHubs().any { h ->
                hubs.metadataObjectOf(h.offset)?.let { base ->
                    binary.readHeapReference(base, hubField)?.let { m ->
                        binary.heapObjectClassName(m) == "com.oracle.svm.core.hub.DynamicHub\$ReflectionMetadata"
                    }
                } == true
            }
            if (!hasValidMeta) return null
            return hubField to indexField
        }

        private fun readStaticHeapReference(binary: BinaryFile, heapRelativeOffset: Long): Long? {
            if (heapRelativeOffset <= 0 || heapRelativeOffset + 4 > binary.getHeapEndOffset()) return null
            val raw = try { binary.readIntFromHeap(heapRelativeOffset) } catch (_: Throwable) { return null }
            if (raw == 0) return null
            val target = (raw.toLong() and 0xFFFFFFFFL) * 8L
            return target.takeIf { it in binary.getHeapBaseOffset() until binary.getHeapEndOffset() }
        }

        private fun addConst(e: Expr): Pair<Expr, Long> {
            val roots = ExpressionRoots()
            val nonConst = ArrayList<Expr>()
            var off = 0L
            fun collect(x: Expr) {
                val rx = roots.resolve(x)
                if (rx is Expr.Binary && rx.op == BinOp.ADD && rx.width == 8) {
                    collect(rx.a); collect(rx.b)
                } else if (rx is Expr.Const) {
                    off += rx.value
                } else {
                    nonConst.add(rx)
                }
            }
            collect(e)
            if (nonConst.isEmpty()) return Expr.Const(0, 8) to off
            var combined = nonConst[0]
            for (i in 1 until nonConst.size) {
                combined = Expr.Binary(BinOp.ADD, combined, nonConst[i], 8)
            }
            return combined to off
        }
    }
}
