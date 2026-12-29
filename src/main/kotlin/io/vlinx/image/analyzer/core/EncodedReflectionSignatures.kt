package io.vlinx.image.analyzer.core

import io.vlinx.image.analyzer.binfile.BinaryFile
import io.vlinx.image.analyzer.ir1.analysis.*

/** Bind packed reflection metadata to code through its actual accessor.
 * Runtime ABI names identify readers/writers; all field displacements, array
 * identities and executable addresses come from this binary. */
internal class EncodedReflectionSignatures private constructor(private val binary: BinaryFile) {
    private val mapping = binary.svmMapping()
    private val hubs = Hubs.of(binary)
    private data class BoundMethod(val signature: CoreSignature, val record: ReflectionMethodEncoding.Method)
    data class ReflectedMethod(
        val owner: String,
        val name: String,
        val modifiers: Int,
        val params: List<String>,
        val returnType: String,
        val annotations: List<String>,
        val parameterAnnotations: List<List<String>>,
        val hasAccessor: Boolean,
        val genericSignature: String? = null
    )
    private val cache = HashMap<String, Map<Long, BoundMethod>>()
    private val declaredMethodsCache = HashMap<String, List<ReflectedMethod>>()
    private val fieldCache = HashMap<String, List<ReflectionFieldEncoding.Field>?>()
    data class Annotations(
        val method: List<String>,
        val parameters: List<List<String>>,
        val parameterNames: List<String?> = emptyList(),
        val genericSignature: String? = null
    )
    private data class Profile(val hubField: Long, val indexField: Long, val encoding: ByteArray,
                               val objects: Long, val targetField: Long, val adapterField: Long,
                               val names: Long, val encodingObject: Long,
                               val otherStringsOffset: Long = -1L,
                               val hasConditions: Boolean = false)
    private var discoveryStage = "start"
    private val profile by lazy { discover().also {
        if (System.getenv("NIA_SIG_DEBUG") == "1") io.vlinx.logging.Logger.INFO("encoded-reflection profile ${if (it == null) "rejected" else "proved"} at $discoveryStage")
    } }
    private fun graph(name: String): NativeValueFlow? {
        val method = mapping.methodsByQualifiedName(name).singleOrNull() ?: return null
        val f = NativeStaticInitialization.graph(binary, method.address) ?: return null
        return NativeValueFlow.create(f.instructions.values.toList(), true, f.exceptionTargets, f.terminatingCalls, f.preservedCalls)
    }
    private fun path(name: String) = graph(name)?.let { RuntimeLayoutPath.read(it.instructions) }
    private fun paths(name: String): List<RuntimeLayoutPath.Result> =
        mapping.methodsByQualifiedName(name).mapNotNull { m ->
            val f = NativeStaticInitialization.graph(binary, m.address) ?: return@mapNotNull null
            val flow = NativeValueFlow.create(f.instructions.values.toList(), true, f.exceptionTargets, f.terminatingCalls, f.preservedCalls)
                ?: return@mapNotNull null
            RuntimeLayoutPath.read(flow.instructions)
        }
    private val abi = TargetAbi.of(binary)
    private val heap = RuntimeLayoutPath.reg(abi.heapBaseReg)
    private val receiver = RuntimeLayoutPath.reg(abi.javaIntParams[0])
    private fun displacement(value: RuntimeLayoutPath.Value, base: RuntimeLayoutPath.Value): Long? =
        (value + base.times(-1)).takeIf { it.terms.isEmpty() }?.offset
    private fun referenceSlot(value: RuntimeLayoutPath.Value): Long? {
        val relative = value + heap.times(-1)
        val term = relative.terms.entries.singleOrNull() ?: return null
        if (relative.offset != 0L || term.value != 8L) return null
        val load = term.key as? RuntimeLayoutPath.Atom.Load ?: return null
        return if (load.bytes == 4) displacement(load.address, heap) else null
    }
    private fun boundedField(type: String, offset: Long, bytes: Int): Boolean =
        hubs.fixedFieldsSize(type)?.let { offset >= 4 && offset + bytes <= it && offset % minOf(bytes, 4) == 0L } == true

    private fun nestedFields(load: RuntimeLayoutPath.Atom.Load, metadataType: String): Pair<Long, Long>? {
        if (load.bytes != 4) return null
        val relative = load.address + heap.times(-1)
        val term = relative.terms.entries.singleOrNull() ?: return null
        val parent = term.key as? RuntimeLayoutPath.Atom.Load ?: return null
        if (term.value != 8L || parent.bytes != 4) return null
        val indexField = relative.offset
        if (!boundedField(metadataType, indexField, 4)) return null
        if (hubs.companionFieldOffset > 0) {
            val compRel = parent.address + heap.times(-1)
            val compTerm = compRel.terms.entries.singleOrNull() ?: return null
            val compLoad = compTerm.key as? RuntimeLayoutPath.Atom.Load ?: return null
            if (compTerm.value != 8L || compLoad.bytes != 4) return null
            val compOff = displacement(compLoad.address, receiver) ?: return null
            if (compOff != hubs.companionFieldOffset.toLong()) return null
            val metaField = compRel.offset
            if (!boundedField(hubs.metadataObjectType(), metaField, 4)) return null
            return metaField to indexField
        }
        val hubField = displacement(parent.address, receiver) ?: return null
        if (!boundedField("java.lang.Class", hubField, 4)) return null
        return hubField to indexField
    }

    private val classAnnotationFields: Pair<Long, Long>? by lazy {
        // This path passes the nested field specifically as parseByteArray's
        // index argument. A coincidental load in a Class method is insufficient.
        val reader = path("java.lang.Class.createAnnotationData")
        if (reader != null) {
            val call = reader.terminal
            val targetName = if (NativeValueFlow.isCall(call)) NativeValueFlow.callTarget(call)?.let { mapping.getMethodInfo(it)?.qualifiedName } else null
            if (targetName in setOf("$DECODER.parseByteArray", "$DECODER_G25.parseByteArray")) {
                val load = reader.registers[abi.javaIntParams[1]]?.singleLoad(4)
                val pair = load?.let { nestedFields(it, HUB_METADATA) }
                val raw = path("java.lang.Class.getRawAnnotations")
                if (pair != null && raw != null && raw.loads.any { nestedFields(it, HUB_METADATA) == pair }) {
                    return@lazy pair
                }
            }
        }
        if (hubs.companionFieldOffset > 0) {
            val rawPaths = paths("java.lang.Class.getRawAnnotations")
            val fromInlined = rawPaths.filter { encodingObject(it) != null }
                .flatMap { r -> r.loads.mapNotNull { nestedFields(it, HUB_METADATA) } }
                .distinct().singleOrNull()
            if (fromInlined != null) return@lazy fromInlined
            return@lazy proveMetadataSlotG25(
                setOf("getRawAnnotations", "createAnnotationData"),
                "$DECODER_G25.parseByteArray",
                abi.javaIntParams[1],
                HUB_METADATA
            )
        }
        null
    }

    private fun uniqueCompanionField(targetType: String): Long? {
        val compType = hubs.metadataObjectType()
        val compSize = hubs.fixedFieldsSize(compType)?.takeIf { it in 16..512 } ?: return null
        val companions = hubs.allHubs().mapNotNull { hubs.metadataObjectOf(it.offset) }
        if (companions.isEmpty()) return null
        return (4L..compSize.toLong() - 4L step 4L).filter { off ->
            var seenTarget = false
            for (c in companions) {
                val ref = binary.readHeapReference(c, off) ?: continue
                if (binary.heapObjectClassName(ref) != targetType) return@filter false
                seenTarget = true
            }
            seenTarget
        }.singleOrNull()
    }

    private fun proveMetadataSlotG25(
        callerMethods: Set<String>,
        parseMethodName: String,
        argReg: String,
        metadataType: String
    ): Pair<Long, Long>? {
        val parseTarget = mapping.methodsByQualifiedName(parseMethodName).singleOrNull() ?: return null
        val callers = mapping.getMappedMethods().values.filter {
            it.className in setOf("java.lang.Class", "com.oracle.svm.core.hub.DynamicHub") &&
                it.methodName in callerMethods
        }
        if (callers.isEmpty()) return null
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
        fun addConst(e: Expr): Pair<Expr, Long> {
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
        val r14 = Expr.Entry(abi.heapBaseLoc, 8)
        fun extractScaledRefLoad(baseExpr: Expr): Pair<Expr, Long>? {
            val add = roots.resolve(baseExpr) as? Expr.Binary ?: return null
            if (add.op != BinOp.ADD) return null
            val scaled = when {
                roots.resolve(add.a) == r14 -> roots.resolve(add.b)
                roots.resolve(add.b) == r14 -> roots.resolve(add.a)
                else -> return null
            } as? Expr.Binary ?: return null
            if (scaled.op != BinOp.MUL || roots.resolve(scaled.b) != Expr.Const(8, 8)) return null
            val ld = peel(scaled.a) as? Expr.Load ?: return null
            if (ld.width != 4) return null
            return addConst(ld.address)
        }
        val pairs = LinkedHashSet<Pair<Long, Long>>()
        for (caller in callers) {
            val flow = NativeStaticInitialization.graph(binary, caller.address, true) ?: continue
            val ssa = try { SsaBuilder(flow, abi) { mapping.getMethodName(it) }.build() } catch (_: Throwable) { continue }
            for (block in ssa.blocks.values) {
                for (st in block.stmts) {
                    if (st !is Stmt.Call || st.site.target != parseTarget.address) continue
                    val indexExpr = st.site.env[Loc.Reg(argReg)] ?: continue
                    val loadIdx = peel(indexExpr) as? Expr.Load ?: continue
                    if (loadIdx.width != 4) continue
                    val (idxBase, indexField) = addConst(loadIdx.address)
                    if (!boundedField(metadataType, indexField, 4)) continue
                    val peeledBase = peel(idxBase)
                    // Case 1: 3-arg helper `getDeclaredMethods0(publicOnly, reflectionMetadata, layerNum)`
                    // receives `reflectionMetadata` directly in arg2 (`rdx` / `x2`).
                    if (peeledBase == Expr.Entry(abi.intArg(2), 8)) {
                        val metaField = uniqueCompanionField(metadataType) ?: continue
                        pairs.add(metaField to indexField)
                        continue
                    }
                    // Case 2: 2-hop `entry(arg0) -> companionOff -> metaField -> indexField`.
                    val (compBase, metaField) = extractScaledRefLoad(idxBase) ?: continue
                    if (!boundedField(hubs.metadataObjectType(), metaField, 4)) continue
                    val (hubBase, compOff) = extractScaledRefLoad(compBase) ?: continue
                    if (compOff != hubs.companionFieldOffset.toLong() || peel(hubBase) != Expr.Entry(abi.intArg(0), 8)) continue
                    val verified = hubs.allHubs().any { h ->
                        hubs.metadataObjectOf(h.offset)?.let { c ->
                            binary.readHeapReference(c, metaField)?.let { m ->
                                binary.heapObjectClassName(m) == metadataType
                            }
                        } == true
                    }
                    if (verified) pairs.add(metaField to indexField)
                }
            }
        }
        return pairs.singleOrNull()
    }

    private val hubGenericSignatureField: Long? by lazy {
        val homeJdk = PlatformJdk.homeFor(binary) ?: return@lazy null
        val probes = listOf(
            "java.util.ArrayList", "java.util.HashMap", "java.lang.String",
            "java.lang.Comparable", "java.util.List", "java.util.Optional", "java.util.Map"
        ).mapNotNull { cls ->
            val hub = hubs.hub(cls) ?: return@mapNotNull null
            val metaBase = hubs.metadataObjectOf(hub.offset) ?: return@mapNotNull null
            val bytes = io.vlinx.image.analyzer.codegen.PlatformMethodLines.classBytesFromJdk(cls, homeJdk) ?: return@mapNotNull null
            val sig = runCatching { io.vlinx.image.analyzer.codegen.PlatformBytecode.readClass(bytes).signature }.getOrNull()
                ?.takeIf { it.isNotEmpty() } ?: return@mapNotNull null
            metaBase to sig
        }
        if (probes.size < 3) return@lazy null
        val classSize = hubs.fixedFieldsSize(hubs.metadataObjectType())?.takeIf { it in 16..512 } ?: 128
        (4L..classSize.toLong() - 4L step 4L).filter { off ->
            probes.all { (base, expected) ->
                val ref = binary.readHeapReference(base, off) ?: return@all false
                if (binary.heapObjectClassName(ref) != "java.lang.String") return@all false
                (binary.getInstanceFromHeap(ref)?.value as? io.vlinx.image.analyzer.ir0.analysis.data.instance.StringInstanceInfo)?.value == expected
            }
        }.singleOrNull()
    }

    /** Proved JVM class generic signature from DynamicHub/DynamicHubCompanion, 3-way verified against JDK bytecode. */
    fun classGenericSignature(owner: String): String? {
        val off = hubGenericSignatureField ?: return null
        val hub = hubs.hub(owner) ?: return null
        val base = hubs.metadataObjectOf(hub.offset) ?: return null
        val ref = binary.readHeapReference(base, off) ?: return null
        if (binary.heapObjectClassName(ref) != "java.lang.String") return null
        return (binary.getInstanceFromHeap(ref)?.value as? io.vlinx.image.analyzer.ir0.analysis.data.instance.StringInstanceInfo)?.value
            ?.takeIf { it.isNotEmpty() }
    }

    private fun otherStringTable(p: Profile, fields: io.vlinx.image.analyzer.meta.svm.SVMHeapScanner.ImageCodeInfoFields): List<String> =
        if (p.hasConditions) fields.otherStrings else fields.memberNames

    /** Null means unavailable or unsupported, never a fabricated annotation. */
    fun classAnnotations(owner: String): List<String>? {
        val p = profile ?: return null
        val (hubField, indexField) = classAnnotationFields ?: return null
        val hub = hubs.hub(owner) ?: return null
        val base = hubs.metadataObjectOf(hub.offset) ?: return null
        val metadata = binary.readHeapReference(base, hubField) ?: return emptyList()
        if (binary.heapObjectClassName(metadata) != HUB_METADATA) return null
        val index = binary.readHeapWord(metadata, indexField) ?: return null
        if (index == -1) return emptyList()
        val blob = ReflectionMethodEncoding.blob(p.encoding, index) ?: return null
        val fields = mapping.getFields() ?: return null
        return ReflectionAnnotationEncoding.annotations(p.encoding, blob, fields.classNames, fields.memberNames, hubs::modifiers, otherStringTable(p, fields))
    }

    data class AnnotationElement(
        val name: String,
        val returnType: String,
        val annotations: List<String>,
        val defaultValue: String?
    )

    data class AnnotationDeclaration(
        val modifiers: Int,
        val metaAnnotations: List<String>,
        val elements: List<AnnotationElement>
    )

    private val reflectionMetadataClassFlagsField: Long? by lazy {
        val p = profile ?: return@lazy null
        val homeJdk = PlatformJdk.homeFor(binary) ?: return@lazy null
        val metaSize = hubs.fixedFieldsSize(METADATA)?.takeIf { it in 16..256 } ?: return@lazy null
        val probes = listOf(
            "java.lang.Object",
            "java.lang.String",
            "java.lang.Number",
            "java.lang.annotation.Retention",
            "java.lang.annotation.Target",
            "java.lang.annotation.Documented"
        ).mapNotNull { cls ->
            val hub = hubs.hub(cls) ?: return@mapNotNull null
            val base = hubs.metadataObjectOf(hub.offset) ?: return@mapNotNull null
            val meta = binary.readHeapReference(base, p.hubField) ?: return@mapNotNull null
            if (binary.heapObjectClassName(meta) != METADATA) return@mapNotNull null
            val access = io.vlinx.image.analyzer.codegen.PlatformBytecode.classInfoFromJdk(cls, homeJdk)?.access
                ?: return@mapNotNull null
            meta to (access and 0x1FFF)
        }
        if (probes.size < 3) return@lazy null
        val excluded = listOfNotNull(p.indexField, fieldIndex?.second).toSet()
        (4L..metaSize.toLong() - 4L step 4L).filter { off ->
            off !in excluded && probes.all { (meta, expectedLow) ->
                val w = binary.readHeapWord(meta, off) ?: return@all false
                (w and 0xFFFF) == expectedLow
            }
        }.singleOrNull()
    }

    private val annotationAllMethodsBit: Int? by lazy {
        val p = profile ?: return@lazy null
        val flagsOff = reflectionMetadataClassFlagsField ?: return@lazy null
        val homeJdk = PlatformJdk.homeFor(binary) ?: return@lazy null
        val positives = ArrayList<Pair<String, Int>>()
        val negatives = ArrayList<Int>()
        for (h in hubs.allHubs()) {
            val mods = hubs.modifiers(h.name) ?: continue
            if ((mods and 0x2000) == 0) continue
            val jdkMethods = io.vlinx.image.analyzer.codegen.PlatformBytecode.methodsFromJdk(h.name, homeJdk) ?: continue
            val base = hubs.metadataObjectOf(h.offset) ?: continue
            val meta = binary.readHeapReference(base, p.hubField) ?: continue
            if (binary.heapObjectClassName(meta) != METADATA) continue
            val st = binary.readHeapWord(meta, p.indexField) ?: continue
            val fl = binary.readHeapWord(meta, flagsOff) ?: continue
            val jdkNames = jdkMethods.mapTo(HashSet()) { it.name }
            if (st >= 0 && jdkNames.isNotEmpty()) {
                val reflNames = declaredMethods(h.name).mapTo(HashSet()) { it.name }
                if (reflNames.containsAll(jdkNames) && (fl and 0x7FFF0000) != 0) {
                    positives.add(h.name to fl)
                }
            } else if (st < 0 && jdkNames.isNotEmpty()) {
                negatives.add(fl)
            }
        }
        if (positives.size < 2) return@lazy null
        val corePositives = positives.filter { (name, _) ->
            name == "java.lang.annotation.Retention" || name == "java.lang.annotation.Target"
        }
        val activePositives = if (corePositives.size == 2) corePositives else positives
        var common = 0x7FFF0000
        for ((_, fl) in activePositives) common = common and fl
        val surviving = (16..30).map { 1 shl it }.filter { mask ->
            (common and mask) != 0 && negatives.none { (it and mask) != 0 }
        }
        surviving.singleOrNull()
    }

    /**
     * Proves the complete source declaration of an `@interface` annotation strictly from
     * binary reflection metadata (meta-annotations, `allDeclaredMethods` completeness flag,
     * declared element methods and inline default values). Fails closed (`null`) if any part
     * of the annotation contract is unproved or incomplete.
     */
    fun annotationDeclaration(owner: String): AnnotationDeclaration? {
        val p = profile ?: return null
        val fields = mapping.getFields() ?: return null
        val hub = hubs.hub(owner) ?: return null
        val mods = hubs.modifiers(owner) ?: return null
        if ((mods and 0x2000) == 0 || (mods and 0x1000) != 0) return null
        val metaAnns = classAnnotations(owner) ?: return null
        val flagsOff = reflectionMetadataClassFlagsField ?: return null
        val allMethodsBit = annotationAllMethodsBit ?: return null
        val base = hubs.metadataObjectOf(hub.offset) ?: return null
        val meta = binary.readHeapReference(base, p.hubField) ?: return null
        if (binary.heapObjectClassName(meta) != METADATA) return null
        val classFlags = binary.readHeapWord(meta, flagsOff) ?: return null
        if ((classFlags and allMethodsBit) == 0) return null
        val start = binary.readHeapWord(meta, p.indexField) ?: return null
        if (start == -1) return AnnotationDeclaration(mods, metaAnns, emptyList())
        if (start < 0) return null
        val other = otherStringTable(p, fields)
        val records = ReflectionMethodEncoding.methods(p.encoding, start, fields.classNames, fields.memberNames, true, other, p.hasConditions)
            ?: return null
        val elements = ArrayList<AnnotationElement>(records.size)
        for (record in records) {
            if (!record.complete || record.heapObject != null || record.parameters.isNotEmpty()) return null
            val name = record.name?.takeIf {
                javax.lang.model.SourceVersion.isIdentifier(it) && !javax.lang.model.SourceVersion.isKeyword(it)
            } ?: return null
            val retType = if (record.genericSignature != null) {
                io.vlinx.image.analyzer.ClassCodeGenerator.parseMethodGenericJavaTypes(record.genericSignature)?.second
                    ?: return null
            } else {
                record.returnType?.let(::javaType)?.takeIf { it.isNotEmpty() } ?: return null
            }
            if ('$' in retType) return null
            val ann = ReflectionAnnotationEncoding.annotations(
                p.encoding, record.annotations, fields.classNames, fields.memberNames, hubs::modifiers, other
            ) ?: return null
            val defaultVal = record.annotationDefault?.let { blob ->
                ReflectionAnnotationEncoding.elementValue(
                    p.encoding, blob, fields.classNames, fields.memberNames, hubs::modifiers, other
                ) ?: return null
            }
            elements.add(AnnotationElement(name, retType, ann, defaultVal))
        }
        return AnnotationDeclaration(mods, metaAnns, elements)
    }

    fun annotations(target: Long, signature: CoreSignature): Annotations? {
        val bound = cache.getOrPut(signature.owner) { read(signature.owner) }[target] ?: return null
        if (bound.signature != signature) return null
        val p = profile ?: return null
        val fields = mapping.getFields() ?: return null
        val other = otherStringTable(p, fields)
        val record = bound.record
        val method = ReflectionAnnotationEncoding.annotations(p.encoding, record.annotations,
            fields.classNames, fields.memberNames, hubs::modifiers, other) ?: return null
        val params = ReflectionAnnotationEncoding.parameters(p.encoding, record.parameterAnnotations, signature.params.size,
            fields.classNames, fields.memberNames, hubs::modifiers, other) ?: return null
        val pNames = record.parameterNames?.takeIf { it.size == signature.params.size }?.map { nm ->
            nm?.takeIf { javax.lang.model.SourceVersion.isIdentifier(it) && !javax.lang.model.SourceVersion.isKeyword(it) }
        } ?: emptyList()
        val gSig = record.genericSignature?.takeIf { it.isNotBlank() }
        return Annotations(method, params, pNames, gSig)
    }

    private val fieldIndex: Pair<Long, Long>? by lazy {
        val p = profile ?: return@lazy null
        if (p.hasConditions) {
            val readers = paths("java.lang.Class.getDeclaredFields0")
            val fromPath = readers.filter { encodingObject(it) == p.encodingObject || encodingObject(it) == null }
                .flatMap { r -> r.loads.mapNotNull { nestedFields(it, METADATA) } }
                .distinct().singleOrNull()?.takeIf { it.first == p.hubField }
            if (fromPath != null) return@lazy fromPath
            return@lazy proveMetadataSlotG25(
                setOf("getDeclaredFields0", "getDeclaredFields", "getFields"),
                "$DECODER_G25.parseFields",
                abi.javaIntParams[2],
                METADATA
            )?.takeIf { it.first == p.hubField }
        }
        val reader = path("java.lang.Class.getDeclaredFields0") ?: return@lazy null
        if (encodingObject(reader) != p.encodingObject) return@lazy null
        reader.loads.mapNotNull { nestedFields(it, METADATA) }.distinct().singleOrNull()?.takeIf { it.first == p.hubField }
    }

    private fun readFields(owner: String): List<ReflectionFieldEncoding.Field>? {
        val p = profile ?: return null
        val (hubField, indexField) = fieldIndex ?: return null
        val hub = hubs.hub(owner) ?: return null
        val base = hubs.metadataObjectOf(hub.offset) ?: return null
        val metadata = binary.readHeapReference(base, hubField) ?: return emptyList()
        if (binary.heapObjectClassName(metadata) != METADATA) return null
        val index = binary.readHeapWord(metadata, indexField) ?: return null
        if (index == -1) return emptyList()
        val fields = mapping.getFields() ?: return null
        // The mapping represents both null and empty String entries as "".
        // Only an actual zero reference may mean "not a deleted field".
        val nullNames = fields.memberNames.indices.filterTo(hashSetOf()) {
            fields.memberNames[it].isEmpty() && binary.readHeapWord(p.names, 8 + it * 4L) == 0
        }
        val other = otherStringTable(p, fields)
        val nullOther = if (p.hasConditions && p.otherStringsOffset > 0) {
            other.indices.filterTo(hashSetOf()) {
                other[it].isEmpty() && binary.readHeapWord(p.otherStringsOffset, 8 + it * 4L) == 0
            }
        } else nullNames
        return ReflectionFieldEncoding.fields(p.encoding, index, fields.classNames, fields.memberNames, nullNames, other, nullOther, p.hasConditions)
    }

    data class ReflectedField(
        val name: String,
        val type: String,
        val offset: Long?,
        val modifiers: Int,
        val annotations: List<String>,
        val genericSignature: String?
    )

    /**
     * Returns all complete, non-static, non-deleted reflected instance fields declared on [owner]
     * in their exact `DynamicHub$ReflectionMetadata` declaration order.
     */
    fun declaredInstanceFields(owner: String): List<ReflectedField> {
        val records = fieldCache.getOrPut(owner) { readFields(owner) } ?: return emptyList()
        val p = profile ?: return emptyList()
        val fields = mapping.getFields() ?: return emptyList()
        val size = hubs.fixedFieldsSize(owner)
        val out = ArrayList<ReflectedField>()
        for (rec in records) {
            if ((rec.modifiers and 0x0008) != 0) continue
            if (!rec.complete || rec.heapObject != null || rec.deletedReason != null) continue
            val name = rec.name?.takeIf {
                javax.lang.model.SourceVersion.isIdentifier(it) && !javax.lang.model.SourceVersion.isKeyword(it)
            } ?: continue
            val type = rec.type?.let {
                if (it.startsWith("[")) io.vlinx.image.analyzer.util.ClassNameUtils.descriptorToType(it) else it
            }?.takeIf { it.isNotEmpty() } ?: continue
            val off = rec.offset?.toLong()?.takeIf { o ->
                o >= 4L && (size == null || o < size.toLong())
            }
            val anns = ReflectionAnnotationEncoding.annotations(
                p.encoding, rec.annotations, fields.classNames, fields.memberNames, hubs::modifiers, otherStringTable(p, fields)
            ).orEmpty()
            out.add(ReflectedField(name, type, off, rec.modifiers, anns, rec.genericSignature))
        }
        return out
    }

    fun fieldAnnotations(owner: String, offset: Long, type: String): List<String>? {
        val records = fieldCache.getOrPut(owner) { readFields(owner) } ?: return null
        val size = hubs.fixedFieldsSize(owner) ?: return null
        val record = ReflectionFieldEncoding.bound(records, offset, type, size) ?: return null
        val p = profile ?: return null
        val fields = mapping.getFields() ?: return null
        return ReflectionAnnotationEncoding.annotations(p.encoding, record.annotations,
            fields.classNames, fields.memberNames, hubs::modifiers, otherStringTable(p, fields))
    }

    /** Proved reflected field generic signature (e.g. `Ljava/util/List<L...Pet;>;`) when layout-bound. */
    fun fieldGenericSignature(owner: String, offset: Long, type: String): String? {
        val records = fieldCache.getOrPut(owner) { readFields(owner) } ?: return null
        val size = hubs.fixedFieldsSize(owner) ?: return null
        val record = ReflectionFieldEncoding.bound(records, offset, type, size) ?: return null
        return record.genericSignature
    }

    /** Proved reflected field name when the reflection table uniquely binds `(owner, offset, type)`. */
    fun fieldName(owner: String, offset: Long, type: String): String? {
        val records = fieldCache.getOrPut(owner) { readFields(owner) } ?: return null
        val size = hubs.fixedFieldsSize(owner) ?: return null
        val record = ReflectionFieldEncoding.bound(records, offset, type, size) ?: return null
        val name = record.name?.takeIf {
            javax.lang.model.SourceVersion.isIdentifier(it) && !javax.lang.model.SourceVersion.isKeyword(it)
        } ?: return null
        if (Regex("f_[0-9a-f]+").matches(name)) return null
        if (records.count { it.modifiers and 8 == 0 && it.complete && it.deletedReason == null && it.name == name } != 1) return null
        return name
    }

    fun fieldReferenceType(owner: String, offset: Long): String? {
        val records = fieldCache.getOrPut(owner) { readFields(owner) } ?: return null
        val size = hubs.fixedFieldsSize(owner) ?: return null
        return ReflectionFieldEncoding.declaredReference(records, offset, size)
    }

    fun fieldPrimitiveType(owner: String, offset: Long, width: Int): String? {
        val records = fieldCache.getOrPut(owner) { readFields(owner) } ?: return null
        val size = hubs.fixedFieldsSize(owner) ?: return null
        return ReflectionFieldEncoding.declaredPrimitive(records, offset, width, size)
    }

    private fun encodingObjectFromHeapSingleton(encodingType: String): Long? {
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
        return (4L..size.toLong() - 4 step 4).mapNotNull { off ->
            binary.readHeapReference(obj, off)?.takeIf { binary.heapObjectClassName(it) == "[B" }
        }.singleOrNull()
    }

    private fun encodingObject(reader: RuntimeLayoutPath.Result): Long? {
        val encodingTypes = listOf(ENCODING, ENCODING_G25).filter { hubs.instanceSize(it)?.let { s -> s in 8..4096 } == true }
        for (encType in encodingTypes) {
            val size = hubs.instanceSize(encType) ?: continue
            val direct = reader.loads.filter { it.bytes == 4 }.mapNotNull { load ->
                val slot = displacement(load.address, heap) ?: return@mapNotNull null
                val parents = (4L..size.toLong() - 4 step 4).filter { off ->
                    val start = slot - off
                    start >= binary.getHeapBaseOffset() && start % 8 == 0L && binary.heapObjectClassName(start) == encType
                }
                if (parents.size != 1) return@mapNotNull null
                binary.readHeapReference(slot - parents.single(), parents.single())?.takeIf { binary.heapObjectClassName(it) == "[B" }
            }.distinct().singleOrNull()
            if (direct != null) return direct
        }
        return null
    }

    /** DecodeObject/Type/Name each dereference a runtime CodeInfo field. */
    private fun decoderSlot(name: String): Pair<Long, Long>? {
        val flow = graph("$DECODER.$name") ?: return null
        if (abi.isAarch64) {
            val ssa = runCatching { SsaBuilder(flow).build() }.getOrNull() ?: return null
            val roots = ExpressionRoots()
            fun splitAddConst(e: Expr): Pair<Expr, Long>? {
                val r = roots.resolve(e)
                if (r is Expr.Binary && r.op == BinOp.ADD && r.width == 8) {
                    val ca = (roots.resolve(r.a) as? Expr.Const)?.value
                    val cb = (roots.resolve(r.b) as? Expr.Const)?.value
                    if (cb != null) {
                        val inner = splitAddConst(r.a)
                        return if (inner != null) inner.first to (inner.second + cb) else roots.resolve(r.a) to cb
                    }
                    if (ca != null) {
                        val inner = splitAddConst(r.b)
                        return if (inner != null) inner.first to (inner.second + ca) else roots.resolve(r.b) to ca
                    }
                }
                return null
            }
            val candidates = LinkedHashSet<Pair<Long, Long>>()
            for (blk in ssa.blocks.values) {
                for (st in blk.stmts) {
                    val def = (st as? Stmt.Assign)?.value?.def ?: continue
                    val outer = roots.resolve(def) as? Expr.Load ?: continue
                    if (outer.width != 8) continue
                    val (outerBase, slotOff) = splitAddConst(outer.address) ?: continue
                    if (slotOff < 0L) continue
                    val inner = roots.resolve(outerBase) as? Expr.Load ?: continue
                    if (inner.width != 8) continue
                    val (innerBase, globalOff) = splitAddConst(inner.address) ?: continue
                    if (roots.resolve(innerBase) == Expr.Entry(abi.heapBaseLoc, 8) && globalOff >= 0L) {
                        candidates.add(globalOff to slotOff)
                    }
                }
            }
            return candidates.singleOrNull()
        }
        val scalar = NativeScalarFlow(flow)
        val candidates = flow.instructions.values.mapNotNull { i ->
            if (i.op != "mov") return@mapNotNull null
            val m = NativeValueFlow.memory(i.args.last())
            if (m == null || m.bytes != 8 || m.index != null || m.offset < 0) return@mapNotNull null
            val root = scalar.wordDefinitions(i.address, m.base)?.singleOrNull() ?: return@mapNotNull null
            val load = flow.instructions[root.address] ?: return@mapNotNull null
            if (load.op != "mov") return@mapNotNull null
            val global = NativeValueFlow.memory(load.args.last())
            if (global == null || global.base != abi.heapBaseReg || global.index != null || global.bytes != 8) return@mapNotNull null
            global.offset to m.offset
        }.distinct()
        return candidates.singleOrNull()
    }

    private fun discover(): Profile? {
        val fields = mapping.getFields() ?: return null
        val isG25 = fields.hasMethodTable && hubs.companionFieldOffset > 0 && hubs.hub(ENCODING_G25) != null
        if (fields.hasMethodTable && !isG25) return null
        val nested: Pair<Long, Long>
        val encoding: Long
        if (isG25) {
            discoveryStage = "g25 method metadata slot"
            val readers = paths("java.lang.Class.getDeclaredMethods0")
            nested = readers.flatMap { r -> r.loads.mapNotNull { nestedFields(it, METADATA) } }.distinct().singleOrNull()
                ?: proveMetadataSlotG25(
                    setOf("getDeclaredMethods0", "getDeclaredMethods", "getMethods"),
                    "$DECODER_G25.parseMethods",
                    abi.javaIntParams[2],
                    METADATA
                ) ?: return null
            discoveryStage = "g25 encoding holder"
            encoding = readers.mapNotNull(::encodingObject).distinct().singleOrNull()
                ?: encodingObjectFromHeapSingleton(ENCODING_G25)
                ?: return null
        } else {
            discoveryStage = "method table reader"
            val reader = path("java.lang.Class.getDeclaredMethods0") ?: return null
            discoveryStage = "hub metadata fields"
            nested = reader.loads.mapNotNull { nestedFields(it, METADATA) }.distinct().singleOrNull() ?: return null
            // The encoding reference must be a field of the typed singleton, not
            // merely a nearby byte array that happens to parse.
            discoveryStage = "encoding holder"
            encoding = encodingObject(reader) ?: return null
        }
        val length = binary.readHeapWord(encoding, 4)?.takeIf { it in 1..64_000_000 } ?: return null
        val bytes = runCatching { binary.readHeapBytes(encoding + 8, length) }.getOrNull() ?: return null

        val arraysByRole: List<Long>
        if (isG25) {
            discoveryStage = "g25 image code info tables"
            val objOff = fields.objectConstantsOffset.takeIf { it > 0 } ?: return null
            val clsOff = fields.classesOffset.takeIf { it > 0 } ?: return null
            val nameOff = fields.memberNamesOffset.takeIf { it > 0 } ?: return null
            arraysByRole = listOf(objOff, clsOff, nameOff)
        } else {
            discoveryStage = "runtime table readers"
            val slots = listOf("decodeObject", "decodeType", "decodeName").map { decoderSlot(it) ?: return null }
            if (slots.map { it.first }.distinct().size != 1 || slots.map { it.second }.distinct().size != 3) return null
            discoveryStage = "runtime table writer"
            val writer = path("com.oracle.svm.core.code.ImageCodeInfo.prepareCodeInfo") ?: return null
            if (writer.terminal.op != "ret") return null
            val result = writer.registers[abi.intReturnReg] ?: return null
            arraysByRole = slots.map { (_, slot) ->
                discoveryStage = "runtime table store +$slot"
                val writes = writer.stores.filter { it.bytes == 8 && displacement(it.address, result) == slot }
                val source = writes.mapNotNull { referenceSlot(it.value) }.distinct().singleOrNull() ?: return null
                val field = source - fields.imageCodeInfoOffset
                if (!boundedField("com.oracle.svm.core.code.ImageCodeInfo", field, 4)) return null
                binary.readHeapReference(fields.imageCodeInfoOffset, field) ?: return null
            }
        }
        discoveryStage = "runtime table identity"
        if (arraysByRole.map { binary.heapObjectClassName(it) } != listOf("[Ljava.lang.Object;", "[Ljava.lang.Class;", "[Ljava.lang.String;")) return null
        if (binary.readHeapWord(arraysByRole[1], 4) != fields.classNames.size ||
            binary.readHeapWord(arraysByRole[2], 4) != fields.memberNames.size) return null
        if (isG25 && fields.otherStringsOffset > 0) {
            if (binary.heapObjectClassName(fields.otherStringsOffset) != "[Ljava.lang.String;" ||
                binary.readHeapWord(fields.otherStringsOffset, 4) != fields.otherStrings.size) return null
        }
        // Cross-check every class reference against the mapping's table. This
        // rejects another same-sized table or a stale scanner result.
        for (i in fields.classNames.indices) {
            val ref = binary.readHeapReference(arraysByRole[1], 8 + i * 4L)
            if (ref == null) { if (fields.classNames[i].isNotEmpty()) return null }
            else if ((binary.getInstanceFromHeap(ref)?.value as? io.vlinx.image.analyzer.ir0.analysis.data.instance.ClassInstanceInfo)?.name != fields.classNames[i]) return null
        }
        discoveryStage = "accessor direct target"
        val accessor = path("$ACCESSOR.invokeSpecial") ?: path("$ACCESSOR_BASE.invokeSpecial") ?: return null
        if (!NativeValueFlow.isCall(accessor.terminal)) return null
        val callRegister = NativeValueFlow.register(accessor.terminal.args.first(), abi.isAarch64)?.name ?: return null
        fun field(register: String): Long? = accessor.registers[register]?.singleLoad(8)?.let { displacement(it.address, receiver) }
        val adapterField = field(callRegister) ?: return null
        val targetField = field(abi.javaIntParams[2]) ?: return null
        if (adapterField == targetField || !boundedField(ACCESSOR, adapterField, 8) || !boundedField(ACCESSOR, targetField, 8)) return null
        return Profile(nested.first, nested.second, bytes, arraysByRole[0], targetField, adapterField, arraysByRole[2], encoding,
            otherStringsOffset = if (isG25) fields.otherStringsOffset else -1L,
            hasConditions = isG25)
    }

    fun signature(target: Long, owner: String, name: String): CoreSignature? =
        cache.getOrPut(owner) { read(owner) }[target]?.signature?.takeIf { it.name == name }

    private data class HeapMethodLayout(
        val declaringOff: Long,
        val nameOff: Long,
        val returnTypeOff: Long,
        val paramTypesOff: Long,
        val modifiersOff: Long,
        val genericSigOff: Long?,
        val annotationsOff: Long?,
        val paramAnnotationsOff: Long?
    )

    private val heapMethodLayout: HeapMethodLayout? by lazy {
        fun singleRdiFieldOff(methodName: String): Long? {
            val r = path("java.lang.reflect.Method.$methodName") ?: return null
            return r.loads.filter { it.bytes == 4 }.mapNotNull { displacement(it.address, receiver) }
                .distinct().singleOrNull()
                ?.takeIf { boundedField("java.lang.reflect.Method", it, 4) }
        }
        val nameOff = singleRdiFieldOff("getName") ?: return@lazy null
        val paramTypesOff = singleRdiFieldOff("getSharedParameterTypes")
            ?: singleRdiFieldOff("getParameterTypes") ?: return@lazy null
        val modifiersOff = singleRdiFieldOff("getModifiers") ?: return@lazy null
        val declaringOff = singleRdiFieldOff("getDeclaringClass") ?: return@lazy null
        val genericSigOff = singleRdiFieldOff("hasGenericInformation")
        val annotationsOff = singleRdiFieldOff("getAnnotationBytes")
        val paramAnnotationsOff = singleRdiFieldOff("getParameterAnnotations")
        // Prove `returnType` offset: either directly from `Method.getReturnType` if compiled,
        // or as the unique other `java.lang.Class` field on `java.lang.reflect.Method` (which declares
        // only `clazz` and `returnType` of type `Class<?>` in JDK bytecode).
        val returnTypeOff = singleRdiFieldOff("getReturnType") ?: run {
            val homeJdk = PlatformJdk.homeFor(binary) ?: return@run null
            val bytes = io.vlinx.image.analyzer.codegen.PlatformMethodLines.classBytesFromJdk("java.lang.reflect.Method", homeJdk) ?: return@run null
            val clsInfo = runCatching { io.vlinx.image.analyzer.codegen.PlatformBytecode.readClass(bytes) }.getOrNull() ?: return@run null
            if (clsInfo.fields.count { (it.access and 8) == 0 && it.descriptor == "Ljava/lang/Class;" } != 2) return@run null
            val p = profile ?: return@run null
            val objLen = binary.readHeapWord(p.objects, 4)?.takeIf { it in 1..1_000_000 } ?: return@run null
            val sampleMethods = (0 until objLen).asSequence().mapNotNull { idx ->
                val ref = binary.readHeapReference(p.objects, 8 + idx * 4L) ?: return@mapNotNull null
                ref.takeIf { binary.heapObjectClassName(it) == "java.lang.reflect.Method" }
            }.take(8).toList()
            if (sampleMethods.isEmpty()) return@run null
            val mSize = hubs.fixedFieldsSize("java.lang.reflect.Method")?.takeIf { it in 32..256 } ?: return@run null
            (4L..mSize.toLong() - 4L step 4L).filter { off ->
                off != declaringOff && sampleMethods.all { mOff ->
                    val r = binary.readHeapReference(mOff, off) ?: return@all false
                    binary.heapObjectClassName(r) == "java.lang.Class"
                }
            }.singleOrNull()
        } ?: return@lazy null
        HeapMethodLayout(declaringOff, nameOff, returnTypeOff, paramTypesOff, modifiersOff, genericSigOff, annotationsOff, paramAnnotationsOff)
    }

    /** Reads a binary-proved `java.lang.reflect.Method` heap instance into its exact [CoreSignature]. */
    fun heapMethodSignature(methodObjOff: Long): CoreSignature? {
        val layout = heapMethodLayout ?: return null
        if (binary.heapObjectClassName(methodObjOff) != "java.lang.reflect.Method") return null
        val declRef = binary.readHeapReference(methodObjOff, layout.declaringOff) ?: return null
        val declHub = hubs.hubAt(declRef) ?: return null
        val owner = javaType(declHub.name)
        val nameRef = binary.readHeapReference(methodObjOff, layout.nameOff) ?: return null
        val name = (binary.getInstanceFromHeap(nameRef)?.value as? io.vlinx.image.analyzer.ir0.analysis.data.instance.StringInstanceInfo)?.value
            ?.takeIf { javax.lang.model.SourceVersion.isIdentifier(it) && !javax.lang.model.SourceVersion.isKeyword(it) } ?: return null
        val retRef = binary.readHeapReference(methodObjOff, layout.returnTypeOff) ?: return null
        val retHub = hubs.hubAt(retRef) ?: return null
        val ret = javaType(retHub.name)
        val pArrRef = binary.readHeapReference(methodObjOff, layout.paramTypesOff) ?: return null
        val pLen = binary.readHeapWord(pArrRef, 4L)?.takeIf { it in 0..255 } ?: return null
        val params = ArrayList<String>(pLen)
        for (i in 0 until pLen) {
            val cRef = binary.readHeapReference(pArrRef, 8L + i * 4L) ?: return null
            val cHub = hubs.hubAt(cRef) ?: return null
            params.add(javaType(cHub.name))
        }
        val modifiers = binary.readHeapWord(methodObjOff, layout.modifiersOff) ?: return null
        return CoreSignature(
            owner = owner,
            name = name,
            params = params,
            returnType = ret,
            isStatic = (modifiers and 0x0008) != 0,
            isPublic = (modifiers and 0x0001) != 0
        )
    }

    private fun readHeapMethod(owner: String, methodObjOff: Long, fields: io.vlinx.image.analyzer.meta.svm.SVMHeapScanner.ImageCodeInfoFields): ReflectedMethod? {
        val layout = heapMethodLayout ?: return null
        if (binary.heapObjectClassName(methodObjOff) != "java.lang.reflect.Method") return null
        val nameRef = binary.readHeapReference(methodObjOff, layout.nameOff) ?: return null
        val name = (binary.getInstanceFromHeap(nameRef)?.value as? io.vlinx.image.analyzer.ir0.analysis.data.instance.StringInstanceInfo)?.value
            ?.takeIf { javax.lang.model.SourceVersion.isIdentifier(it) && !javax.lang.model.SourceVersion.isKeyword(it) } ?: return null
        val retRef = binary.readHeapReference(methodObjOff, layout.returnTypeOff) ?: return null
        val retHub = hubs.hubAt(retRef) ?: return null
        val ret = javaType(retHub.name)
        val pArrRef = binary.readHeapReference(methodObjOff, layout.paramTypesOff) ?: return null
        val pLen = binary.readHeapWord(pArrRef, 4L)?.takeIf { it in 0..255 } ?: return null
        val params = ArrayList<String>(pLen)
        for (i in 0 until pLen) {
            val cRef = binary.readHeapReference(pArrRef, 8L + i * 4L) ?: return null
            val cHub = hubs.hubAt(cRef) ?: return null
            params.add(javaType(cHub.name))
        }
        val modifiers = binary.readHeapWord(methodObjOff, layout.modifiersOff) ?: return null
        val genericSig = layout.genericSigOff?.let { binary.readHeapReference(methodObjOff, it) }?.let { sRef ->
            if (binary.heapObjectClassName(sRef) == "java.lang.String") {
                (binary.getInstanceFromHeap(sRef)?.value as? io.vlinx.image.analyzer.ir0.analysis.data.instance.StringInstanceInfo)?.value
                    ?.takeIf { it.isNotEmpty() }
            } else null
        }
        val other = profile?.let { otherStringTable(it, fields) } ?: fields.memberNames
        val ann = layout.annotationsOff?.let { binary.readHeapReference(methodObjOff, it) }?.let { bRef ->
            if (binary.heapObjectClassName(bRef) == "[B") {
                val bLen = binary.readHeapWord(bRef, 4L)?.takeIf { it in 1..65536 }
                if (bLen != null) {
                    val bytes = binary.readHeapBytes(bRef + 8L, bLen)
                    ReflectionAnnotationEncoding.annotations(bytes, ReflectionMethodEncoding.Blob(0, bLen),
                        fields.classNames, fields.memberNames, hubs::modifiers, other)
                } else emptyList()
            } else emptyList()
        } ?: emptyList()
        val pann = layout.paramAnnotationsOff?.let { binary.readHeapReference(methodObjOff, it) }?.let { bRef ->
            if (binary.heapObjectClassName(bRef) == "[B") {
                val bLen = binary.readHeapWord(bRef, 4L)?.takeIf { it in 1..65536 }
                if (bLen != null) {
                    val bytes = binary.readHeapBytes(bRef + 8L, bLen)
                    ReflectionAnnotationEncoding.parameters(bytes, ReflectionMethodEncoding.Blob(0, bLen),
                        params.size, fields.classNames, fields.memberNames, hubs::modifiers, other)
                } else null
            } else null
        } ?: List(params.size) { emptyList() }
        return ReflectedMethod(owner, name, modifiers, params, ret, ann, pann, hasAccessor = true, genericSignature = genericSig)
    }

    /** All complete reflected methods declared on [owner], including metadata-only and heap-materialized entries. */
    fun declaredMethods(owner: String): List<ReflectedMethod> = declaredMethodsCache.getOrPut(owner) {
        val p = profile ?: return@getOrPut emptyList()
        val hub = hubs.hub(owner) ?: return@getOrPut emptyList()
        val base = hubs.metadataObjectOf(hub.offset) ?: return@getOrPut emptyList()
        val metadata = binary.readHeapReference(base, p.hubField) ?: return@getOrPut emptyList()
        if (binary.heapObjectClassName(metadata) != METADATA) return@getOrPut emptyList()
        val start = binary.readHeapWord(metadata, p.indexField) ?: return@getOrPut emptyList()
        if (start < 0) return@getOrPut emptyList()
        val fields = mapping.getFields() ?: return@getOrPut emptyList()
        val modifiers = hubs.modifiers(owner) ?: return@getOrPut emptyList()
        val other = otherStringTable(p, fields)
        val records = ReflectionMethodEncoding.methods(p.encoding, start, fields.classNames, fields.memberNames, modifiers and 0x2000 != 0, other, p.hasConditions)
            ?: return@getOrPut emptyList()
        val objLen = binary.readHeapWord(p.objects, 4)?.takeIf { it in 0..1_000_000 } ?: 0
        val out = ArrayList<ReflectedMethod>()
        for (record in records) {
            if (!record.complete) continue
            val hIdx = record.heapObject
            if (hIdx != null) {
                if (hIdx in 0 until objLen) {
                    val mRef = binary.readHeapReference(p.objects, 8 + hIdx * 4L)
                    if (mRef != null) readHeapMethod(owner, mRef, fields)?.let(out::add)
                }
                continue
            }
            val name = record.name?.takeIf {
                javax.lang.model.SourceVersion.isIdentifier(it) && !javax.lang.model.SourceVersion.isKeyword(it)
            } ?: continue
            val ret = record.returnType?.let(::javaType) ?: continue
            val params = record.parameters.map(::javaType)
            val ann = ReflectionAnnotationEncoding.annotations(
                p.encoding, record.annotations, fields.classNames, fields.memberNames, hubs::modifiers, other
            ) ?: continue
            val pann = ReflectionAnnotationEncoding.parameters(
                p.encoding, record.parameterAnnotations, params.size, fields.classNames, fields.memberNames, hubs::modifiers, other
            ) ?: continue
            out.add(ReflectedMethod(owner, name, record.modifiers, params, ret, ann, pann, (record.accessor ?: -1) >= 0, record.genericSignature))
        }
        out
    }

    private fun read(owner: String): Map<Long, BoundMethod> {
        val p = profile ?: return emptyMap()
        val hub = hubs.hub(owner) ?: return emptyMap()
        val base = hubs.metadataObjectOf(hub.offset) ?: return emptyMap()
        val metadata = binary.readHeapReference(base, p.hubField) ?: return emptyMap()
        if (binary.heapObjectClassName(metadata) != METADATA) return emptyMap()
        val start = binary.readHeapWord(metadata, p.indexField) ?: return emptyMap()
        val fields = mapping.getFields() ?: return emptyMap()
        val modifiers = hubs.modifiers(owner) ?: return emptyMap()
        val other = otherStringTable(p, fields)
        val records = ReflectionMethodEncoding.methods(p.encoding, start, fields.classNames, fields.memberNames, modifiers and 0x2000 != 0, other, p.hasConditions)
            ?: return emptyMap()
        val length = binary.readHeapWord(p.objects, 4)?.takeIf { it in 0..1_000_000 } ?: return emptyMap()
        val found = arrayListOf<Pair<Long, BoundMethod>>()
        for (record in records) {
            val index = record.accessor?.takeIf { record.complete && it in 0 until length } ?: continue
            val accessor = binary.readHeapReference(p.objects, 8 + index * 4L) ?: continue
            if (binary.heapObjectClassName(accessor) != ACCESSOR) continue
            val target = binary.readHeapCodePointer(accessor, p.targetField) ?: continue
            val method = mapping.getMethodInfo(target) ?: continue
            if (method.address != target || method.className != owner || method.methodName != record.name) continue
            val adapter = binary.readHeapCodePointer(accessor, p.adapterField) ?: continue
            val f = NativeStaticInitialization.graph(binary, adapter) ?: continue
            val flow = NativeValueFlow.create(f.instructions.values.toList(), true, f.exceptionTargets, f.terminatingCalls, f.preservedCalls, abi = abi) ?: continue
            val calls = flow.instructions.values.filter { NativeValueFlow.isCall(it) && NativeValueFlow.register(it.args.first(), abi.isAarch64) != null }
            val static = record.modifiers and 8 != 0
            val arg0Reg = abi.javaIntParams[0]
            val arg2Reg = abi.javaIntParams[2]
            if (calls.isEmpty() || calls.any { NativeScalarEntry.register(flow, it.address, it.args.first(), 8) != arg2Reg ||
                    !static && NativeScalarEntry.register(flow, it.address, arg0Reg, 8) != arg0Reg }) continue
            // Keep the existing native receiver convention for non-virtual
            // direct instance methods unless their entry reads confirm the
            // unshifted `(arg0=this, arg1=p0, ...)` ABI proved by the adapter.
            val recName = record.name ?: continue
            val result = record.returnType ?: continue
            val sig = CoreSignature(owner, recName, record.parameters.map(::javaType), javaType(result),
                static, record.modifiers and 1 != 0)
            if (!static && target !in hubs.virtualMethods) {
                val targetFlow = NativeStaticInitialization.graph(binary, target) ?: continue
                val reads = Signatures.entryReads(targetFlow)
                val locByReg = sig.locations(abi = abi).mapNotNull { (loc, t) ->
                    (loc as? Loc.Reg)?.let { it.name to t }
                }.toMap()
                val abiOk = reads.all { (reg, read) ->
                    val expected = locByReg[reg] ?: return@all false
                    val isFloat = expected == "float" || expected == "double"
                    val isFp = abi.isFpReg(reg)
                    if (isFloat != isFp) return@all false
                    val expectedWidth = when (expected) {
                        "boolean", "byte" -> 1; "char", "short" -> 2; "int", "float" -> 4; else -> 8
                    }
                    read.width <= expectedWidth
                }
                if (!abiOk) continue
            }
            found.add(target to BoundMethod(sig, record))
        }
        val bound = found.groupBy { it.first }.mapNotNull { (target, values) -> values.map { it.second }.distinct().singleOrNull()?.let { target to it } }.toMap(LinkedHashMap())
        // Also bind query-only reflected methods (e.g. Spring `@Bean` factory methods queried by
        // `BeanInstanceSupplier.forFactoryMethod`, which carry `accessor == -1`) when `(owner, name)` has
        // a single complete reflected record and a single unbound compiled method whose entry reads are
        // ABI-compatible with the reflected signature.
        val queryOnlyByName = records.filter { r ->
            r.complete && r.heapObject == null && (r.accessor ?: -1) < 0 && r.name != null && r.returnType != null &&
                javax.lang.model.SourceVersion.isIdentifier(r.name) && !javax.lang.model.SourceVersion.isKeyword(r.name)
        }.groupBy { it.name!! }
        if (queryOnlyByName.isNotEmpty()) {
            val mappedByName = mapping.getMappedMethods().values
                .filter { it.className == owner && it.address !in bound }
                .groupBy { it.methodName }
            for ((mName, recs) in queryOnlyByName) {
                val rec = recs.singleOrNull() ?: continue
                val mi = mappedByName[mName]?.singleOrNull() ?: continue
                val target = mi.address
                val static = (rec.modifiers and 8) != 0
                val isPublic = (rec.modifiers and 1) != 0
                val params = rec.parameters.map(::javaType)
                val ret = javaType(rec.returnType!!)
                val sig = CoreSignature(owner, mName, params, ret, static, isPublic)
                val flow = NativeStaticInitialization.graph(binary, target) ?: continue
                val reads = Signatures.entryReads(flow)
                val locByReg = sig.locations(abi = abi).mapNotNull { (loc, t) ->
                    (loc as? Loc.Reg)?.let { it.name to t }
                }.toMap()
                val abiOk = reads.all { (reg, read) ->
                    val expected = locByReg[reg] ?: return@all false
                    val isFloat = expected == "float" || expected == "double"
                    val isFp = abi.isFpReg(reg)
                    if (isFloat != isFp) return@all false
                    val expectedWidth = when (expected) {
                        "boolean", "byte" -> 1; "char", "short" -> 2; "int", "float" -> 4; else -> 8
                    }
                    read.width <= expectedWidth
                }
                if (abiOk) {
                    bound[target] = BoundMethod(sig, rec)
                }
            }
        }
        return bound
    }
    private fun javaType(name: String): String = if (name.startsWith("["))
        io.vlinx.image.analyzer.util.ClassNameUtils.descriptorToType(name) else name

    companion object {
        private const val DECODER = "com.oracle.svm.core.reflect.target.ReflectionMetadataDecoderImpl"
        private const val DECODER_G25 = "com.oracle.svm.core.code.RuntimeMetadataDecoderImpl"
        private const val ENCODING = "com.oracle.svm.core.reflect.target.ReflectionMetadataEncoding"
        private const val ENCODING_G25 = "com.oracle.svm.core.code.RuntimeMetadataEncoding"
        private const val METADATA = "com.oracle.svm.core.hub.DynamicHub\$ReflectionMetadata"
        private const val HUB_METADATA = "com.oracle.svm.core.hub.DynamicHub\$DynamicHubMetadata"
        private const val ACCESSOR = "com.oracle.svm.core.reflect.SubstrateMethodAccessor"
        private const val ACCESSOR_BASE = "com.oracle.svm.core.reflect.SubstrateAccessor"
        private val instances = java.util.WeakHashMap<BinaryFile, EncodedReflectionSignatures>()
        fun of(binary: BinaryFile): EncodedReflectionSignatures = synchronized(instances) {
            instances.getOrPut(binary) { EncodedReflectionSignatures(binary) }
        }
    }
}
