package io.vlinx.image.analyzer.core

import io.vlinx.configutils.JSONUtils
import io.vlinx.image.analyzer.binfile.BinaryFile
import java.io.ByteArrayInputStream
import java.nio.charset.StandardCharsets
import java.nio.file.Files
import java.nio.file.Path
import java.util.Properties
import java.util.jar.Manifest

/**
 * Single-binary dependency inference strictly grounded in binary-embedded evidence.
 *
 * Separates evidence into three distinct tiers so proved coordinates/versions are
 * never conflated with package/class-only guesses:
 *  - Level 1 (`provedArtifacts`): exact coordinates/versions parsed from embedded
 *    `META-INF/maven/.../pom.properties`, `META-INF/MANIFEST.MF`, `META-INF/build-info.properties`,
 *    and `org/apache/catalina/util/ServerInfo.properties`.
 *  - Level 2 (`resourceEvidence`): embedded service descriptors (`META-INF/services/<spi>`),
 *    Spring metadata (`META-INF/spring.factories`, `AutoConfiguration.imports`),
 *    `META-INF/native-image/<group>/<artifact>` metadata paths, and non-JAR application resources.
 *  - Level 3 (`packageCandidates`): non-JDK/non-SVM class & package inventory from
 *    `ImageCodeInfo` + `Hubs`, explicitly labeled as class/package-only evidence (never
 *    fabricating JAR coordinates or versions).
 */
internal object DependencyInference {

    data class ProvedArtifact(
        val evidenceKind: String,
        val resource: String,
        val groupId: String? = null,
        val artifactId: String? = null,
        val title: String? = null,
        val version: String? = null,
        val moduleName: String? = null
    )

    data class ResourceEvidence(
        val evidenceKind: String,
        val resource: String,
        val fromJar: Boolean?,
        val entries: List<String> = emptyList()
    )

    data class PackageCandidate(
        val packagePrefix: String,
        val classCount: Int,
        val methodCount: Int,
        val sampleClasses: List<String>,
        val note: String = "class/package presence only; exact JAR coordinates and version are not proved by class names alone"
    )

    data class ClassFingerprint(
        val className: String,
        val superName: String?,
        val isInterface: Boolean?,
        val interfaces: Set<String>,
        val methodNames: Set<String>,
        val methodLines: Map<String, Set<Int>>
    )

    data class BinaryFingerprint(
        val mainClassOwner: String?,
        val classes: Map<String, ClassFingerprint>
    )

    data class Report(
        val binaryPath: String,
        val resourceTablePresent: Boolean,
        val totalEmbeddedResources: Int,
        val totalMappedClasses: Int,
        val aotClassCount: Int,
        val provedArtifacts: List<ProvedArtifact>,
        val resourceEvidence: List<ResourceEvidence>,
        val packageCandidates: List<PackageCandidate>
    )

    private val AOT_SUFFIXES = listOf(
        "__BeanDefinitions",
        "__BeanFactoryRegistrations",
        "__ApplicationContextInitializer",
        "__Autowiring",
        "__ManagementRegistrations"
    )

    private val PLATFORM_PREFIXES = listOf(
        "java.", "javax.", "jdk.", "sun.", "com.sun.", "com.oracle.svm.", "com.oracle.graal.", "org.graalvm."
    )

    private val BOOT_JDK_PACKAGES: Set<String> by lazy {
        ModuleLayer.boot().modules().flatMapTo(HashSet<String>()) { it.packages }
    }

    internal fun isPlatformClassName(className: String): Boolean {
        val base = LambdaNames.hostOf(className).substringBefore("\$\$SpringCGLIB\$\$")
        if (PLATFORM_PREFIXES.any { base.startsWith(it) }) return true
        val pkg = base.substringBeforeLast('.', "")
        return pkg in BOOT_JDK_PACKAGES
    }

    fun analyze(binary: BinaryFile): Report {
        binary.initSvmMapping()
        val mapping = binary.svmMapping()
        val hubs = Hubs.of(binary)
        val resources = try {
            ImageResources(binary).read()
        } catch (_: Throwable) {
            null
        }

        val proved = ArrayList<ProvedArtifact>()
        val evidence = ArrayList<ResourceEvidence>()

        if (resources != null) {
            for (rec in resources.records.sortedBy { it.name }) {
                val name = rec.name
                if (rec.kind == "file" && rec.data.isNotEmpty()) {
                    for (bytes in rec.data) {
                        when {
                            name.startsWith("META-INF/maven/") && name.endsWith("/pom.properties") ->
                                parsePomProperties(name, bytes)?.let(proved::add)
                            name == "META-INF/MANIFEST.MF" ->
                                parseManifest(name, bytes)?.let(proved::add)
                            name == "META-INF/build-info.properties" ->
                                parseBuildInfoProperties(name, bytes)?.let(proved::add)
                            name == "org/apache/catalina/util/ServerInfo.properties" ->
                                parseServerInfoProperties(name, bytes)?.let(proved::add)
                            name == "META-INF/io.netty.versions.properties" ->
                                proved.addAll(parseNettyVersionsProperties(name, bytes))
                            name.startsWith("META-INF/services/") -> {
                                val providers = parseLineList(bytes)
                                evidence.add(ResourceEvidence("service-loader", name, rec.fromJar, providers))
                            }
                            name == "META-INF/spring.factories" -> {
                                val keys = parsePropertiesKeys(bytes)
                                evidence.add(ResourceEvidence("spring-factories", name, rec.fromJar, keys))
                            }
                            name == "META-INF/spring/org.springframework.boot.autoconfigure.AutoConfiguration.imports" -> {
                                val imports = parseLineList(bytes)
                                evidence.add(ResourceEvidence("spring-boot-autoconfig-imports", name, rec.fromJar, imports))
                            }
                            rec.fromJar == false && rec.module == null -> {
                                evidence.add(ResourceEvidence("application-resource", name, rec.fromJar))
                            }
                        }
                    }
                } else if (name.startsWith("META-INF/native-image/")) {
                    val rest = name.removePrefix("META-INF/native-image/").trim('/')
                    val parts = rest.split('/').filter { it.isNotBlank() }
                    if (parts.size >= 2) {
                        evidence.add(
                            ResourceEvidence(
                                evidenceKind = "native-image-metadata-path",
                                resource = name,
                                fromJar = rec.fromJar,
                                entries = listOf("${parts[0]}:${parts[1]}")
                            )
                        )
                    }
                }
            }
        }

        val methodCountsByClass = HashMap<String, Int>()
        for (info in mapping.getMappedMethods().values) {
            methodCountsByClass.merge(info.className, 1, Int::plus)
        }
        val allClasses = LinkedHashSet<String>()
        allClasses.addAll(methodCountsByClass.keys)
        for (h in hubs.allHubs()) allClasses.add(h.name)

        val (aotCount, candidates) = buildPackageInventory(
            allClasses = allClasses,
            methodCountsByClass = methodCountsByClass,
            isPlatform = { cls -> hubs.isPlatformClass(cls) }
        )

        return Report(
            binaryPath = binary.filePath,
            resourceTablePresent = resources != null,
            totalEmbeddedResources = resources?.records?.size ?: 0,
            totalMappedClasses = allClasses.size,
            aotClassCount = aotCount,
            provedArtifacts = proved.distinct(),
            resourceEvidence = evidence.distinct(),
            packageCandidates = candidates
        )
    }

    internal fun parsePomProperties(resource: String, bytes: ByteArray): ProvedArtifact? {
        val props = loadProperties(bytes) ?: return null
        val g = props.getProperty("groupId")?.trim()?.takeIf { it.isNotEmpty() }
        val a = props.getProperty("artifactId")?.trim()?.takeIf { it.isNotEmpty() }
        val v = props.getProperty("version")?.trim()?.takeIf { it.isNotEmpty() }
        if (g == null || a == null || v == null) return null
        return ProvedArtifact(
            evidenceKind = "pom.properties",
            resource = resource,
            groupId = g,
            artifactId = a,
            version = v
        )
    }

    internal fun parseBuildInfoProperties(resource: String, bytes: ByteArray): ProvedArtifact? {
        val props = loadProperties(bytes) ?: return null
        val g = props.getProperty("build.group")?.trim()?.takeIf { it.isNotEmpty() }
        val a = props.getProperty("build.artifact")?.trim()?.takeIf { it.isNotEmpty() }
        val v = props.getProperty("build.version")?.trim()?.takeIf { it.isNotEmpty() }
        val name = props.getProperty("build.name")?.trim()?.takeIf { it.isNotEmpty() }
        if (v == null && (g == null || a == null)) return null
        return ProvedArtifact(
            evidenceKind = "build-info.properties",
            resource = resource,
            groupId = g,
            artifactId = a,
            title = name,
            version = v
        )
    }

    internal fun parseServerInfoProperties(resource: String, bytes: ByteArray): ProvedArtifact? {
        val props = loadProperties(bytes) ?: return null
        val info = props.getProperty("server.info")?.trim()?.takeIf { it.isNotEmpty() }
        val number = props.getProperty("server.number")?.trim()?.takeIf { it.isNotEmpty() }
        if (info == null && number == null) return null
        val title = info?.substringBefore('/')?.trim()?.takeIf { it.isNotEmpty() }
        val version = info?.substringAfter('/', "")?.trim()?.takeIf { it.isNotEmpty() } ?: number
        return ProvedArtifact(
            evidenceKind = "server-info.properties",
            resource = resource,
            title = title ?: info,
            version = version
        )
    }

    internal fun parseNettyVersionsProperties(resource: String, bytes: ByteArray): List<ProvedArtifact> {
        val props = loadProperties(bytes) ?: return emptyList()
        val out = ArrayList<ProvedArtifact>()
        for (key in props.stringPropertyNames().sorted()) {
            if (!key.endsWith(".version")) continue
            val artifact = key.removeSuffix(".version").trim()
            val version = props.getProperty(key)?.trim()?.takeIf { it.isNotEmpty() } ?: continue
            if (artifact.isNotEmpty()) {
                out.add(
                    ProvedArtifact(
                        evidenceKind = "netty-versions.properties",
                        resource = resource,
                        groupId = "io.netty",
                        artifactId = artifact,
                        version = version
                    )
                )
            }
        }
        return out
    }

    private fun isDynamicProxyName(cls: String): Boolean {
        val simple = cls.substringAfterLast('.')
        return simple.startsWith("\$Proxy") && simple.removePrefix("\$Proxy").let { it.isNotEmpty() && it.all(Char::isDigit) }
    }

    internal fun isSyntheticGeneratedClass(cls: String): Boolean =
        LambdaNames.isLambda(cls) || "\$\$SpringCGLIB\$\$" in cls || "jdk.proxy" in cls || isDynamicProxyName(cls)

    internal fun isTrackableLibraryClass(cls: String, isPlatform: (String) -> Boolean): Boolean {
        if (cls.isBlank() || cls.startsWith("[")) return false
        if (cls in setOf("boolean", "byte", "char", "short", "int", "long", "float", "double", "void")) return false
        if (AOT_SUFFIXES.any { cls.contains(it) }) return false
        if (isPlatformClassName(cls) || isPlatform(cls)) return false
        if (isSyntheticGeneratedClass(cls)) return false
        return true
    }

    /**
     * Extract binary-proved class/method/source-line fingerprints for all non-platform, non-AOT
     * classes from ImageCodeInfo (`SVMMethodMapping`) and `Hubs`.
     */
    fun extractFingerprint(binary: BinaryFile): BinaryFingerprint {
        binary.initSvmMapping()
        val mapping = binary.svmMapping()
        val hubs = Hubs.of(binary)
        val isPlatform: (String) -> Boolean = { cls -> hubs.isPlatformClass(cls) }

        val methodNamesByClass = HashMap<String, MutableSet<String>>()
        val methodLinesByClass = HashMap<String, MutableMap<String, MutableSet<Int>>>()

        // 1. Direct compiled method entries
        var mainClassOwner: String? = null
        val mappedMethods = mapping.getMappedMethods()
        for (info in mappedMethods.values) {
            if (info.qualifiedName == "com.oracle.svm.core.JavaMainWrapper.runCore0") {
                val stacks = mapping.getInlineStacksForRange(info.address, mapping.getNextMethodAddr(info.address))
                io.vlinx.image.analyzer.ir1.analysis.NativeInlineMain.owner(stacks.values)?.let { owner ->
                    mainClassOwner = owner
                }
            }
            if (isTrackableLibraryClass(info.className, isPlatform)) {
                methodNamesByClass.getOrPut(info.className) { LinkedHashSet() }.add(info.methodName)
            }
        }
        if (mainClassOwner == null) {
            val mainAddr = try { binary.getJavaMainAddr() } catch (_: Throwable) { 0L }
            if (mainAddr != 0L) {
                val mainInfo = mapping.getMethodInfo(mainAddr)
                if (mainInfo != null && isTrackableLibraryClass(mainInfo.className, isPlatform)) {
                    mainClassOwner = mainInfo.className
                }
            }
        }

        // 2. Single-pass scan over all compressed inline frames to capture exact (class, method, line) triples
        val decoder = mapping.getDecoder()
        val fields = mapping.getFields()
        if (decoder != null && fields != null) {
            val seenFrameIndices = HashSet<Int>()
            val classNames = fields.classNames
            val memberNames = fields.memberNames
            for (ipEntry in mapping.getAllIPEntries()) {
                val fi = ipEntry.frameInfoIndex
                if (!seenFrameIndices.add(fi)) continue
                val stack = decoder.decodeCompressedInlineStack(fi) ?: continue
                for (frame in stack) {
                    val cIdx = frame.sourceClassIndex
                    val mIdx = frame.sourceMethodNameIndex
                    if (cIdx !in classNames.indices || mIdx !in memberNames.indices) continue
                    val cls = classNames[cIdx]
                    val mName = memberNames[mIdx]
                    if (cls.isBlank() || mName.isBlank()) continue
                    if (!isTrackableLibraryClass(cls, isPlatform)) continue
                    methodNamesByClass.getOrPut(cls) { LinkedHashSet() }.add(mName)
                    if (frame.sourceLineNumber > 0) {
                        methodLinesByClass
                            .getOrPut(cls) { HashMap() }
                            .getOrPut(mName) { LinkedHashSet() }
                            .add(frame.sourceLineNumber)
                    }
                }
            }
        }

        // 3. Combine with Hubs metadata (superclass, interface bit, interfaces)
        val allClasses = LinkedHashSet<String>()
        allClasses.addAll(methodNamesByClass.keys)
        for (h in hubs.allHubs()) {
            if (isTrackableLibraryClass(h.name, isPlatform)) {
                allClasses.add(h.name)
            }
        }

        val fingerprints = LinkedHashMap<String, ClassFingerprint>(allClasses.size)
        for (cls in allClasses.sorted()) {
            val hub = hubs.hub(cls)
            val isIface = if (hub != null) hubs.isInterface(cls) else null
            val superName = hub?.superName?.takeIf { it.isNotBlank() }
            val ifaces = if (hub != null) hubs.interfacesOf(cls) else emptySet()
            val methods = methodNamesByClass[cls]?.toSet().orEmpty()
            val lines = methodLinesByClass[cls]?.mapValues { it.value.toSet() }.orEmpty()
            fingerprints[cls] = ClassFingerprint(
                className = cls,
                superName = superName,
                isInterface = isIface,
                interfaces = ifaces,
                methodNames = methods,
                methodLines = lines
            )
        }

        return BinaryFingerprint(mainClassOwner = mainClassOwner, classes = fingerprints)
    }

    internal fun parseManifest(resource: String, bytes: ByteArray): ProvedArtifact? {
        val manifest = try {
            Manifest(ByteArrayInputStream(bytes))
        } catch (_: Throwable) {
            return null
        }
        val attrs = manifest.mainAttributes ?: return null
        val implTitle = attrs.getValue("Implementation-Title")?.trim()?.takeIf { it.isNotEmpty() }
        val implVersion = attrs.getValue("Implementation-Version")?.trim()?.takeIf { it.isNotEmpty() }
        val specTitle = attrs.getValue("Specification-Title")?.trim()?.takeIf { it.isNotEmpty() }
        val specVersion = attrs.getValue("Specification-Version")?.trim()?.takeIf { it.isNotEmpty() }
        val autoMod = attrs.getValue("Automatic-Module-Name")?.trim()?.takeIf { it.isNotEmpty() }
        val bundleSym = attrs.getValue("Bundle-SymbolicName")?.substringBefore(';')?.trim()?.takeIf { it.isNotEmpty() }
        val bundleVer = attrs.getValue("Bundle-Version")?.trim()?.takeIf { it.isNotEmpty() }
        val title = implTitle ?: specTitle ?: bundleSym ?: autoMod
        val version = implVersion ?: bundleVer ?: specVersion
        if (title == null && version == null) return null
        return ProvedArtifact(
            evidenceKind = "manifest",
            resource = resource,
            title = title,
            version = version,
            moduleName = autoMod ?: bundleSym
        )
    }

    internal fun packageGroupKey(className: String): String {
        val pkg = className.substringBeforeLast('.', "")
        if (pkg.isEmpty()) return "(default)"
        val parts = pkg.split('.')
        return when {
            parts.size <= 2 -> pkg
            parts[0] in setOf("org", "com", "io", "net", "ch", "jakarta") && parts.size >= 3 ->
                parts.take(3).joinToString(".")
            else -> parts.take(2).joinToString(".")
        }
    }

    internal fun buildPackageInventory(
        allClasses: Collection<String>,
        methodCountsByClass: Map<String, Int>,
        isPlatform: (String) -> Boolean = { false }
    ): Pair<Int, List<PackageCandidate>> {
        var aotCount = 0
        val groupedClasses = LinkedHashMap<String, MutableList<String>>()
        for (cls in allClasses) {
            if (cls.isBlank() || cls.startsWith("[")) continue
            if (cls in setOf("boolean", "byte", "char", "short", "int", "long", "float", "double", "void")) continue
            if (AOT_SUFFIXES.any { cls.contains(it) }) {
                aotCount++
                continue
            }
            if (PLATFORM_PREFIXES.any { cls.startsWith(it) } || isPlatform(cls)) continue
            if (isSyntheticGeneratedClass(cls)) continue
            val key = packageGroupKey(cls)
            groupedClasses.getOrPut(key) { ArrayList() }.add(cls)
        }
        val candidates = groupedClasses.entries.map { (prefix, classes) ->
            val sorted = classes.distinct().sorted()
            val methods = sorted.sumOf { methodCountsByClass[it] ?: 0 }
            PackageCandidate(
                packagePrefix = prefix,
                classCount = sorted.size,
                methodCount = methods,
                sampleClasses = sorted.take(5)
            )
        }.sortedWith(compareByDescending<PackageCandidate> { it.classCount }.thenBy { it.packagePrefix })
        return aotCount to candidates
    }

    fun formatReport(report: Report): String = buildString {
        appendLine("====================================================")
        appendLine("  Dependency Inference Report")
        appendLine("====================================================")
        appendLine("Binary: ${report.binaryPath}")
        appendLine("ImageResources table present: ${report.resourceTablePresent} (${report.totalEmbeddedResources} records)")
        appendLine("Total image classes: ${report.totalMappedClasses} (AOT generated: ${report.aotClassCount})")
        appendLine()

        appendLine("== Level 1: Proved Coordinates & Versions (exact binary resource proof) ==")
        if (report.provedArtifacts.isEmpty()) {
            appendLine("  (none found in embedded resources)")
        } else {
            for (p in report.provedArtifacts) {
                val coord = listOfNotNull(p.groupId, p.artifactId).joinToString(":").takeIf { it.isNotEmpty() }
                val label = coord ?: p.title ?: p.moduleName ?: "(unnamed)"
                val ver = p.version ?: "(version not present)"
                appendLine("  - $label @ $ver  [${p.evidenceKind}: ${p.resource}]")
            }
        }
        appendLine()

        appendLine("== Level 2: Embedded Metadata Resources (service/config/path evidence) ==")
        if (report.resourceEvidence.isEmpty()) {
            appendLine("  (none found)")
        } else {
            for (e in report.resourceEvidence) {
                val detail = if (e.entries.isEmpty()) "" else " -> ${e.entries.take(4).joinToString(", ")}" +
                    if (e.entries.size > 4) " (+${e.entries.size - 4} more)" else ""
                appendLine("  - [${e.evidenceKind}] ${e.resource} (fromJar=${e.fromJar})$detail")
            }
        }
        appendLine()

        appendLine("== Level 3: Non-Platform Package Inventory (class/package-only candidates; version NOT proved) ==")
        if (report.packageCandidates.isEmpty()) {
            appendLine("  (none)")
        } else {
            for (c in report.packageCandidates) {
                appendLine("  - ${c.packagePrefix}: ${c.classCount} classes, ${c.methodCount} compiled methods (e.g. ${c.sampleClasses.take(3).joinToString(", ")})")
            }
        }
    }

    fun writeJson(report: Report, outputDir: Path): Path {
        Files.createDirectories(outputDir)
        val outFile = outputDir.resolve("inferred-dependencies.json")
        val payload = linkedMapOf(
            "binaryPath" to report.binaryPath,
            "resourceTablePresent" to report.resourceTablePresent,
            "totalEmbeddedResources" to report.totalEmbeddedResources,
            "totalMappedClasses" to report.totalMappedClasses,
            "aotClassCount" to report.aotClassCount,
            "provedArtifacts" to report.provedArtifacts.map { p ->
                linkedMapOf(
                    "evidenceKind" to p.evidenceKind,
                    "resource" to p.resource,
                    "groupId" to p.groupId,
                    "artifactId" to p.artifactId,
                    "title" to p.title,
                    "version" to p.version,
                    "moduleName" to p.moduleName
                )
            },
            "resourceEvidence" to report.resourceEvidence.map { e ->
                linkedMapOf(
                    "evidenceKind" to e.evidenceKind,
                    "resource" to e.resource,
                    "fromJar" to e.fromJar,
                    "entries" to e.entries
                )
            },
            "packageCandidates" to report.packageCandidates.map { c ->
                linkedMapOf(
                    "packagePrefix" to c.packagePrefix,
                    "classCount" to c.classCount,
                    "methodCount" to c.methodCount,
                    "sampleClasses" to c.sampleClasses,
                    "note" to c.note
                )
            }
        )
        Files.writeString(outFile, JSONUtils.toJson(payload))
        return outFile
    }

    private fun loadProperties(bytes: ByteArray): Properties? = try {
        Properties().apply { load(ByteArrayInputStream(bytes)) }
    } catch (_: Throwable) {
        null
    }

    private fun parseLineList(bytes: ByteArray): List<String> =
        String(bytes, StandardCharsets.UTF_8)
            .lineSequence()
            .map { it.substringBefore('#').trim() }
            .filter { it.isNotEmpty() }
            .distinct()
            .toList()

    private fun parsePropertiesKeys(bytes: ByteArray): List<String> =
        loadProperties(bytes)?.stringPropertyNames()?.sorted().orEmpty()
}
