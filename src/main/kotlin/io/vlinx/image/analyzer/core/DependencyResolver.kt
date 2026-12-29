package io.vlinx.image.analyzer.core

import io.vlinx.configutils.JSONUtils
import io.vlinx.image.analyzer.ClassFilters
import io.vlinx.image.analyzer.binfile.BinaryFile
import io.vlinx.image.analyzer.codegen.PlatformBytecode
import io.vlinx.logging.Logger
import org.w3c.dom.Element
import org.w3c.dom.Node
import java.nio.file.Files
import java.nio.file.Path
import java.security.MessageDigest
import java.util.Properties
import java.util.jar.JarFile
import java.util.zip.ZipFile
import javax.xml.XMLConstants
import javax.xml.parsers.DocumentBuilderFactory

/**
 * Verifier-backed automatic runtime dependency resolver (`--auto-classpath`).
 *
 * Resolves runtime dependency JARs from local Maven/Gradle repositories strictly by:
 *  1. Extracting binary-proved `(class, isInterface, superName, methodName, sourceLine)`
 *     fingerprints from `ImageCodeInfo` + `Hubs` and Level 1 version anchors from `ImageResources`.
 *  2. Indexing candidate JARs & POMs from configured local repositories.
 *  3. Mathematically verifying every candidate JAR against the binary fingerprint via bytecode
 *     subset proof (`PlatformBytecode.readClass` on multi-release resolved entries). Any single
 *     conflict (missing method, mismatched superclass/interface bit, or observed source line
 *     absent from the JAR's `LineNumberTable`) rejects the candidate (fail-closed).
 *  4. Using binary-anchored BOM POMs (e.g. `spring-boot-dependencies`) and verified POM
 *     `<dependencies>` strictly as disambiguators among 0-conflict candidates and to close
 *     compile/runtime transitive dependencies (such as annotation-only JARs).
 *
 * Never fabricates versions or guesses on conflict; any unresolvable or private/application
 * classes are left out of `RuntimeDependencies` so they are decompiled as user code.
 */
internal object DependencyResolver {

    data class MavenCoord(
        val groupId: String,
        val artifactId: String,
        val version: String
    ) {
        val ga: String get() = "$groupId:$artifactId"
        val gav: String get() = "$groupId:$artifactId:$version"
    }

    data class IndexedJar(
        val path: Path,
        val coord: MavenCoord?,
        val classes: Set<String>,
        val pomPath: Path?
    )

    data class PomDependency(
        val groupId: String,
        val artifactId: String,
        val version: String?,
        val scope: String,
        val optional: Boolean,
        val type: String,
        val classifier: String?,
        val exclusions: Set<String>
    ) {
        val ga: String get() = "$groupId:$artifactId"
    }

    data class RawPom(
        val path: Path,
        val coord: MavenCoord?,
        val parent: MavenCoord?,
        val properties: Map<String, String>,
        val managedEntries: List<PomDependency>,
        val dependencies: List<PomDependency>
    )

    data class EffectivePom(
        val coord: MavenCoord?,
        val properties: Map<String, String>,
        val managedVersions: Map<String, String>,
        val dependencies: List<PomDependency>
    )

    data class VerificationResult(
        val jarPath: Path,
        val coord: MavenCoord?,
        val matchedClasses: Int,
        val verifiedMethods: Int,
        val verifiedLines: Int,
        val conflicts: List<String>,
        val matchedClassNames: Set<String> = emptySet()
    ) {
        val passed: Boolean get() = conflicts.isEmpty() && matchedClasses > 0
    }

    data class ResolvedArtifact(
        val path: Path,
        val coord: MavenCoord?,
        val sha256: String,
        val classCount: Int,
        val resolutionKind: String,
        val matchedBinaryClasses: Int,
        val verifiedMethods: Int,
        val verifiedLines: Int,
        val bomAnchored: Boolean
    )

    data class AmbiguousArtifact(
        val key: String,
        val candidates: List<String>,
        val reason: String
    )

    data class RejectedCandidate(
        val path: String,
        val coord: String?,
        val matchedClasses: Int,
        val conflictCount: Int,
        val sampleConflicts: List<String>
    )

    data class ResolutionReport(
        val binaryPath: String,
        val repoRoots: List<String>,
        val scannedJarCount: Int,
        val matchedBomAnchors: List<String>,
        val resolvedArtifacts: List<ResolvedArtifact>,
        val ambiguousArtifacts: List<AmbiguousArtifact>,
        val rejectedCandidates: List<RejectedCandidate>,
        val unresolvedPackages: List<DependencyInference.PackageCandidate>
    )

    private val SKIP_JAR_SUFFIXES = listOf(
        "-sources.jar", "-javadoc.jar", "-tests.jar", "-test-sources.jar", "-test-javadoc.jar", "-scaladoc.jar"
    )

    private const val ACC_INTERFACE = 0x0200

    /**
     * Methods inherited by every Java reference type from `java.lang.Object`.
     * GraalVM Native Image emits vtable/stub entries under a concrete class's name for
     * unlinked/optional classes (e.g. `CracDelegate.clone/equals/hashCode/toString`)
     * with no source lines in that class. They are accepted without a direct declaration
     * ONLY when the binary observes no positive source lines for `(cls, methodName)`.
     */
    private val OBJECT_INHERITED_METHODS = setOf(
        "clone", "equals", "hashCode", "toString", "finalize", "getClass", "notify", "notifyAll", "wait"
    )

    fun defaultRepoRoots(): List<Path> {
        val home = System.getProperty("user.home")?.takeIf { it.isNotBlank() } ?: return emptyList()
        val roots = ArrayList<Path>()
        val m2 = Path.of(home, ".m2", "repository")
        if (Files.isDirectory(m2)) roots.add(m2)
        val gradle = Path.of(home, ".gradle", "caches", "modules-2", "files-2.1")
        if (Files.isDirectory(gradle)) roots.add(gradle)
        return roots
    }

    fun resolve(
        binary: BinaryFile,
        repoRoots: List<Path> = defaultRepoRoots(),
        excludedClassFilters: List<String> = emptyList(),
        remoteEnabled: Boolean = false,
        remoteCacheDir: Path? = null,
        remoteClient: MavenRemoteClient? = null
    ): ResolutionReport {
        val effectiveCache = if (remoteEnabled) (remoteCacheDir ?: MavenRemoteClient.defaultCacheDir()) else null
        val initialRoots = if (effectiveCache != null && Files.isDirectory(effectiveCache)) {
            (repoRoots + listOf(effectiveCache)).distinct()
        } else {
            repoRoots
        }
        val localReport = resolveLocal(binary, initialRoots, excludedClassFilters)
        if (!remoteEnabled) return localReport

        val fingerprint = DependencyInference.extractFingerprint(binary)
        val inference = DependencyInference.analyze(binary)
        val mainPkg = fingerprint.mainClassOwner?.substringBeforeLast('.', "")?.takeIf { it.isNotBlank() }
        val hasUnresolvedLibraryPackages = localReport.unresolvedPackages.any { pkg ->
            (mainPkg == null || (pkg.packagePrefix != mainPkg && !pkg.packagePrefix.startsWith("$mainPkg."))) &&
                (excludedClassFilters.isEmpty() || !ClassFilters.matchesAny("${pkg.packagePrefix}.Dummy", excludedClassFilters))
        }
        if (!hasUnresolvedLibraryPackages) return localReport

        val cacheDir = effectiveCache!!
        val client = remoteClient ?: MavenRemoteClient()
        val alreadyCovered = HashSet<String>()
        for (art in localReport.resolvedArtifacts) {
            scanJarClasses(art.path)?.let(alreadyCovered::addAll)
        }
        val localBomManaged = LinkedHashMap<String, String>()
        if (localReport.matchedBomAnchors.isNotEmpty()) {
            val discovery = discoverRepositoryFiles(initialRoots.mapNotNull { if (Files.isDirectory(it)) it.toRealPath() else null }.distinct())
            val rawCache = HashMap<Path, RawPom>()
            val effCache = HashMap<MavenCoord, EffectivePom>()
            for ((_, eff) in findAnchoredBoms(inference.provedArtifacts, discovery.pomByCoord, rawCache, effCache)) {
                for ((ga, ver) in eff.managedVersions) localBomManaged.putIfAbsent(ga, ver)
            }
        }
        val fetchSummary = client.fetchCandidates(
            inference = inference,
            fingerprint = fingerprint,
            alreadyCoveredClasses = alreadyCovered,
            localBomManaged = localBomManaged,
            cacheDir = cacheDir,
            excludedClassFilters = excludedClassFilters
        )
        if (fetchSummary.fetchedJars.isEmpty() && fetchSummary.fetchedBoms.isEmpty()) return localReport

        // Re-run unified strict fail-closed local verifier including the remote cache directory
        return resolveLocal(binary, (repoRoots + listOf(cacheDir)).distinct(), excludedClassFilters)
    }

    private fun resolveLocal(
        binary: BinaryFile,
        repoRoots: List<Path>,
        excludedClassFilters: List<String>
    ): ResolutionReport {
        val existingRoots = repoRoots.mapNotNull { root ->
            if (Files.isDirectory(root)) root.toRealPath() else null
        }.distinct()

        val inference = DependencyInference.analyze(binary)
        val fingerprint = DependencyInference.extractFingerprint(binary)
        val binaryClasses = fingerprint.classes.keys

        if (existingRoots.isEmpty()) {
            Logger.WARN("No local Maven/Gradle repository directories found for --auto-classpath")
            return ResolutionReport(
                binaryPath = binary.filePath,
                repoRoots = emptyList(),
                scannedJarCount = 0,
                matchedBomAnchors = emptyList(),
                resolvedArtifacts = emptyList(),
                ambiguousArtifacts = emptyList(),
                rejectedCandidates = emptyList(),
                unresolvedPackages = inference.packageCandidates
            )
        }

        // Step 1: Discover JARs & POMs in local repositories
        val discovery = discoverRepositoryFiles(existingRoots)
        Logger.INFO("Auto-classpath: discovered ${discovery.jarPaths.size} JARs and ${discovery.pomByCoord.size} POMs across ${existingRoots.size} repo root(s)")

        // Step 2: Fast zip central-directory scan; keep JARs overlapping observed binary classes
        val candidateJars = ArrayList<IndexedJar>()
        val seenCoords = HashSet<MavenCoord>()
        for (jarPath in discovery.jarPaths) {
            val pathCoord = inferCoordFromPath(jarPath, existingRoots)
            if (pathCoord != null && pathCoord in seenCoords) continue
            val classes = scanJarClasses(jarPath) ?: continue
            if (classes.isEmpty()) continue
            var overlaps = false
            for (c in classes) {
                if (c in binaryClasses) {
                    overlaps = true
                    break
                }
            }
            if (!overlaps) continue
            val coord = pathCoord ?: readPomPropertiesCoord(jarPath)
            if (coord != null && !seenCoords.add(coord)) continue
            val pomPath = coord?.let { discovery.pomByCoord[it] } ?: siblingPom(jarPath)
            candidateJars.add(IndexedJar(jarPath, coord, classes, pomPath))
        }

        // Step 3: Filter out any JAR owning the binary's main class or explicitly analyzed classes
        val mainOwner = fingerprint.mainClassOwner
        val eligibleCandidates = candidateJars.filter { jar ->
            if (mainOwner != null && mainOwner in jar.classes) {
                Logger.INFO("Auto-classpath: excluding ${jar.path.fileName} because it owns main class $mainOwner")
                return@filter false
            }
            if (excludedClassFilters.isNotEmpty() && jar.classes.any { ClassFilters.matchesAny(it, excludedClassFilters) }) {
                Logger.INFO("Auto-classpath: excluding ${jar.path.fileName} because it overlaps --analyze-class filters")
                return@filter false
            }
            true
        }

        // Step 4: Parse BOMs anchored by Level 1 binary-proved artifacts
        val pomCache = HashMap<MavenCoord, EffectivePom>()
        val rawPomCache = HashMap<Path, RawPom>()
        val bomManaged = LinkedHashMap<String, String>()
        val matchedBoms = ArrayList<String>()
        val anchoredBoms = findAnchoredBoms(inference.provedArtifacts, discovery.pomByCoord, rawPomCache, pomCache)
        for ((bomCoord, effectiveBom) in anchoredBoms) {
            matchedBoms.add(bomCoord.gav)
            for ((ga, ver) in effectiveBom.managedVersions) {
                bomManaged.putIfAbsent(ga, ver)
            }
        }
        if (matchedBoms.isNotEmpty()) {
            Logger.INFO("Auto-classpath: Level-1 anchored BOM(s): ${matchedBoms.joinToString(", ")}")
        }

        // Step 5: Strict bytecode subset verification on every eligible candidate JAR
        val passing = ArrayList<Pair<IndexedJar, VerificationResult>>()
        val rejected = ArrayList<RejectedCandidate>()
        val rejectedCoords = HashSet<MavenCoord>()
        for (jar in eligibleCandidates) {
            val vr = verifyJar(jar.path, jar.coord, jar.classes, fingerprint)
            if (vr.passed) {
                passing.add(jar to vr)
            } else if (vr.matchedClasses > 0) {
                jar.coord?.let(rejectedCoords::add)
                rejected.add(
                    RejectedCandidate(
                        path = jar.path.toString(),
                        coord = jar.coord?.gav,
                        matchedClasses = vr.matchedClasses,
                        conflictCount = vr.conflicts.size,
                        sampleConflicts = vr.conflicts.take(5)
                    )
                )
            }
        }

        // Step 6: Group passing candidates by Maven GA (or exact matched class set for flat JARs) and select strictly
        val byGroup = passing.groupBy { (jar, vr) ->
            jar.coord?.ga ?: ("classes:" + vr.matchedClassNames.sorted().joinToString(","))
        }
        val selectedByKey = LinkedHashMap<String, SelectedEntry>()
        val deferredGroups = LinkedHashMap<String, List<Pair<IndexedJar, VerificationResult>>>()

        for ((key, entries) in byGroup) {
            // Deduplicate identical JARs by SHA-256
            val uniqueEntries = entries.distinctBy { sha256(it.first.path) }
            if (uniqueEntries.size == 1) {
                val (jar, vr) = uniqueEntries.single()
                val anchored = jar.coord != null && bomManaged[jar.coord.ga] == jar.coord.version
                selectedByKey[key] = SelectedEntry(
                    jar = jar,
                    vr = vr,
                    kind = if (anchored) "bytecode-verified+bom-anchor" else "bytecode-verified",
                    bomAnchored = anchored
                )
            } else {
                // Multiple distinct versions passed with 0 conflicts; check Level-1 anchored BOM
                val bomVer = bomManaged[key]
                val bomMatch = if (bomVer != null) uniqueEntries.filter { it.first.coord?.version == bomVer } else emptyList()
                if (bomMatch.size == 1) {
                    val (jar, vr) = bomMatch.single()
                    selectedByKey[key] = SelectedEntry(
                        jar = jar,
                        vr = vr,
                        kind = "bytecode-verified+bom-anchor",
                        bomAnchored = true
                    )
                } else {
                    deferredGroups[key] = uniqueEntries
                }
            }
        }

        // Step 6.25: Prune verified JARs whose classes collide with higher-priority verified JARs
        // BEFORE BOM anchoring and POM transitive closure. Otherwise, e.g., a Spring Boot 4.x split
        // module (`spring-boot-jdbc-4.1.0.jar`) matching a few classes already owned by
        // `spring-boot-autoconfigure-3.5.16.jar` would contradict `spring-boot-dependencies:3.5.16`
        // and pull unrelated 4.x transitive dependencies during Step 7.
        run {
            val orderedPre = selectedByKey.entries.sortedWith(
                compareByDescending<Map.Entry<String, SelectedEntry>> { it.value.vr.matchedClasses }
                    .thenByDescending { it.value.vr.verifiedLines }
                    .thenBy { if (it.value.kind.startsWith("bytecode-verified")) 0 else 1 }
                    .thenBy { it.value.jar.coord?.gav ?: it.value.jar.path.toString() }
            )
            val preClaimed = HashSet<String>()
            val dropKeys = ArrayList<String>()
            for ((k, entry) in orderedPre) {
                val collision = entry.jar.classes.firstOrNull { it in preClaimed }
                if (collision != null) {
                    Logger.WARN("Auto-classpath: skipping ${entry.jar.path.fileName} due to duplicate class $collision already owned by a higher-priority verified JAR")
                    dropKeys.add(k)
                } else {
                    preClaimed.addAll(entry.jar.classes)
                }
            }
            for (k in dropKeys) selectedByKey.remove(k)
        }

        // Step 6.5: Anchor BOMs from uniquely bytecode-verified artifacts (Step 6).
        // A BOM `G:A:V` (e.g. `org.springframework.boot:spring-boot-dependencies:3.5.6`,
        // `com.fasterxml.jackson:jackson-bom:2.19.2`) is proved when uniquely bytecode-verified
        // JARs in the same Maven group family match its exact version with zero same-family
        // contradictions. Unlike global 0-contradiction BOM matching, this remains sound when
        // an application POM overrides an unrelated leaf dependency (e.g. webjars-locator-lite),
        // and it only disambiguates deferred 0-conflict multi-version groups when all anchored
        // BOMs agree on a unique version.
        if (deferredGroups.isNotEmpty() || matchedBoms.isEmpty()) {
            val verifiedCoords = selectedByKey.values.mapNotNull { it.jar.coord }
            if (verifiedCoords.isNotEmpty()) {
                val candidateBomCoords = discovery.pomByCoord.keys.filter { coord ->
                    coord.artifactId == "spring-boot-dependencies" ||
                        coord.artifactId.endsWith("-bom") ||
                        coord.artifactId.endsWith("-dependencies")
                }.sortedBy { it.gav }
                val extraManagedVotes = LinkedHashMap<String, MutableSet<String>>()
                val extraBoms = ArrayList<MavenCoord>()
                for (bomCoord in candidateBomCoords) {
                    val sameFamily = verifiedCoords.filter { vc ->
                        vc.groupId == bomCoord.groupId || vc.groupId.startsWith("${bomCoord.groupId}.")
                    }
                    if (sameFamily.isEmpty()) continue
                    if (sameFamily.any { it.version != bomCoord.version }) continue
                    val bomPath = discovery.pomByCoord[bomCoord] ?: continue
                    val effective = resolveEffectivePom(bomPath, bomCoord, discovery.pomByCoord, rawPomCache, pomCache, HashSet())
                        ?: continue
                    if (effective.managedVersions.isEmpty()) continue
                    val managedFamilyHits = sameFamily.count { vc -> effective.managedVersions[vc.ga] == vc.version }
                    if (managedFamilyHits == 0) continue
                    extraBoms.add(bomCoord)
                    if (bomCoord.gav !in matchedBoms) matchedBoms.add(bomCoord.gav)
                    for ((ga, ver) in effective.managedVersions) {
                        extraManagedVotes.getOrPut(ga) { LinkedHashSet() }.add(ver)
                    }
                }
                for ((ga, vers) in extraManagedVotes) {
                    if (vers.size == 1) bomManaged.putIfAbsent(ga, vers.single())
                }
                if (extraBoms.isNotEmpty()) {
                    Logger.INFO("Auto-classpath: Bytecode-anchored BOM(s): ${extraBoms.joinToString(", ") { it.gav }}")
                }
                for ((key, uniqueEntries) in deferredGroups.entries.toList()) {
                    val bomVer = bomManaged[key] ?: continue
                    val bomMatch = uniqueEntries.filter { it.first.coord?.version == bomVer }
                    if (bomMatch.size == 1) {
                        val (jar, vr) = bomMatch.single()
                        selectedByKey[key] = SelectedEntry(
                            jar = jar,
                            vr = vr,
                            kind = "bytecode-verified+bom-anchor",
                            bomAnchored = true
                        )
                        deferredGroups.remove(key)
                    }
                }
            }
        }

        // Step 7: Fixed-point POM transitive closure & POM-linked disambiguation
        val pomVisited = HashSet<Path>()
        var changed = true
        while (changed) {
            changed = false
            val currentSnapshot = selectedByKey.values.toList()
            for (sel in currentSnapshot) {
                val pomPath = sel.jar.pomPath ?: continue
                if (!pomVisited.add(pomPath)) continue
                val effective = resolveEffectivePom(pomPath, sel.jar.coord, discovery.pomByCoord, rawPomCache, pomCache, HashSet())
                    ?: continue
                for (dep in effective.dependencies) {
                    if (dep.optional) continue
                    if (dep.scope !in setOf("compile", "runtime", "")) continue
                    if (dep.type !in setOf("jar", "")) continue
                    if (!dep.classifier.isNullOrBlank()) continue
                    val depVer = bomManaged[dep.ga]?.takeIf { discovery.jarByCoord.containsKey(MavenCoord(dep.groupId, dep.artifactId, it)) }
                        ?: dep.version
                        ?: effective.managedVersions[dep.ga]
                        ?: bomManaged[dep.ga]
                        ?: continue
                    if (depVer.contains("\${")) continue
                    val depCoord = MavenCoord(dep.groupId, dep.artifactId, depVer)

                    // 7a. Can this POM dependency disambiguate a deferred 0-conflict group?
                    val deferred = deferredGroups[dep.ga]
                    if (deferred != null) {
                        val match = deferred.firstOrNull { it.first.coord == depCoord }
                        if (match != null) {
                            selectedByKey[dep.ga] = SelectedEntry(
                                jar = match.first,
                                vr = match.second,
                                kind = "bytecode-verified+pom-linked",
                                bomAnchored = bomManaged[dep.ga] == depVer
                            )
                            deferredGroups.remove(dep.ga)
                            changed = true
                        }
                        continue
                    }

                    // 7b. Already selected or previously rejected?
                    if (dep.ga in selectedByKey || depCoord in rejectedCoords) continue

                    // 7c. Pull in required transitive runtime JAR (e.g. annotation-only JARs like jackson-annotations)
                    val depJarPath = discovery.jarByCoord[depCoord] ?: continue
                    val depClasses = scanJarClasses(depJarPath) ?: continue
                    if (depClasses.isEmpty()) continue
                    if (mainOwner != null && mainOwner in depClasses) continue
                    if (excludedClassFilters.isNotEmpty() && depClasses.any { ClassFilters.matchesAny(it, excludedClassFilters) }) continue

                    val overlapBinary = depClasses.any { it in binaryClasses }
                    val vr = if (overlapBinary) {
                        val v = verifyJar(depJarPath, depCoord, depClasses, fingerprint)
                        if (!v.passed) {
                            rejected.add(
                                RejectedCandidate(
                                    path = depJarPath.toString(),
                                    coord = depCoord.gav,
                                    matchedClasses = v.matchedClasses,
                                    conflictCount = v.conflicts.size,
                                    sampleConflicts = v.conflicts.take(5)
                                )
                            )
                            continue
                        }
                        v
                    } else {
                        VerificationResult(depJarPath, depCoord, 0, 0, 0, emptyList())
                    }

                    val depPom = discovery.pomByCoord[depCoord] ?: siblingPom(depJarPath)
                    selectedByKey[dep.ga] = SelectedEntry(
                        jar = IndexedJar(depJarPath, depCoord, depClasses, depPom),
                        vr = vr,
                        kind = if (overlapBinary) "bytecode-verified+pom-linked" else "transitive-pom-dependency",
                        bomAnchored = bomManaged[dep.ga] == depVer
                    )
                    changed = true
                }
            }
        }

        // Step 7.5: Hub-proved zero-method API/annotation JARs anchored by proved BOMs
        // (e.g. `javax.cache:cache-api:1.1.1` whose `javax.cache.CacheManager` interface is present
        // as a DynamicHub in the binary's image heap even though it has 0 standalone compiled methods).
        if (bomManaged.isNotEmpty()) {
            val selectedClasses = selectedByKey.values.flatMapTo(HashSet<String>()) { it.jar.classes }
            val unclaimedHubClasses = Hubs.of(binary).allHubs()
                .map { it.name }
                .filterTo(HashSet()) { it !in selectedClasses && it.contains('.') && !it.startsWith("[") }
            if (unclaimedHubClasses.isNotEmpty()) {
                for ((ga, ver) in bomManaged) {
                    if (ga in selectedByKey || ga in deferredGroups) continue
                    val sep = ga.indexOf(':')
                    if (sep <= 0) continue
                    val depCoord = MavenCoord(ga.substring(0, sep), ga.substring(sep + 1), ver)
                    if (depCoord in rejectedCoords) continue
                    val depJarPath = discovery.jarByCoord[depCoord] ?: continue
                    val depClasses = scanJarClasses(depJarPath) ?: continue
                    if (depClasses.isEmpty()) continue
                    if (mainOwner != null && mainOwner in depClasses) continue
                    if (excludedClassFilters.isNotEmpty() && depClasses.any { ClassFilters.matchesAny(it, excludedClassFilters) }) continue
                    if (depClasses.none { it in unclaimedHubClasses }) continue
                    val overlapBinary = depClasses.any { it in binaryClasses }
                    val vr = if (overlapBinary) {
                        val v = verifyJar(depJarPath, depCoord, depClasses, fingerprint)
                        if (!v.passed) continue
                        v
                    } else {
                        VerificationResult(depJarPath, depCoord, 0, 0, 0, emptyList())
                    }
                    val depPom = discovery.pomByCoord[depCoord] ?: siblingPom(depJarPath)
                    selectedByKey[ga] = SelectedEntry(
                        jar = IndexedJar(depJarPath, depCoord, depClasses, depPom),
                        vr = vr,
                        kind = "hub-proved+bom-anchor",
                        bomAnchored = true
                    )
                    unclaimedHubClasses.removeAll(depClasses)
                }
            }
        }

        // Step 8: Any still-deferred multi-version groups are recorded as ambiguous (fail-closed)
        val ambiguous = deferredGroups.entries.map { (key, entries) ->
            val displayKey = if (key.startsWith("classes:")) {
                val sampleCls = entries.first().second.matchedClassNames.sorted().take(3).joinToString(", ")
                "unlabeled-jar[$sampleCls (${entries.first().second.matchedClasses} classes)]"
            } else key
            AmbiguousArtifact(
                key = displayKey,
                candidates = entries.map { it.first.coord?.gav ?: it.first.path.toString() }.sorted(),
                reason = "multiple distinct versions passed bytecode verification with 0 conflicts and no BOM/POM anchor selected a unique version"
            )
        }.sortedBy { it.key }

        // Step 9: Deduplicate overlapping class owners so RuntimeDependencies.Index.read succeeds cleanly
        val ordered = selectedByKey.values.sortedWith(
            compareByDescending<SelectedEntry> { it.vr.matchedClasses }
                .thenByDescending { it.vr.verifiedLines }
                .thenBy { if (it.kind.startsWith("bytecode-verified")) 0 else 1 }
                .thenBy { it.jar.coord?.gav ?: it.jar.path.toString() }
        )
        val claimedClasses = HashSet<String>()
        val finalArtifacts = ArrayList<ResolvedArtifact>()
        for (entry in ordered) {
            val collision = entry.jar.classes.firstOrNull { it in claimedClasses }
            if (collision != null) {
                Logger.WARN("Auto-classpath: skipping ${entry.jar.path.fileName} due to duplicate class $collision already owned by a higher-priority verified JAR")
                continue
            }
            claimedClasses.addAll(entry.jar.classes)
            finalArtifacts.add(
                ResolvedArtifact(
                    path = entry.jar.path,
                    coord = entry.jar.coord,
                    sha256 = sha256(entry.jar.path),
                    classCount = entry.jar.classes.size,
                    resolutionKind = entry.kind,
                    matchedBinaryClasses = entry.vr.matchedClasses,
                    verifiedMethods = entry.vr.verifiedMethods,
                    verifiedLines = entry.vr.verifiedLines,
                    bomAnchored = entry.bomAnchored
                )
            )
        }

        // Step 10: Compute remaining unresolved non-platform packages (e.g. app code & private SDKs)
        val unresolvedClasses = fingerprint.classes.keys.filter { it !in claimedClasses }
        val methodCounts = fingerprint.classes.mapValues { it.value.methodNames.size }
        val (_, unresolvedPackages) = DependencyInference.buildPackageInventory(
            allClasses = unresolvedClasses,
            methodCountsByClass = methodCounts
        )

        return ResolutionReport(
            binaryPath = binary.filePath,
            repoRoots = existingRoots.map { it.toString() },
            scannedJarCount = discovery.jarPaths.size,
            matchedBomAnchors = matchedBoms.distinct().sorted(),
            resolvedArtifacts = finalArtifacts.sortedBy { it.coord?.gav ?: it.path.toString() },
            ambiguousArtifacts = ambiguous,
            rejectedCandidates = rejected.sortedWith(compareBy<RejectedCandidate> { it.coord ?: it.path }.thenBy { it.conflictCount }),
            unresolvedPackages = unresolvedPackages
        )
    }

    private data class SelectedEntry(
        val jar: IndexedJar,
        val vr: VerificationResult,
        val kind: String,
        val bomAnchored: Boolean
    )

    private data class RepoDiscovery(
        val jarPaths: List<Path>,
        val jarByCoord: Map<MavenCoord, Path>,
        val pomByCoord: Map<MavenCoord, Path>
    )

    private fun discoverRepositoryFiles(roots: List<Path>): RepoDiscovery {
        val jars = ArrayList<Path>()
        val jarByCoord = LinkedHashMap<MavenCoord, Path>()
        val pomByCoord = LinkedHashMap<MavenCoord, Path>()
        for (root in roots) {
            try {
                Files.walk(root).use { stream ->
                    stream.forEach { p ->
                        if (!Files.isRegularFile(p)) return@forEach
                        val name = p.fileName?.toString() ?: return@forEach
                        when {
                            name.endsWith(".jar") -> {
                                if (SKIP_JAR_SUFFIXES.any { name.endsWith(it) }) return@forEach
                                jars.add(p)
                                inferCoordFromPath(p, roots)?.let { coord ->
                                    jarByCoord.putIfAbsent(coord, p)
                                }
                            }
                            name.endsWith(".pom") -> {
                                inferCoordFromPath(p, roots)?.let { coord ->
                                    pomByCoord.putIfAbsent(coord, p)
                                }
                            }
                        }
                    }
                }
            } catch (t: Throwable) {
                Logger.WARN("Auto-classpath: error scanning repo $root: ${t.message}")
            }
        }
        return RepoDiscovery(jars, jarByCoord, pomByCoord)
    }

    internal fun inferCoordFromPath(file: Path, roots: List<Path>): MavenCoord? {
        val fileName = file.fileName?.toString() ?: return null
        val ext = when {
            fileName.endsWith(".jar") -> ".jar"
            fileName.endsWith(".pom") -> ".pom"
            else -> return null
        }
        for (root in roots) {
            if (!file.startsWith(root)) continue
            val rel = root.relativize(file)
            val parts = (0 until rel.nameCount).map { rel.getName(it).toString() }
            // Maven layout: <g1>/<g2>/.../<artifact>/<version>/<artifact>-<version>.<ext>
            if (parts.size >= 4) {
                val version = parts[parts.size - 2]
                val artifact = parts[parts.size - 3]
                if (fileName == "$artifact-$version$ext") {
                    val group = parts.subList(0, parts.size - 3).joinToString(".")
                    if (group.isNotEmpty()) return MavenCoord(group, artifact, version)
                }
            }
            // Gradle files-2.1 layout: <group>/<artifact>/<version>/<sha1>/<artifact>-<version>.<ext>
            if (parts.size == 5) {
                val group = parts[0]
                val artifact = parts[1]
                val version = parts[2]
                if (fileName == "$artifact-$version$ext" && group.isNotEmpty()) {
                    return MavenCoord(group, artifact, version)
                }
            }
        }
        return null
    }

    private fun siblingPom(jarPath: Path): Path? {
        val name = jarPath.fileName?.toString() ?: return null
        if (!name.endsWith(".jar")) return null
        val pom = jarPath.resolveSibling(name.removeSuffix(".jar") + ".pom")
        return if (Files.isRegularFile(pom)) pom else null
    }

    internal fun scanJarClasses(jarPath: Path): Set<String>? = try {
        JarFile(jarPath.toFile(), false, ZipFile.OPEN_READ, Runtime.version()).use { jar ->
            val out = LinkedHashSet<String>()
            jar.versionedStream().use { entries ->
                entries.forEach { entry ->
                    val name = entry.name
                    if (!entry.isDirectory && name.endsWith(".class") &&
                        !name.startsWith("META-INF/") && name != "module-info.class") {
                        out.add(name.removeSuffix(".class").replace('/', '.'))
                    }
                }
            }
            out
        }
    } catch (_: Throwable) {
        null
    }

    private fun readPomPropertiesCoord(jarPath: Path): MavenCoord? = try {
        JarFile(jarPath.toFile(), false, ZipFile.OPEN_READ, Runtime.version()).use { jar ->
            val found = ArrayList<MavenCoord>()
            val entries = jar.entries()
            while (entries.hasMoreElements()) {
                val entry = entries.nextElement()
                if (!entry.isDirectory && entry.name.startsWith("META-INF/maven/") && entry.name.endsWith("/pom.properties")) {
                    val props = Properties()
                    jar.getInputStream(entry).use { props.load(it) }
                    val g = props.getProperty("groupId")?.trim()?.takeIf { it.isNotEmpty() }
                    val a = props.getProperty("artifactId")?.trim()?.takeIf { it.isNotEmpty() }
                    val v = props.getProperty("version")?.trim()?.takeIf { it.isNotEmpty() }
                    if (g != null && a != null && v != null) found.add(MavenCoord(g, a, v))
                }
            }
            found.singleOrNull()
        }
    } catch (_: Throwable) {
        null
    }

    /**
     * Strict bytecode subset verifier: every observed class, interface bit, superclass,
     * compiled/inlined method name, and positive source line number in the binary fingerprint
     * for classes present in `jarPath` MUST be consistent with the JAR's bytecode.
     */
    internal fun verifyJar(
        jarPath: Path,
        coord: MavenCoord?,
        jarClasses: Set<String>,
        fingerprint: DependencyInference.BinaryFingerprint
    ): VerificationResult {
        val matched = jarClasses.filter { it in fingerprint.classes }.sorted()
        if (matched.isEmpty()) {
            return VerificationResult(jarPath, coord, 0, 0, 0, emptyList())
        }

        val conflicts = ArrayList<String>()
        var verifiedMethods = 0
        var verifiedLines = 0

        val javaHome = System.getProperty("java.home")
        try {
            JarFile(jarPath.toFile(), false, ZipFile.OPEN_READ, Runtime.version()).use { jar ->
                val jarClassCache = HashMap<String, PlatformBytecode.ClassInfo?>()
                fun loadJarClass(name: String): PlatformBytecode.ClassInfo? {
                    if (jarClassCache.containsKey(name)) return jarClassCache[name]
                    val e = jar.getJarEntry(name.replace('.', '/') + ".class")
                    val ci = if (e != null) {
                        runCatching { jar.getInputStream(e).use { PlatformBytecode.readClass(it.readBytes()) } }.getOrNull()
                    } else null
                    jarClassCache[name] = ci
                    return ci
                }
                for (cls in matched) {
                    val fp = fingerprint.classes[cls] ?: continue
                    val info = loadJarClass(cls)
                    if (info == null) {
                        conflicts.add("missing class entry: $cls")
                        continue
                    }

                    val jarIsInterface = (info.access and ACC_INTERFACE) != 0
                    if (fp.isInterface != null && fp.isInterface != jarIsInterface) {
                        conflicts.add("interface mismatch on $cls: binary=${fp.isInterface} jar=$jarIsInterface")
                    }

                    if (!jarIsInterface && fp.isInterface != true && fp.superName != null) {
                        val jarSuper = info.superName
                        if (jarSuper != null && jarSuper != fp.superName) {
                            conflicts.add("superclass mismatch on $cls: binary=${fp.superName} jar=$jarSuper")
                        }
                    }

                    val methodsByName = info.methods.groupBy { it.name }
                    for (mName in fp.methodNames) {
                        val obsLines = fp.methodLines[mName]
                        val jarMethods = methodsByName[mName]
                        if (jarMethods == null) {
                            if (obsLines.isNullOrEmpty() &&
                                (mName in OBJECT_INHERITED_METHODS ||
                                    isInheritedMethod(cls, mName, fingerprint, ::loadJarClass, javaHome))) {
                                continue
                            }
                            conflicts.add("missing method: $cls.$mName")
                            continue
                        }
                        verifiedMethods++
                        if (!obsLines.isNullOrEmpty()) {
                            val jarLines = HashSet<Int>()
                            for (jm in jarMethods) jarLines.addAll(jm.sourceLines)
                            if (jarLines.isNotEmpty()) {
                                for (line in obsLines) {
                                    if (line <= 0) continue
                                    if (line !in jarLines) {
                                        conflicts.add("line mismatch: $cls.$mName:$line not in jar lines")
                                    } else {
                                        verifiedLines++
                                    }
                                }
                            }
                        }
                    }
                }
            }
        } catch (t: Throwable) {
            conflicts.add("jar read error: ${t.message}")
        }

        return VerificationResult(
            jarPath = jarPath,
            coord = coord,
            matchedClasses = matched.size,
            verifiedMethods = verifiedMethods,
            verifiedLines = verifiedLines,
            conflicts = conflicts,
            matchedClassNames = matched.toSet()
        )
    }

    private fun isInheritedMethod(
        cls: String,
        methodName: String,
        fingerprint: DependencyInference.BinaryFingerprint,
        loadJarClass: (String) -> PlatformBytecode.ClassInfo?,
        javaHome: String?
    ): Boolean {
        val visited = HashSet<String>().apply { add(cls) }
        val queue = ArrayDeque<String>()
        fingerprint.classes[cls]?.let { start ->
            start.superName?.let(queue::add)
            start.interfaces.forEach(queue::add)
        }
        loadJarClass(cls)?.let { startJar ->
            startJar.superName?.let(queue::add)
            startJar.interfaces.forEach(queue::add)
        }
        while (queue.isNotEmpty() && visited.size < 128) {
            val cur = queue.removeFirst()
            if (!visited.add(cur)) continue
            val anc = fingerprint.classes[cur]
            if (anc != null) {
                if (methodName in anc.methodNames) return true
                anc.superName?.let(queue::add)
                anc.interfaces.forEach(queue::add)
            }
            val jarInfo = loadJarClass(cur)
            if (jarInfo != null) {
                if (jarInfo.methods.any { it.name == methodName }) return true
                jarInfo.superName?.let(queue::add)
                jarInfo.interfaces.forEach(queue::add)
            } else if (javaHome != null && (cur.startsWith("java.") || cur.startsWith("javax.") || cur.startsWith("jdk.") || cur.startsWith("sun."))) {
                val jdkInfo = PlatformBytecode.classInfoFromJdk(cur, javaHome)
                if (jdkInfo != null) {
                    if (jdkInfo.methods.any { it.name == methodName }) return true
                    jdkInfo.superName?.let(queue::add)
                    jdkInfo.interfaces.forEach(queue::add)
                }
            }
        }
        return false
    }

    private fun findAnchoredBoms(
        provedArtifacts: List<DependencyInference.ProvedArtifact>,
        pomByCoord: Map<MavenCoord, Path>,
        rawPomCache: MutableMap<Path, RawPom>,
        effectivePomCache: MutableMap<MavenCoord, EffectivePom>
    ): List<Pair<MavenCoord, EffectivePom>> {
        if (provedArtifacts.isEmpty()) return emptyList()
        val tomcatVersions = provedArtifacts
            .filter { it.evidenceKind == "server-info.properties" && it.title?.contains("Tomcat", ignoreCase = true) == true && !it.version.isNullOrBlank() }
            .mapNotNull { it.version }
            .toSet()
        val exactProvedCoords = provedArtifacts
            .mapNotNull { p ->
                val g = p.groupId; val a = p.artifactId; val v = p.version
                if (g != null && a != null && v != null) "$g:$a" to v else null
            }
            .toMap()

        if (tomcatVersions.isEmpty() && exactProvedCoords.isEmpty()) return emptyList()

        // Inspect Spring Boot BOMs (and any *-bom / *-dependencies POMs) in local repositories
        val candidateBomCoords = pomByCoord.keys.filter { coord ->
            coord.artifactId == "spring-boot-dependencies" ||
                coord.artifactId.endsWith("-bom") ||
                coord.artifactId.endsWith("-dependencies")
        }.sortedBy { it.gav }

        val matched = ArrayList<Pair<MavenCoord, EffectivePom>>()
        for (bomCoord in candidateBomCoords) {
            val bomPath = pomByCoord[bomCoord] ?: continue
            val effective = resolveEffectivePom(bomPath, bomCoord, pomByCoord, rawPomCache, effectivePomCache, HashSet())
                ?: continue
            if (effective.managedVersions.isEmpty()) continue

            var positiveMatches = 0
            var contradictions = 0

            for (tv in tomcatVersions) {
                val managed = effective.managedVersions["org.apache.tomcat.embed:tomcat-embed-core"]
                    ?: effective.managedVersions["org.apache.tomcat:tomcat-catalina"]
                if (managed != null) {
                    if (managed == tv) positiveMatches++ else contradictions++
                }
            }
            for ((ga, ver) in exactProvedCoords) {
                val managed = effective.managedVersions[ga]
                if (managed != null) {
                    if (managed == ver) positiveMatches++ else contradictions++
                }
            }

            if (positiveMatches > 0 && contradictions == 0) {
                matched.add(bomCoord to effective)
            }
        }
        return matched
    }

    internal fun parsePom(pomPath: Path): RawPom? {
        return try {
            val factory = DocumentBuilderFactory.newInstance().apply {
                isNamespaceAware = false
                setFeature(XMLConstants.FEATURE_SECURE_PROCESSING, true)
                try { setFeature("http://apache.org/xml/features/disallow-doctype-decl", true) } catch (_: Throwable) {}
                try { setFeature("http://xml.org/sax/features/external-general-entities", false) } catch (_: Throwable) {}
                try { setFeature("http://xml.org/sax/features/external-parameter-entities", false) } catch (_: Throwable) {}
            }
            val doc = Files.newInputStream(pomPath).use { factory.newDocumentBuilder().parse(it) }
            val root = doc.documentElement ?: return null

            val parentEl = firstChildElement(root, "parent")
            val parentCoord = if (parentEl != null) {
                val pg = childText(parentEl, "groupId")
                val pa = childText(parentEl, "artifactId")
                val pv = childText(parentEl, "version")
                if (pg != null && pa != null && pv != null) MavenCoord(pg, pa, pv) else null
            } else null

            val groupId = childText(root, "groupId") ?: parentCoord?.groupId
            val artifactId = childText(root, "artifactId")
            val version = childText(root, "version") ?: parentCoord?.version
            val coord = if (groupId != null && artifactId != null && version != null) {
                MavenCoord(groupId, artifactId, version)
            } else null

            val properties = LinkedHashMap<String, String>()
            firstChildElement(root, "properties")?.let { propsEl ->
                val children = propsEl.childNodes
                for (i in 0 until children.length) {
                    val n = children.item(i)
                    if (n.nodeType == Node.ELEMENT_NODE) {
                        val key = n.nodeName.trim()
                        val value = n.textContent?.trim() ?: ""
                        if (key.isNotEmpty()) properties[key] = value
                    }
                }
            }

            val managed = ArrayList<PomDependency>()
            firstChildElement(root, "dependencyManagement")?.let { dmEl ->
                firstChildElement(dmEl, "dependencies")?.let { depsEl ->
                    parseDependenciesNode(depsEl, managed)
                }
            }

            val deps = ArrayList<PomDependency>()
            firstChildElement(root, "dependencies")?.let { depsEl ->
                parseDependenciesNode(depsEl, deps)
            }

            RawPom(pomPath, coord, parentCoord, properties, managed, deps)
        } catch (_: Throwable) {
            null
        }
    }

    private fun parseDependenciesNode(depsEl: Element, out: MutableList<PomDependency>) {
        val children = depsEl.childNodes
        for (i in 0 until children.length) {
            val n = children.item(i)
            if (n.nodeType == Node.ELEMENT_NODE && n.nodeName == "dependency") {
                val el = n as Element
                val g = childText(el, "groupId") ?: continue
                val a = childText(el, "artifactId") ?: continue
                val v = childText(el, "version")
                val scope = childText(el, "scope") ?: "compile"
                val optional = childText(el, "optional")?.equals("true", ignoreCase = true) == true
                val type = childText(el, "type") ?: "jar"
                val classifier = childText(el, "classifier")
                val exclusions = HashSet<String>()
                firstChildElement(el, "exclusions")?.let { exs ->
                    val exChildren = exs.childNodes
                    for (j in 0 until exChildren.length) {
                        val en = exChildren.item(j)
                        if (en.nodeType == Node.ELEMENT_NODE && en.nodeName == "exclusion") {
                            val eel = en as Element
                            val eg = childText(eel, "groupId")
                            val ea = childText(eel, "artifactId")
                            if (eg != null && ea != null) exclusions.add("$eg:$ea")
                        }
                    }
                }
                out.add(PomDependency(g, a, v, scope, optional, type, classifier, exclusions))
            }
        }
    }

    internal fun resolveEffectivePom(
        pomPath: Path,
        coordHint: MavenCoord?,
        pomByCoord: Map<MavenCoord, Path>,
        rawCache: MutableMap<Path, RawPom> = HashMap(),
        effectiveCache: MutableMap<MavenCoord, EffectivePom> = HashMap(),
        visiting: MutableSet<Path> = HashSet()
    ): EffectivePom? {
        if (coordHint != null) effectiveCache[coordHint]?.let { return it }
        if (!visiting.add(pomPath)) return null
        try {
            val raw = rawCache.getOrPut(pomPath) { parsePom(pomPath) ?: return null }
            val selfCoord = raw.coord ?: coordHint

            val props = LinkedHashMap<String, String>()
            val managed = LinkedHashMap<String, String>()

            // 1. Inherit parent POM if available locally
            val parentEff = raw.parent?.let { pCoord ->
                pomByCoord[pCoord]?.let { pPath ->
                    resolveEffectivePom(pPath, pCoord, pomByCoord, rawCache, effectiveCache, visiting)
                }
            }
            if (parentEff != null) {
                props.putAll(parentEff.properties)
                managed.putAll(parentEff.managedVersions)
            }

            // 2. Own properties & built-in project properties
            props.putAll(raw.properties)
            if (selfCoord != null) {
                props["project.groupId"] = selfCoord.groupId
                props["project.artifactId"] = selfCoord.artifactId
                props["project.version"] = selfCoord.version
                props["pom.version"] = selfCoord.version
                props["version"] = selfCoord.version
            }
            if (raw.parent != null) {
                props["project.parent.groupId"] = raw.parent.groupId
                props["project.parent.artifactId"] = raw.parent.artifactId
                props["project.parent.version"] = raw.parent.version
            }

            // 3. Direct managed entries + imported BOMs
            for (dm in raw.managedEntries) {
                val g = interpolate(dm.groupId, props)
                val a = interpolate(dm.artifactId, props)
                val v = dm.version?.let { interpolate(it, props) } ?: continue
                if (dm.scope == "import" && dm.type == "pom") {
                    val bomCoord = MavenCoord(g, a, v)
                    val bomPath = pomByCoord[bomCoord]
                    if (bomPath != null) {
                        val imported = resolveEffectivePom(bomPath, bomCoord, pomByCoord, rawCache, effectiveCache, visiting)
                        if (imported != null) {
                            for ((k, mv) in imported.managedVersions) {
                                managed.putIfAbsent(k, mv)
                            }
                        }
                    }
                } else if (!v.contains("\${")) {
                    managed["$g:$a"] = v
                }
            }

            // 4. Interpolate direct dependencies
            val deps = raw.dependencies.map { d ->
                val g = interpolate(d.groupId, props)
                val a = interpolate(d.artifactId, props)
                val v = d.version?.let { interpolate(it, props) } ?: managed["$g:$a"]
                d.copy(groupId = g, artifactId = a, version = v)
            }

            val eff = EffectivePom(selfCoord, props, managed, deps)
            if (selfCoord != null) effectiveCache[selfCoord] = eff
            return eff
        } finally {
            visiting.remove(pomPath)
        }
    }

    internal fun interpolate(value: String, props: Map<String, String>): String {
        var cur = value
        repeat(8) {
            if (!cur.contains("\${")) return cur
            val next = Regex("\\$\\{([^}]+)\\}").replace(cur) { m ->
                props[m.groupValues[1]] ?: m.value
            }
            if (next == cur) return cur
            cur = next
        }
        return cur
    }

    private fun firstChildElement(parent: Element, tagName: String): Element? {
        val children = parent.childNodes
        for (i in 0 until children.length) {
            val n = children.item(i)
            if (n.nodeType == Node.ELEMENT_NODE && n.nodeName == tagName) return n as Element
        }
        return null
    }

    private fun childText(parent: Element, tagName: String): String? =
        firstChildElement(parent, tagName)?.textContent?.trim()?.takeIf { it.isNotEmpty() }

    private fun sha256(path: Path): String {
        val digest = MessageDigest.getInstance("SHA-256")
        Files.newInputStream(path).use { input ->
            val buf = ByteArray(65536)
            while (true) {
                val n = input.read(buf)
                if (n < 0) break
                digest.update(buf, 0, n)
            }
        }
        return java.util.HexFormat.of().formatHex(digest.digest())
    }

    fun formatReport(report: ResolutionReport): String = buildString {
        appendLine("====================================================")
        appendLine("  Auto-Classpath Verification Report")
        appendLine("====================================================")
        appendLine("Binary: ${report.binaryPath}")
        appendLine("Repository roots: ${report.repoRoots.joinToString(", ")}")
        appendLine("Scanned JARs: ${report.scannedJarCount}")
        appendLine("Level-1 anchored BOMs: ${if (report.matchedBomAnchors.isEmpty()) "(none)" else report.matchedBomAnchors.joinToString(", ")}")
        appendLine()

        appendLine("== Verified Runtime JARs (${report.resolvedArtifacts.size}) ==")
        if (report.resolvedArtifacts.isEmpty()) {
            appendLine("  (none)")
        } else {
            for (a in report.resolvedArtifacts) {
                val label = a.coord?.gav ?: a.path.fileName.toString()
                appendLine("  - $label  [${a.resolutionKind}: classes=${a.matchedBinaryClasses}/${a.classCount}, methods=${a.verifiedMethods}, lines=${a.verifiedLines}]")
            }
        }
        appendLine()

        if (report.ambiguousArtifacts.isNotEmpty()) {
            appendLine("== Ambiguous Artifacts (FAIL-CLOSED, skipped: ${report.ambiguousArtifacts.size}) ==")
            for (amb in report.ambiguousArtifacts) {
                appendLine("  - ${amb.key}: ${amb.candidates.joinToString(", ")} (${amb.reason})")
            }
            appendLine()
        }

        if (report.rejectedCandidates.isNotEmpty()) {
            appendLine("== Rejected Candidate JARs (bytecode conflicts: ${report.rejectedCandidates.size}) ==")
            for (rej in report.rejectedCandidates.take(15)) {
                val label = rej.coord ?: rej.path
                appendLine("  - $label: ${rej.conflictCount} conflict(s) across ${rej.matchedClasses} classes (e.g. ${rej.sampleConflicts.firstOrNull() ?: ""})")
            }
            if (report.rejectedCandidates.size > 15) {
                appendLine("  ... (+${report.rejectedCandidates.size - 15} more rejected candidates)")
            }
            appendLine()
        }

        appendLine("== Remaining Unresolved Packages (treated as user/application code: ${report.unresolvedPackages.size}) ==")
        for (u in report.unresolvedPackages.take(20)) {
            appendLine("  - ${u.packagePrefix}: ${u.classCount} classes, ${u.methodCount} methods")
        }
    }

    fun writeJson(report: ResolutionReport, outputDir: Path): Path {
        Files.createDirectories(outputDir)
        val outFile = outputDir.resolve("auto-classpath-report.json")
        val payload = linkedMapOf(
            "binaryPath" to report.binaryPath,
            "repoRoots" to report.repoRoots,
            "scannedJarCount" to report.scannedJarCount,
            "matchedBomAnchors" to report.matchedBomAnchors,
            "resolvedArtifacts" to report.resolvedArtifacts.map { a ->
                linkedMapOf(
                    "path" to a.path.toString(),
                    "groupId" to a.coord?.groupId,
                    "artifactId" to a.coord?.artifactId,
                    "version" to a.coord?.version,
                    "sha256" to a.sha256,
                    "classCount" to a.classCount,
                    "resolutionKind" to a.resolutionKind,
                    "matchedBinaryClasses" to a.matchedBinaryClasses,
                    "verifiedMethods" to a.verifiedMethods,
                    "verifiedLines" to a.verifiedLines,
                    "bomAnchored" to a.bomAnchored
                )
            },
            "ambiguousArtifacts" to report.ambiguousArtifacts.map { amb ->
                linkedMapOf(
                    "key" to amb.key,
                    "candidates" to amb.candidates,
                    "reason" to amb.reason
                )
            },
            "rejectedCandidates" to report.rejectedCandidates.map { rej ->
                linkedMapOf(
                    "path" to rej.path,
                    "coord" to rej.coord,
                    "matchedClasses" to rej.matchedClasses,
                    "conflictCount" to rej.conflictCount,
                    "sampleConflicts" to rej.sampleConflicts
                )
            },
            "unresolvedPackages" to report.unresolvedPackages.map { u ->
                linkedMapOf(
                    "packagePrefix" to u.packagePrefix,
                    "classCount" to u.classCount,
                    "methodCount" to u.methodCount,
                    "sampleClasses" to u.sampleClasses
                )
            }
        )
        Files.writeString(outFile, JSONUtils.toJson(payload))
        return outFile
    }
}
