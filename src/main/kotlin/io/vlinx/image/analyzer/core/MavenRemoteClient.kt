package io.vlinx.image.analyzer.core

import io.vlinx.image.analyzer.ClassFilters
import io.vlinx.logging.Logger
import org.w3c.dom.Node
import java.io.ByteArrayInputStream
import java.net.URI
import java.net.URLEncoder
import java.net.http.HttpClient
import java.net.http.HttpRequest
import java.net.http.HttpResponse
import java.nio.charset.StandardCharsets
import java.nio.file.Files
import java.nio.file.Path
import java.nio.file.StandardCopyOption
import java.time.Duration
import javax.xml.XMLConstants
import javax.xml.parsers.DocumentBuilderFactory

/**
 * Opt-in remote Maven repository client (`--maven-remote`) for `--auto-classpath`.
 *
 * Strictly acts ONLY as a candidate fetcher into a local Maven-layout cache directory
 * (`--maven-cache-dir`, defaulting to `~/.nia/maven-cache`). Remote search results and
 * POM/BOM metadata are NEVER trusted directly — every downloaded JAR must independently
 * pass `DependencyResolver.verifyJar(...)` with 0 bytecode conflicts before being used.
 */
internal class MavenRemoteClient(
    val repoBaseUrl: String = DEFAULT_REPO_BASE_URL,
    val searchBaseUrl: String = DEFAULT_SEARCH_BASE_URL,
    private val connectTimeout: Duration = Duration.ofSeconds(10),
    private val requestTimeout: Duration = Duration.ofSeconds(30)
) {
    companion object {
        const val DEFAULT_REPO_BASE_URL = "https://repo1.maven.org/maven2"
        const val DEFAULT_SEARCH_BASE_URL = "https://search.maven.org/solrsearch/select"

        fun defaultCacheDir(): Path {
            val home = System.getProperty("user.home")?.takeIf { it.isNotBlank() } ?: "."
            return Path.of(home, ".nia", "maven-cache")
        }

        internal fun parseMetadataVersions(xmlBytes: ByteArray): List<String> = try {
            val factory = DocumentBuilderFactory.newInstance().apply {
                isNamespaceAware = false
                setFeature(XMLConstants.FEATURE_SECURE_PROCESSING, true)
                try { setFeature("http://apache.org/xml/features/disallow-doctype-decl", true) } catch (_: Throwable) {}
                try { setFeature("http://xml.org/sax/features/external-general-entities", false) } catch (_: Throwable) {}
                try { setFeature("http://xml.org/sax/features/external-parameter-entities", false) } catch (_: Throwable) {}
            }
            val doc = factory.newDocumentBuilder().parse(ByteArrayInputStream(xmlBytes))
            val nodes = doc.getElementsByTagName("version")
            val out = ArrayList<String>(nodes.length)
            for (i in 0 until nodes.length) {
                val n = nodes.item(i)
                if (n.nodeType == Node.ELEMENT_NODE) {
                    n.textContent?.trim()?.takeIf { it.isNotEmpty() }?.let(out::add)
                }
            }
            out
        } catch (_: Throwable) {
            emptyList()
        }

        internal fun parseSolrDocs(json: String): List<DependencyResolver.MavenCoord> {
            val docsStart = json.indexOf("\"docs\"")
            if (docsStart < 0) return emptyList()
            val arrStart = json.indexOf('[', docsStart)
            if (arrStart < 0) return emptyList()
            val out = ArrayList<DependencyResolver.MavenCoord>()
            var i = arrStart + 1
            var depth = 0
            var inStr = false
            var escape = false
            var objStart = -1
            while (i < json.length) {
                val ch = json[i]
                if (inStr) {
                    if (escape) {
                        escape = false
                    } else if (ch == '\\') {
                        escape = true
                    } else if (ch == '"') {
                        inStr = false
                    }
                } else {
                    when (ch) {
                        '"' -> inStr = true
                        '{' -> {
                            if (depth == 0) objStart = i
                            depth++
                        }
                        '}' -> {
                            depth--
                            if (depth == 0 && objStart >= 0) {
                                val obj = json.substring(objStart, i + 1)
                                val g = extractJsonStringField(obj, "g")
                                val a = extractJsonStringField(obj, "a")
                                val v = extractJsonStringField(obj, "v")
                                    ?: extractJsonStringField(obj, "latestVersion")
                                if (g != null && a != null && v != null) {
                                    out.add(DependencyResolver.MavenCoord(g, a, v))
                                }
                                objStart = -1
                            }
                        }
                        ']' -> if (depth == 0) break
                    }
                }
                i++
            }
            return out
        }

        private fun extractJsonStringField(obj: String, key: String): String? {
            val pattern = Regex("\"${Regex.escape(key)}\"\\s*:\\s*\"((?:[^\"\\\\]|\\\\.)*)\"")
            val match = pattern.find(obj) ?: return null
            return match.groupValues[1].replace("\\\"", "\"").replace("\\\\", "\\").trim().takeIf { it.isNotEmpty() }
        }

        internal fun compareVersions(a: String, b: String): Int {
            val pa = a.split('.', '-', '_')
            val pb = b.split('.', '-', '_')
            val len = maxOf(pa.size, pb.size)
            for (i in 0 until len) {
                val sa = pa.getOrNull(i) ?: "0"
                val sb = pb.getOrNull(i) ?: "0"
                val na = sa.toLongOrNull()
                val nb = sb.toLongOrNull()
                val cmp = if (na != null && nb != null) na.compareTo(nb) else sa.compareTo(sb)
                if (cmp != 0) return cmp
            }
            return 0
        }

        internal fun isStableNumericRelease(v: String): Boolean =
            Regex("^\\d+(\\.\\d+)+$").matches(v)
    }

    data class FetchSummary(
        val fetchedBoms: List<String>,
        val fetchedJars: List<String>,
        val searchQueries: Int
    )

    private val httpClient: HttpClient = HttpClient.newBuilder()
        .connectTimeout(connectTimeout)
        .followRedirects(HttpClient.Redirect.NORMAL)
        .build()

    fun fetchCandidates(
        inference: DependencyInference.Report,
        fingerprint: DependencyInference.BinaryFingerprint,
        alreadyCoveredClasses: Set<String>,
        localBomManaged: Map<String, String>,
        cacheDir: Path,
        excludedClassFilters: List<String> = emptyList(),
        maxSearchQueries: Int = 50
    ): FetchSummary {
        Files.createDirectories(cacheDir)
        val fetchedBoms = ArrayList<String>()
        val fetchedJars = ArrayList<String>()
        val bomManaged = LinkedHashMap<String, String>(localBomManaged)
        val pomByCoord = LinkedHashMap<DependencyResolver.MavenCoord, Path>()
        val rawPomCache = HashMap<Path, DependencyResolver.RawPom>()
        val effPomCache = HashMap<DependencyResolver.MavenCoord, DependencyResolver.EffectivePom>()

        // Index any POMs already present in cacheDir
        indexLocalPoms(cacheDir, pomByCoord)

        // Step R1: Remote Spring Boot BOM discovery anchored by Level-1 binary proof (e.g. Tomcat version)
        val hasSpringBoot = fingerprint.classes.keys.any { it.startsWith("org.springframework.boot.") }
        val tomcatVer = inference.provedArtifacts
            .firstOrNull { it.evidenceKind == "server-info.properties" && it.title?.contains("Tomcat", ignoreCase = true) == true && !it.version.isNullOrBlank() }
            ?.version

        if (hasSpringBoot && bomManaged.isEmpty() && tomcatVer != null) {
            Logger.INFO("Auto-classpath (remote): searching Maven Central for Spring Boot BOM matching Tomcat $tomcatVer")
            val bomCoord = findSpringBootBomForTomcat(tomcatVer, cacheDir, pomByCoord)
            if (bomCoord != null) {
                Logger.INFO("Auto-classpath (remote): anchored remote BOM ${bomCoord.gav}")
                fetchedBoms.add(bomCoord.gav)
                val bomPom = pomByCoord[bomCoord]
                if (bomPom != null) {
                    // Fetch imported BOMs whose groupId prefix appears in the binary's unresolved classes
                    val rawBom = DependencyResolver.parsePom(bomPom)
                    if (rawBom != null) {
                        val unresolvedPrefixes = fingerprint.classes.keys
                            .filter { it !in alreadyCoveredClasses }
                            .map { it.substringBeforeLast('.', "") }
                            .toSet()
                        val props = LinkedHashMap(rawBom.properties)
                        props["project.version"] = bomCoord.version
                        for (dm in rawBom.managedEntries) {
                            if (dm.scope == "import" && dm.type == "pom") {
                                val g = DependencyResolver.interpolate(dm.groupId, props)
                                val a = DependencyResolver.interpolate(dm.artifactId, props)
                                val v = dm.version?.let { DependencyResolver.interpolate(it, props) } ?: continue
                                if (v.contains("\${")) continue
                                val gRoot = g.split('.').take(2).joinToString(".")
                                val relevant = unresolvedPrefixes.any { it.startsWith("$gRoot.") || it == gRoot } ||
                                    a in setOf("spring-framework-bom", "jackson-bom", "micrometer-bom", "netty-bom")
                                if (relevant) {
                                    downloadPomWithParents(DependencyResolver.MavenCoord(g, a, v), cacheDir, pomByCoord)
                                }
                            }
                        }
                    }
                    val eff = DependencyResolver.resolveEffectivePom(bomPom, bomCoord, pomByCoord, rawPomCache, effPomCache, HashSet())
                    if (eff != null) {
                        for ((ga, ver) in eff.managedVersions) bomManaged.putIfAbsent(ga, ver)
                    }
                }
            }
        }

        // Also download POMs/JARs directly proved by Level 1 pom.properties or netty-versions.properties
        val covered = HashSet<String>(alreadyCoveredClasses)
        val verifiedCoords = LinkedHashSet<DependencyResolver.MavenCoord>()
        val triedCoords = HashSet<DependencyResolver.MavenCoord>()
        val mainPkg = fingerprint.mainClassOwner?.substringBeforeLast('.', "")?.takeIf { it.isNotBlank() }

        for (proved in inference.provedArtifacts) {
            val g = proved.groupId ?: continue
            val a = proved.artifactId ?: continue
            val v = proved.version ?: continue
            val coord = DependencyResolver.MavenCoord(g, a, v)
            if (tryFetchAndVerify(coord, fingerprint, cacheDir, pomByCoord, covered, verifiedCoords, triedCoords, fetchedJars, excludedClassFilters)) {
                fetchTransitivePomsAndJars(coord, bomManaged, fingerprint, cacheDir, pomByCoord, rawPomCache, effPomCache, covered, verifiedCoords, triedCoords, fetchedJars, excludedClassFilters)
            }
        }

        // Step R2: Iteratively resolve uncovered non-application packages via Maven Central class search
        val attemptedPackages = HashSet<String>()
        var queries = 0
        while (queries < maxSearchQueries) {
            val uncoveredByPkg = fingerprint.classes.values
                .filter { fp ->
                    fp.className !in covered &&
                        (mainPkg == null || (fp.className != fingerprint.mainClassOwner && !fp.className.startsWith("$mainPkg."))) &&
                        (excludedClassFilters.isEmpty() || !ClassFilters.matchesAny(fp.className, excludedClassFilters))
                }
                .groupBy { it.className.substringBeforeLast('.', "") }
                .filterKeys { it.isNotBlank() && it !in attemptedPackages }

            if (uncoveredByPkg.isEmpty()) break

            // Prioritize packages with the most observed methods/classes
            val (pkg, fps) = uncoveredByPkg.entries.maxWith(
                compareBy<Map.Entry<String, List<DependencyInference.ClassFingerprint>>> { e ->
                    e.value.sumOf { it.methodNames.size }
                }.thenBy { it.value.size }.thenByDescending { it.key }
            )
            attemptedPackages.add(pkg)

            // Pick best representative top-level class in this package
            val rep = fps.sortedWith(
                compareByDescending<DependencyInference.ClassFingerprint> { '$' !in it.className }
                    .thenByDescending { it.methodLines.values.sumOf { l -> l.size } }
                    .thenByDescending { it.methodNames.size }
                    .thenBy { it.className }
            ).first()

            queries++
            val searchHits = searchByClassName(rep.className, bomManaged)
            if (searchHits.isEmpty()) continue

            // Rank distinct (g, a) candidates: BOM-managed first, then groupId matching package prefix
            val pkgRoot2 = pkg.split('.').take(2).joinToString(".")
            val rankedGas = searchHits
                .groupBy { it.ga }
                .entries
                .sortedWith(
                    compareByDescending<Map.Entry<String, List<DependencyResolver.MavenCoord>>> { it.key in bomManaged }
                        .thenByDescending { it.value.first().groupId.startsWith(pkgRoot2) || pkg.startsWith(it.value.first().groupId) }
                        .thenBy { it.key }
                )
                .take(8)

            var resolvedAny = false
            for ((ga, hits) in rankedGas) {
                val g = hits.first().groupId
                val a = hits.first().artifactId
                val versionsToTry = LinkedHashSet<String>()
                bomManaged[ga]?.let(versionsToTry::add)
                if (versionsToTry.isEmpty()) {
                    for (h in hits.take(2)) versionsToTry.add(h.version)
                }

                for (ver in versionsToTry) {
                    val coord = DependencyResolver.MavenCoord(g, a, ver)
                    if (tryFetchAndVerify(coord, fingerprint, cacheDir, pomByCoord, covered, verifiedCoords, triedCoords, fetchedJars, excludedClassFilters)) {
                        fetchTransitivePomsAndJars(coord, bomManaged, fingerprint, cacheDir, pomByCoord, rawPomCache, effPomCache, covered, verifiedCoords, triedCoords, fetchedJars, excludedClassFilters)
                        resolvedAny = true
                        break
                    }
                }
                if (resolvedAny) break
            }
        }

        Logger.INFO("Auto-classpath (remote): performed $queries search query/queries, fetched ${fetchedBoms.size} BOM(s) and ${fetchedJars.size} verified JAR(s)")
        return FetchSummary(fetchedBoms, fetchedJars, queries)
    }

    private fun tryFetchAndVerify(
        coord: DependencyResolver.MavenCoord,
        fingerprint: DependencyInference.BinaryFingerprint,
        cacheDir: Path,
        pomByCoord: MutableMap<DependencyResolver.MavenCoord, Path>,
        covered: MutableSet<String>,
        verifiedCoords: MutableSet<DependencyResolver.MavenCoord>,
        triedCoords: MutableSet<DependencyResolver.MavenCoord>,
        fetchedJars: MutableList<String>,
        excludedClassFilters: List<String>
    ): Boolean {
        if (!triedCoords.add(coord)) return coord in verifiedCoords
        downloadPomWithParents(coord, cacheDir, pomByCoord)
        val jarPath = downloadArtifactFile(coord, "jar", cacheDir) ?: return false
        val classes = DependencyResolver.scanJarClasses(jarPath) ?: return false
        if (classes.isEmpty()) return false
        if (fingerprint.mainClassOwner != null && fingerprint.mainClassOwner in classes) return false
        if (excludedClassFilters.isNotEmpty() && classes.any { ClassFilters.matchesAny(it, excludedClassFilters) }) return false

        val overlapsBinary = classes.any { it in fingerprint.classes }
        if (overlapsBinary) {
            val vr = DependencyResolver.verifyJar(jarPath, coord, classes, fingerprint)
            if (!vr.passed) {
                Logger.INFO("Auto-classpath (remote): rejected ${coord.gav} (${vr.conflicts.size} conflict(s))")
                return false
            }
            Logger.INFO("Auto-classpath (remote): verified ${coord.gav} (classes=${vr.matchedClasses}, methods=${vr.verifiedMethods}, lines=${vr.verifiedLines})")
        }
        covered.addAll(classes)
        verifiedCoords.add(coord)
        fetchedJars.add(coord.gav)
        return true
    }

    private fun fetchTransitivePomsAndJars(
        rootCoord: DependencyResolver.MavenCoord,
        bomManaged: Map<String, String>,
        fingerprint: DependencyInference.BinaryFingerprint,
        cacheDir: Path,
        pomByCoord: MutableMap<DependencyResolver.MavenCoord, Path>,
        rawPomCache: MutableMap<Path, DependencyResolver.RawPom>,
        effPomCache: MutableMap<DependencyResolver.MavenCoord, DependencyResolver.EffectivePom>,
        covered: MutableSet<String>,
        verifiedCoords: MutableSet<DependencyResolver.MavenCoord>,
        triedCoords: MutableSet<DependencyResolver.MavenCoord>,
        fetchedJars: MutableList<String>,
        excludedClassFilters: List<String>
    ) {
        val queue = ArrayDeque<DependencyResolver.MavenCoord>()
        val expanded = HashSet<DependencyResolver.MavenCoord>()
        queue.add(rootCoord)
        while (queue.isNotEmpty()) {
            val cur = queue.removeFirst()
            if (!expanded.add(cur)) continue
            val pomPath = pomByCoord[cur] ?: downloadPomWithParents(cur, cacheDir, pomByCoord) ?: continue
            val eff = DependencyResolver.resolveEffectivePom(pomPath, cur, pomByCoord, rawPomCache, effPomCache, HashSet()) ?: continue
            for (dep in eff.dependencies) {
                if (dep.optional) continue
                if (dep.scope !in setOf("compile", "runtime", "")) continue
                if (dep.type !in setOf("jar", "")) continue
                if (!dep.classifier.isNullOrBlank()) continue
                val depVer = dep.version ?: eff.managedVersions[dep.ga] ?: bomManaged[dep.ga] ?: continue
                if (depVer.contains("\${")) continue
                val depCoord = DependencyResolver.MavenCoord(dep.groupId, dep.artifactId, depVer)
                if (depCoord in triedCoords) continue
                if (tryFetchAndVerify(depCoord, fingerprint, cacheDir, pomByCoord, covered, verifiedCoords, triedCoords, fetchedJars, excludedClassFilters)) {
                    queue.add(depCoord)
                }
            }
        }
    }

    internal fun findSpringBootBomForTomcat(
        targetTomcatVersion: String,
        cacheDir: Path,
        pomByCoord: MutableMap<DependencyResolver.MavenCoord, Path>
    ): DependencyResolver.MavenCoord? {
        val metaBytes = httpGetBytes("$repoBaseUrl/org/springframework/boot/spring-boot-dependencies/maven-metadata.xml")
            ?: return null
        val versions = parseMetadataVersions(metaBytes)
            .filter(::isStableNumericRelease)
            .distinct()
            .sortedWith(::compareVersions)
        if (versions.isEmpty()) return null

        fun tomcatInBom(ver: String): String? {
            val coord = DependencyResolver.MavenCoord("org.springframework.boot", "spring-boot-dependencies", ver)
            val pom = downloadPomWithParents(coord, cacheDir, pomByCoord) ?: return null
            val raw = DependencyResolver.parsePom(pom) ?: return null
            return raw.properties["tomcat.version"]
        }

        // Group by major.minor, newest minor first; binary-search within the matching minor branch
        val byMinor = versions.groupBy { v -> v.split('.').take(2).joinToString(".") }
        val minorsDesc = byMinor.keys.sortedWith { a, b -> compareVersions(b, a) }

        for (minor in minorsDesc) {
            val patches = byMinor[minor] ?: continue
            val latestVer = patches.last()
            val latestTomcat = tomcatInBom(latestVer) ?: continue
            val cmpLatest = compareVersions(latestTomcat, targetTomcatVersion)
            if (cmpLatest == 0) {
                return DependencyResolver.MavenCoord("org.springframework.boot", "spring-boot-dependencies", latestVer)
            }
            if (cmpLatest < 0) continue

            // latestTomcat > targetTomcatVersion: check earliest patch in this minor
            val earliestVer = patches.first()
            val earliestTomcat = if (earliestVer == latestVer) latestTomcat else tomcatInBom(earliestVer) ?: continue
            val cmpEarliest = compareVersions(earliestTomcat, targetTomcatVersion)
            if (cmpEarliest == 0) {
                return DependencyResolver.MavenCoord("org.springframework.boot", "spring-boot-dependencies", earliestVer)
            }
            if (cmpEarliest > 0) continue

            // Binary search within patches [0..patches.lastIndex]
            var lo = 0
            var hi = patches.lastIndex
            while (lo <= hi) {
                val mid = (lo + hi) ushr 1
                val midVer = patches[mid]
                val midTomcat = tomcatInBom(midVer) ?: break
                val cmp = compareVersions(midTomcat, targetTomcatVersion)
                when {
                    cmp == 0 -> return DependencyResolver.MavenCoord("org.springframework.boot", "spring-boot-dependencies", midVer)
                    cmp < 0 -> lo = mid + 1
                    else -> hi = mid - 1
                }
            }
        }
        return null
    }

    internal fun searchByClassName(className: String, bomManaged: Map<String, String> = emptyMap()): List<DependencyResolver.MavenCoord> {
        val out = LinkedHashSet<DependencyResolver.MavenCoord>()
        val encodedFc = URLEncoder.encode("fc:$className", StandardCharsets.UTF_8)
        val pkg = className.substringBeforeLast('.', "")
        val pkgParts = pkg.split('.').filter { it.isNotBlank() }

        // 1. If an anchored BOM is active, search within matching BOM groupIds (most specific first)
        if (bomManaged.isNotEmpty() && pkgParts.size >= 2) {
            val gPrefix2 = pkgParts.take(2).joinToString(".")
            val gPrefix3 = if (pkgParts.size >= 3) pkgParts.take(3).joinToString(".") else gPrefix2
            val bomGroups = bomManaged.keys.map { it.substringBefore(':') }.distinct()
            val matchingGroups = bomGroups
                .filter { g -> g == gPrefix2 || g.startsWith("$gPrefix2.") || pkg.startsWith("$g.") || pkg == g }
                .sortedWith(
                    compareByDescending<String> { it.startsWith(gPrefix3) || gPrefix3.startsWith(it) }
                        .thenByDescending { it.length }
                        .thenBy { it }
                )
                .take(8)
            // Query top specific BOM groups individually first so high-version-count unmanaged sibling artifacts
            // (e.g. org.apache.tomcat:tomcat-websocket) cannot crowd out BOM-managed artifacts (org.apache.tomcat.embed).
            for (g in matchingGroups.take(4)) {
                val q = URLEncoder.encode("fc:$className AND g:$g", StandardCharsets.UTF_8)
                httpGetString("$searchBaseUrl?q=$q&rows=30&wt=json")?.let { body ->
                    val docs = parseSolrDocs(body)
                    out.addAll(docs)
                }
                if (out.any { it.ga in bomManaged }) break
            }
            if (out.none { it.ga in bomManaged } && matchingGroups.size > 4) {
                val groupClause = matchingGroups.drop(4).joinToString(" OR ") { "g:$it" }
                val bomQ = URLEncoder.encode("fc:$className AND ($groupClause)", StandardCharsets.UTF_8)
                httpGetString("$searchBaseUrl?q=$bomQ&rows=40&wt=json")?.let { body ->
                    out.addAll(parseSolrDocs(body))
                }
            }
        }

        // 2. Fallback: package-prefix scoped search
        if (out.isEmpty() && pkgParts.size >= 2) {
            val gPrefix = pkgParts.take(2).joinToString(".")
            val scopedQ = URLEncoder.encode("fc:$className AND g:$gPrefix*", StandardCharsets.UTF_8)
            httpGetString("$searchBaseUrl?q=$scopedQ&rows=40&wt=json")?.let { body ->
                out.addAll(parseSolrDocs(body))
            }
        }
        // 3. Final fallback: unscoped full class name search
        if (out.isEmpty()) {
            httpGetString("$searchBaseUrl?q=$encodedFc&rows=40&wt=json")?.let { body ->
                out.addAll(parseSolrDocs(body))
            }
        }
        return out.toList()
    }

    internal fun downloadPomWithParents(
        coord: DependencyResolver.MavenCoord,
        cacheDir: Path,
        pomByCoord: MutableMap<DependencyResolver.MavenCoord, Path>,
        depth: Int = 0
    ): Path? {
        if (depth > 8) return null
        val path = downloadArtifactFile(coord, "pom", cacheDir) ?: return null
        pomByCoord[coord] = path
        val raw = DependencyResolver.parsePom(path)
        if (raw?.parent != null && raw.parent !in pomByCoord) {
            downloadPomWithParents(raw.parent, cacheDir, pomByCoord, depth + 1)
        }
        return path
    }

    internal fun downloadArtifactFile(
        coord: DependencyResolver.MavenCoord,
        ext: String,
        cacheDir: Path
    ): Path? {
        val relPath = "${coord.groupId.replace('.', '/')}/${coord.artifactId}/${coord.version}/${coord.artifactId}-${coord.version}.$ext"
        val dest = cacheDir.resolve(relPath)
        if (Files.isRegularFile(dest) && Files.size(dest) > 0) return dest
        val url = "${repoBaseUrl.trimEnd('/')}/$relPath"
        val bytes = httpGetBytes(url) ?: return null
        Files.createDirectories(dest.parent)
        val tmp = dest.resolveSibling(dest.fileName.toString() + ".part")
        Files.write(tmp, bytes)
        Files.move(tmp, dest, StandardCopyOption.REPLACE_EXISTING)
        return dest
    }

    private fun indexLocalPoms(cacheDir: Path, pomByCoord: MutableMap<DependencyResolver.MavenCoord, Path>) {
        if (!Files.isDirectory(cacheDir)) return
        val realCache = cacheDir.toRealPath()
        try {
            Files.walk(realCache).use { stream ->
                stream.forEach { p ->
                    if (Files.isRegularFile(p) && p.fileName.toString().endsWith(".pom")) {
                        DependencyResolver.inferCoordFromPath(p, listOf(realCache))?.let { coord ->
                            pomByCoord.putIfAbsent(coord, p)
                        }
                    }
                }
            }
        } catch (_: Throwable) {
        }
    }

    private fun httpGetString(url: String): String? =
        httpGetBytes(url)?.toString(StandardCharsets.UTF_8)

    private fun httpGetBytes(url: String): ByteArray? = try {
        val req = HttpRequest.newBuilder(URI.create(url))
            .timeout(requestTimeout)
            .header("User-Agent", "native-image-analyzer/0.0.3")
            .GET()
            .build()
        val resp = httpClient.send(req, HttpResponse.BodyHandlers.ofByteArray())
        if (resp.statusCode() == 200) resp.body() else null
    } catch (_: Throwable) {
        null
    }
}
