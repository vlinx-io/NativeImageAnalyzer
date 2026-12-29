package io.vlinx.image.analyzer.core

import io.vlinx.configutils.JSONUtils
import io.vlinx.logging.Logger
import java.nio.charset.StandardCharsets
import java.nio.file.Files
import java.nio.file.Path
import java.nio.file.StandardCopyOption
import java.nio.file.attribute.PosixFilePermissions

/**
 * Exports decompiled sources, filtered image-heap resources, and strictly verified
 * runtime dependencies into a turnkey Maven project with an executable `run-aot.sh`.
 *
 * Strictly follows zero-fabrication rules: `pom.xml` and `run-aot.sh` only reference
 * verified artifacts from [DependencyResolver.ResolutionReport] and never invent a
 * parent POM or unverified dependency versions.
 */
internal object MavenProjectExporter {

    data class ExportResult(
        val projectDir: Path,
        val javaFileCount: Int,
        val resourceFileCount: Int,
        val dependencyCount: Int,
        val pomPath: Path,
        val runScriptPath: Path,
        val winRunScriptPath: Path = runScriptPath.resolveSibling("run-aot.bat")
    )

    fun export(
        sourceOutDir: Path,
        projectDir: Path,
        resolutionReport: DependencyResolver.ResolutionReport?,
        mainClass: String?,
        isSpringBoot: Boolean
    ): ExportResult {
        val sourceRoot = sourceOutDir.toAbsolutePath().normalize()
        val projectRoot = projectDir.toAbsolutePath().normalize()
        val javaTargetDir = projectRoot.resolve("src/main/java")
        val resourcesTargetDir = projectRoot.resolve("src/main/resources")

        Files.createDirectories(javaTargetDir)
        Files.createDirectories(resourcesTargetDir)

        val javaFileCount = copyJavaSources(sourceRoot, javaTargetDir, projectRoot)
        val resourceFileCount = copyManifestResources(sourceRoot.resolve("resources"), resourcesTargetDir)

        val artifacts = resolutionReport?.resolvedArtifacts.orEmpty()
        val pomPath = projectRoot.resolve("pom.xml")
        val dependencyCount = writePomXml(
            pomPath = pomPath,
            projectDir = projectRoot,
            artifacts = artifacts,
            matchedBomAnchors = resolutionReport?.matchedBomAnchors.orEmpty(),
            mainClass = mainClass,
            isSpringBoot = isSpringBoot
        )

        val runScriptPath = projectRoot.resolve("run-aot.sh")
        writeRunScript(
            runScriptPath = runScriptPath,
            artifacts = artifacts,
            mainClass = mainClass,
            isSpringBoot = isSpringBoot
        )

        val winRunScriptPath = projectRoot.resolve("run-aot.bat")
        writeWinRunScript(
            winRunScriptPath = winRunScriptPath,
            artifacts = artifacts,
            mainClass = mainClass,
            isSpringBoot = isSpringBoot
        )

        Logger.INFO(
            "Exported Maven project to $projectRoot " +
                "(java=$javaFileCount, resources=$resourceFileCount, dependencies=$dependencyCount)"
        )

        return ExportResult(
            projectDir = projectRoot,
            javaFileCount = javaFileCount,
            resourceFileCount = resourceFileCount,
            dependencyCount = dependencyCount,
            pomPath = pomPath,
            runScriptPath = runScriptPath,
            winRunScriptPath = winRunScriptPath
        )
    }

    internal fun shouldExportResource(name: String, fromJar: Boolean): Boolean {
        if (!ImageResources.safeName(name)) return false
        if (name.endsWith(".class")) return false
        if (name == "META-INF/MANIFEST.MF") return false
        if (name.startsWith("META-INF/services/")) return false
        if (name.startsWith("META-INF/native-image/")) return false
        if (name.startsWith("META-INF/spring/")) return false
        if (!fromJar) return true
        return name.startsWith("META-INF/resources/webjars/") ||
            name.startsWith("META-INF/maven/org.webjars")
    }

    private fun copyJavaSources(sourceRoot: Path, javaTargetDir: Path, projectRoot: Path): Int {
        if (!Files.isDirectory(sourceRoot)) return 0
        val excludedResourcesDir = sourceRoot.resolve("resources")
            .takeIf { Files.isRegularFile(it.resolve("manifest.json")) }
        val excludeProjectSubtree = projectRoot != sourceRoot && projectRoot.startsWith(sourceRoot)

        val javaFiles = ArrayList<Path>()
        Files.walk(sourceRoot).use { stream ->
            stream.forEach { path ->
                if (!Files.isRegularFile(path)) return@forEach
                val normalized = path.toAbsolutePath().normalize()
                if (excludeProjectSubtree && normalized.startsWith(projectRoot)) return@forEach
                if (excludedResourcesDir != null && normalized.startsWith(excludedResourcesDir)) return@forEach
                val fileName = normalized.fileName?.toString() ?: return@forEach
                if (fileName.endsWith(".java")) {
                    javaFiles.add(normalized)
                }
            }
        }
        javaFiles.sort()

        var copied = 0
        for (src in javaFiles) {
            val rel = sourceRoot.relativize(src)
            val dst = javaTargetDir.resolve(rel).normalize()
            if (!dst.startsWith(javaTargetDir)) continue
            dst.parent?.let { Files.createDirectories(it) }
            Files.copy(src, dst, StandardCopyOption.REPLACE_EXISTING)
            copied++
        }
        return copied
    }

    private fun copyManifestResources(resourcesRoot: Path, resourcesTargetDir: Path): Int {
        val manifestPath = resourcesRoot.resolve("manifest.json")
        if (!Files.isRegularFile(manifestPath)) return 0

        val normalizedResourcesRoot = resourcesRoot.toAbsolutePath().normalize()
        val normalizedTargetRoot = resourcesTargetDir.toAbsolutePath().normalize()

        val manifestJson = Files.readString(manifestPath, StandardCharsets.UTF_8)
        val parsed = try {
            JSONUtils.jsonToMap(manifestJson)
        } catch (t: Throwable) {
            Logger.WARN("Failed to parse resource manifest $manifestPath: ${t.message}")
            return 0
        } ?: return 0

        val records = parsed["records"] as? List<*> ?: return 0
        val copiedNames = LinkedHashSet<String>()

        for (rawRecord in records) {
            val rec = rawRecord as? Map<*, *> ?: continue
            if (rec["kind"] != "file") continue
            if (rec["classpathSafe"] != true) continue
            if (rec["moduleObject"] != null) continue

            val name = rec["name"] as? String ?: continue
            val fromJar = rec["fromJar"] as? Boolean ?: false
            if (!shouldExportResource(name, fromJar)) continue

            val dataEntries = rec["data"] as? List<*> ?: continue
            val sourceFile = dataEntries
                .mapNotNull { it as? Map<*, *> }
                .sortedBy { (it["provider"] as? Number)?.toInt() ?: Int.MAX_VALUE }
                .mapNotNull { entry ->
                    val relPath = entry["path"] as? String ?: return@mapNotNull null
                    val candidate = normalizedResourcesRoot.resolve(relPath).normalize()
                    if (candidate.startsWith(normalizedResourcesRoot) && Files.isRegularFile(candidate)) {
                        candidate
                    } else {
                        null
                    }
                }
                .firstOrNull() ?: continue

            val target = normalizedTargetRoot.resolve(name).normalize()
            if (!target.startsWith(normalizedTargetRoot)) continue
            target.parent?.let { Files.createDirectories(it) }
            Files.copy(sourceFile, target, StandardCopyOption.REPLACE_EXISTING)
            copiedNames.add(name)
        }

        return copiedNames.size
    }

    private fun writePomXml(
        pomPath: Path,
        projectDir: Path,
        artifacts: List<DependencyResolver.ResolvedArtifact>,
        matchedBomAnchors: List<String>,
        mainClass: String?,
        isSpringBoot: Boolean
    ): Int {
        val groupId = deriveGroupId(mainClass)
        val artifactId = deriveArtifactId(projectDir, mainClass)

        val seenCoords = LinkedHashSet<String>()
        val seenLocalPaths = LinkedHashSet<Path>()
        val usedLocalArtifactIds = HashSet<String>()
        var dependencyCount = 0

        val dependenciesXml = buildString {
            for (artifact in artifacts) {
                val coord = artifact.coord
                if (coord != null) {
                    if (!seenCoords.add(coord.gav)) continue
                    dependencyCount++
                    appendLine("        <dependency>")
                    appendLine("            <groupId>${xmlEscape(coord.groupId)}</groupId>")
                    appendLine("            <artifactId>${xmlEscape(coord.artifactId)}</artifactId>")
                    appendLine("            <version>${xmlEscape(coord.version)}</version>")
                    appendLine("            <exclusions>")
                    appendLine("                <exclusion>")
                    appendLine("                    <groupId>*</groupId>")
                    appendLine("                    <artifactId>*</artifactId>")
                    appendLine("                </exclusion>")
                    appendLine("            </exclusions>")
                    appendLine("        </dependency>")
                } else {
                    val absPath = artifact.path.toAbsolutePath().normalize()
                    if (!seenLocalPaths.add(absPath)) continue
                    dependencyCount++
                    val baseName = absPath.fileName?.toString()?.removeSuffix(".jar").orEmpty()
                    var localArtifactId = sanitizeMavenId(baseName, "local-jar")
                    if (!usedLocalArtifactIds.add(localArtifactId)) {
                        val suffix = artifact.sha256.take(8).ifBlank { dependencyCount.toString() }
                        localArtifactId = "$localArtifactId-$suffix"
                        usedLocalArtifactIds.add(localArtifactId)
                    }
                    appendLine("        <!-- Verified local JAR without Maven coordinates -->")
                    appendLine("        <dependency>")
                    appendLine("            <groupId>local</groupId>")
                    appendLine("            <artifactId>${xmlEscape(localArtifactId)}</artifactId>")
                    appendLine("            <version>local</version>")
                    appendLine("            <scope>system</scope>")
                    appendLine("            <systemPath>${xmlEscape(absPath.toString())}</systemPath>")
                    appendLine("        </dependency>")
                }
            }
        }

        val pom = buildString {
            appendLine("<?xml version=\"1.0\" encoding=\"UTF-8\"?>")
            appendLine("<project xmlns=\"http://maven.apache.org/POM/4.0.0\"")
            appendLine("         xmlns:xsi=\"http://www.w3.org/2001/XMLSchema-instance\"")
            appendLine("         xsi:schemaLocation=\"http://maven.apache.org/POM/4.0.0 http://maven.apache.org/xsd/maven-4.0.0.xsd\">")
            appendLine("    <modelVersion>4.0.0</modelVersion>")
            appendLine()
            appendLine("    <!-- Generated by native-image-analyzer from verified artifacts only (no parent POM or fabricated versions). -->")
            if (!mainClass.isNullOrBlank()) {
                appendLine("    <!-- Main class: ${xmlCommentSafe(mainClass.trim())} -->")
            }
            if (isSpringBoot) {
                appendLine("    <!-- Spring Boot AOT mode: run with -Dspring.aot.enabled=true (see run-aot.sh). -->")
            }
            if (matchedBomAnchors.isNotEmpty()) {
                appendLine("    <!-- Anchored BOMs observed during resolution: ${xmlCommentSafe(matchedBomAnchors.joinToString(", "))} -->")
            }
            appendLine("    <groupId>${xmlEscape(groupId)}</groupId>")
            appendLine("    <artifactId>${xmlEscape(artifactId)}</artifactId>")
            appendLine("    <version>0.0.1-SNAPSHOT</version>")
            appendLine()
            appendLine("    <properties>")
            appendLine("        <project.build.sourceEncoding>UTF-8</project.build.sourceEncoding>")
            appendLine("        <maven.compiler.source>21</maven.compiler.source>")
            appendLine("        <maven.compiler.target>21</maven.compiler.target>")
            appendLine("        <maven.compiler.release>21</maven.compiler.release>")
            appendLine("    </properties>")
            appendLine()
            if (dependencyCount == 0) {
                appendLine("    <dependencies>")
                appendLine("        <!-- No verified runtime dependencies were supplied in resolutionReport. -->")
                appendLine("    </dependencies>")
            } else {
                appendLine("    <dependencies>")
                append(dependenciesXml)
                appendLine("    </dependencies>")
            }
            appendLine()
            appendLine("    <build>")
            appendLine("        <plugins>")
            appendLine("            <plugin>")
            appendLine("                <groupId>org.apache.maven.plugins</groupId>")
            appendLine("                <artifactId>maven-compiler-plugin</artifactId>")
            appendLine("                <configuration>")
            appendLine("                    <source>21</source>")
            appendLine("                    <target>21</target>")
            appendLine("                    <release>21</release>")
            appendLine("                    <compilerArgs>")
            appendLine("                        <arg>-parameters</arg>")
            appendLine("                        <arg>-proc:none</arg>")
            appendLine("                    </compilerArgs>")
            appendLine("                </configuration>")
            appendLine("            </plugin>")
            appendLine("        </plugins>")
            appendLine("    </build>")
            appendLine("</project>")
        }

        Files.writeString(pomPath, pom, StandardCharsets.UTF_8)
        return dependencyCount
    }

    private fun writeRunScript(
        runScriptPath: Path,
        artifacts: List<DependencyResolver.ResolvedArtifact>,
        mainClass: String?,
        isSpringBoot: Boolean
    ) {
        val jarPaths = artifacts
            .map { it.path.toAbsolutePath().normalize().toString() }
            .distinct()

        val springFlag = if (isSpringBoot) "-Dspring.aot.enabled=true " else ""
        val trimmedMain = mainClass?.trim()?.takeIf { it.isNotEmpty() }

        val script = buildString {
            appendLine("#!/usr/bin/env bash")
            appendLine("set -euo pipefail")
            appendLine()
            appendLine("PROJECT_DIR=\"\$(cd \"\$(dirname \"\${BASH_SOURCE[0]}\")\" && pwd)\"")
            appendLine("CLASSES_DIR=\"\$PROJECT_DIR/target/classes\"")
            appendLine("SOURCES_LIST=\"\$PROJECT_DIR/target/sources.list\"")
            appendLine()
            appendLine("mkdir -p \"\$CLASSES_DIR\"")
            appendLine()
            if (jarPaths.isEmpty()) {
                appendLine("DEPS_JARS=()")
            } else {
                appendLine("DEPS_JARS=(")
                for (jar in jarPaths) {
                    appendLine("  ${shellSingleQuote(jar)}")
                }
                appendLine(")")
            }
            appendLine()
            appendLine("CP=\"\$CLASSES_DIR\"")
            appendLine("if [[ \${#DEPS_JARS[@]} -gt 0 ]]; then")
            appendLine("  for jar in \"\${DEPS_JARS[@]}\"; do")
            appendLine("    if [[ ! -f \"\$jar\" ]]; then")
            appendLine("      echo \"ERROR: Verified dependency JAR not found: \$jar\" >&2")
            appendLine("      exit 1")
            appendLine("    fi")
            appendLine("    CP=\"\$CP:\$jar\"")
            appendLine("  done")
            appendLine("fi")
            appendLine()
            appendLine("(")
            appendLine("  cd \"\$PROJECT_DIR\"")
            appendLine("  find src/main/java -name '*.java' -type f | sort > \"\$SOURCES_LIST\"")
            appendLine("  if [[ -s \"\$SOURCES_LIST\" ]]; then")
            appendLine("    javac -parameters -proc:none -encoding UTF-8 -cp \"\$CP\" -d \"\$CLASSES_DIR\" @\"\$SOURCES_LIST\"")
            appendLine("  fi")
            appendLine(")")
            appendLine()
            appendLine("if [[ -d \"\$PROJECT_DIR/src/main/resources\" ]]; then")
            appendLine("  cp -R \"\$PROJECT_DIR/src/main/resources/.\" \"\$CLASSES_DIR/\"")
            appendLine("fi")
            appendLine()
            if (trimmedMain != null) {
                appendLine("exec java ${springFlag}-cp \"\$CP\" ${formatShellToken(trimmedMain)} \"\$@\"")
            } else {
                appendLine("if [[ \$# -lt 1 ]]; then")
                appendLine("  echo \"Usage: \$0 <main-class> [args...]\" >&2")
                appendLine("  exit 1")
                appendLine("fi")
                appendLine("MAIN_CLASS=\"\$1\"")
                appendLine("shift")
                appendLine("exec java ${springFlag}-cp \"\$CP\" \"\$MAIN_CLASS\" \"\$@\"")
            }
        }

        Files.writeString(runScriptPath, script, StandardCharsets.UTF_8)
        makeExecutable(runScriptPath)
    }

    private fun writeWinRunScript(
        winRunScriptPath: Path,
        artifacts: List<DependencyResolver.ResolvedArtifact>,
        mainClass: String?,
        isSpringBoot: Boolean
    ) {
        val jarPaths = artifacts
            .map { it.path.toAbsolutePath().normalize().toString() }
            .distinct()

        val springFlag = if (isSpringBoot) "-Dspring.aot.enabled=true " else ""
        val trimmedMain = mainClass?.trim()?.takeIf { it.isNotEmpty() }

        fun batchEscape(value: String): String = value.replace("%", "%%")

        val script = buildString {
            append("@echo off\r\n")
            append("setlocal enabledelayedexpansion\r\n")
            append("\r\n")
            append("set \"PROJECT_DIR=%~dp0\"\r\n")
            append("if \"%PROJECT_DIR:~-1%\"==\"\\\" set \"PROJECT_DIR=%PROJECT_DIR:~0,-1%\"\r\n")
            append("set \"CLASSES_DIR=%PROJECT_DIR%\\target\\classes\"\r\n")
            append("set \"SOURCES_LIST=%PROJECT_DIR%\\target\\sources.list\"\r\n")
            append("\r\n")
            append("set \"JAVAC_CMD=javac\"\r\n")
            append("set \"JAVA_CMD=java\"\r\n")
            append("if defined JAVA_HOME (\r\n")
            append("  if exist \"%JAVA_HOME%\\bin\\javac.exe\" set \"JAVAC_CMD=%JAVA_HOME%\\bin\\javac.exe\"\r\n")
            append("  if exist \"%JAVA_HOME%\\bin\\java.exe\" set \"JAVA_CMD=%JAVA_HOME%\\bin\\java.exe\"\r\n")
            append(")\r\n")
            append("\r\n")
            append("if not exist \"%CLASSES_DIR%\" mkdir \"%CLASSES_DIR%\"\r\n")
            append("\r\n")
            append("set \"CP=%CLASSES_DIR%\"\r\n")
            for (jar in jarPaths) {
                val escapedJar = batchEscape(jar)
                append("if not exist \"$escapedJar\" (\r\n")
                append("  echo ERROR: Verified dependency JAR not found: $escapedJar 1>&2\r\n")
                append("  exit /b 1\r\n")
                append(")\r\n")
                append("set \"CP=%CP%;$escapedJar\"\r\n")
            }
            append("\r\n")
            append("type nul > \"%SOURCES_LIST%\"\r\n")
            append("if exist \"%PROJECT_DIR%\\src\\main\\java\" (\r\n")
            append("  for /r \"%PROJECT_DIR%\\src\\main\\java\" %%F in (*.java) do (\r\n")
            append("    set \"SRC_FILE=%%~fF\"\r\n")
            append("    set \"SRC_FILE=!SRC_FILE:\\=/!\"\r\n")
            append("    echo \"!SRC_FILE!\">> \"%SOURCES_LIST%\"\r\n")
            append("  )\r\n")
            append(")\r\n")
            append("for %%A in (\"%SOURCES_LIST%\") do (\r\n")
            append("  if %%~zA gtr 0 (\r\n")
            append("    \"%JAVAC_CMD%\" -parameters -proc:none -encoding UTF-8 -cp \"%CP%\" -d \"%CLASSES_DIR%\" @\"%SOURCES_LIST%\"\r\n")
            append("    if errorlevel 1 exit /b !errorlevel!\r\n")
            append("  )\r\n")
            append(")\r\n")
            append("\r\n")
            append("if exist \"%PROJECT_DIR%\\src\\main\\resources\" (\r\n")
            append("  xcopy /E /I /Y /Q \"%PROJECT_DIR%\\src\\main\\resources\\*\" \"%CLASSES_DIR%\\\" >nul 2>&1\r\n")
            append(")\r\n")
            append("\r\n")
            if (trimmedMain != null) {
                append("\"%JAVA_CMD%\" ${springFlag}-cp \"%CP%\" ${batchEscape(trimmedMain)} %*\r\n")
                append("exit /b %errorlevel%\r\n")
            } else {
                append("if \"%~1\"==\"\" (\r\n")
                append("  echo Usage: %~nx0 ^<main-class^> [args...] 1>&2\r\n")
                append("  exit /b 1\r\n")
                append(")\r\n")
                append("set \"MAIN_CLASS=%~1\"\r\n")
                append("shift\r\n")
                append("set \"APP_ARGS=\"\r\n")
                append(":collect_args\r\n")
                append("if \"%~1\"==\"\" goto run_app\r\n")
                append("set \"APP_ARGS=!APP_ARGS! %1\"\r\n")
                append("shift\r\n")
                append("goto collect_args\r\n")
                append(":run_app\r\n")
                append("\"%JAVA_CMD%\" ${springFlag}-cp \"%CP%\" \"%MAIN_CLASS%\"!APP_ARGS!\r\n")
                append("exit /b %errorlevel%\r\n")
            }
        }

        Files.writeString(winRunScriptPath, script, StandardCharsets.UTF_8)
    }

    private fun makeExecutable(path: Path) {
        try {
            Files.setPosixFilePermissions(path, PosixFilePermissions.fromString("rwxr-xr-x"))
        } catch (_: UnsupportedOperationException) {
            path.toFile().setExecutable(true, false)
        } catch (_: Throwable) {
            path.toFile().setExecutable(true, false)
        }
    }

    private fun deriveGroupId(mainClass: String?): String {
        val pkg = mainClass?.trim()?.substringBeforeLast('.', "")?.takeIf { it.isNotBlank() }
        return sanitizeMavenId(pkg ?: "decompiled.app", "decompiled.app")
    }

    private fun deriveArtifactId(projectDir: Path, mainClass: String?): String {
        val fromDir = projectDir.fileName?.toString()?.takeIf { it.isNotBlank() }
        val fromMain = mainClass?.trim()?.substringAfterLast('.')?.takeIf { it.isNotBlank() }
        return sanitizeMavenId(fromDir ?: fromMain ?: "decompiled-project", "decompiled-project")
    }

    private fun sanitizeMavenId(raw: String, fallback: String): String {
        val cleaned = raw
            .replace(Regex("[^A-Za-z0-9._-]+"), "-")
            .trim('-', '.')
        return cleaned.ifEmpty { fallback }
    }

    private fun xmlEscape(value: String): String = buildString(value.length) {
        for (ch in value) {
            when (ch) {
                '&' -> append("&amp;")
                '<' -> append("&lt;")
                '>' -> append("&gt;")
                '"' -> append("&quot;")
                '\'' -> append("&apos;")
                else -> append(ch)
            }
        }
    }

    private fun xmlCommentSafe(value: String): String =
        value.replace("--", "- -").let { if (it.endsWith("-")) "$it " else it }

    private fun shellSingleQuote(value: String): String =
        "'" + value.replace("'", "'\"'\"'") + "'"

    private fun formatShellToken(value: String): String =
        if (value.all { it in 'a'..'z' || it in 'A'..'Z' || it in '0'..'9' || it == '.' || it == '_' || it == '-' }) {
            value
        } else {
            shellSingleQuote(value)
        }
}
