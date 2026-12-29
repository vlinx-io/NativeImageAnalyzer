package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.core.DependencyResolver
import io.vlinx.image.analyzer.core.ImageResources
import io.vlinx.image.analyzer.core.MavenProjectExporter
import org.junit.jupiter.api.Test
import org.junit.jupiter.api.io.TempDir
import org.w3c.dom.Element
import java.nio.charset.StandardCharsets
import java.nio.file.Files
import java.nio.file.Path
import java.util.jar.JarEntry
import java.util.jar.JarOutputStream
import javax.tools.ToolProvider
import javax.xml.parsers.DocumentBuilderFactory
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNull
import kotlin.test.assertTrue

class MavenProjectExporterTest {

    @TempDir
    lateinit var temp: Path

    @Test
    fun copiesJavaFilesPreservingPackagesAndSkipsNonJavaAndResourceTree() {
        val sourceOut = temp.resolve("decompiled")
        val appJava = sourceOut.resolve("com/example/demo/App.java")
        val svcJava = sourceOut.resolve("com/example/demo/service/GreetingService.java")
        Files.createDirectories(appJava.parent)
        Files.createDirectories(svcJava.parent)
        Files.writeString(appJava, "package com.example.demo;\npublic class App {}\n")
        Files.writeString(svcJava, "package com.example.demo.service;\npublic class GreetingService {}\n")
        Files.writeString(sourceOut.resolve("auto-classpath-report.json"), "{}")

        // A .java payload stored inside resources/manifest.json must not be copied into src/main/java
        val resourcesResult = ImageResources.Result(
            table = 1L,
            records = listOf(
                ImageResources.Record(10L, null, "sample/Embedded.java", "file", false, listOf("// res".toByteArray()))
            )
        )
        ImageResources.write(resourcesResult, sourceOut.resolve("resources"))

        val projectDir = temp.resolve("exported-app")
        val result = MavenProjectExporter.export(
            sourceOutDir = sourceOut,
            projectDir = projectDir,
            resolutionReport = null,
            mainClass = "com.example.demo.App",
            isSpringBoot = false
        )

        assertEquals(2, result.javaFileCount)
        assertEquals(1, result.resourceFileCount)
        assertEquals(0, result.dependencyCount)
        assertEquals(
            "package com.example.demo;\npublic class App {}\n",
            Files.readString(projectDir.resolve("src/main/java/com/example/demo/App.java"))
        )
        assertEquals(
            "package com.example.demo.service;\npublic class GreetingService {}\n",
            Files.readString(projectDir.resolve("src/main/java/com/example/demo/service/GreetingService.java"))
        )
        assertFalse(Files.exists(projectDir.resolve("src/main/java/auto-classpath-report.json")))
        assertFalse(Files.exists(projectDir.resolve("src/main/java/resources/unnamed/0/sample/Embedded.java")))
        assertTrue(Files.isRegularFile(projectDir.resolve("src/main/resources/sample/Embedded.java")))
    }

    @Test
    fun filtersManifestResourcesForAppFilesWebJarsAndExclusions() {
        val sourceOut = temp.resolve("decompiled-res")
        Files.createDirectories(sourceOut)

        val records = listOf(
            // Included: non-fromJar classpathSafe app resources
            ImageResources.Record(1L, null, "application.properties", "file", false, listOf("server.port=8080\n".toByteArray())),
            ImageResources.Record(2L, null, "META-INF/build-info.properties", "file", false, listOf("build.name=petclinic\n".toByteArray())),
            ImageResources.Record(3L, null, "templates/welcome.html", "file", false, listOf("<h1>Hi</h1>".toByteArray())),
            // Included: fromJar WebJar resources (both webjars assets and org.webjars* pom metadata)
            ImageResources.Record(4L, null, "META-INF/resources/webjars/bootstrap/5.3.6/css/bootstrap.min.css", "file", true, listOf("body{}".toByteArray())),
            ImageResources.Record(5L, null, "META-INF/maven/org.webjars/bootstrap/pom.properties", "file", true, listOf("version=5.3.6\n".toByteArray())),
            ImageResources.Record(6L, null, "META-INF/maven/org.webjars.npm/htmx/pom.properties", "file", true, listOf("version=2.0.0\n".toByteArray())),
            // Excluded: fromJar non-WebJar resource
            ImageResources.Record(7L, null, "org/springframework/boot/banner.txt", "file", true, listOf("banner".toByteArray())),
            // Excluded: META-INF/services/, META-INF/MANIFEST.MF, META-INF/native-image/, META-INF/spring/, .class
            ImageResources.Record(8L, null, "META-INF/services/java.sql.Driver", "file", false, listOf("org.h2.Driver\n".toByteArray())),
            ImageResources.Record(9L, null, "META-INF/MANIFEST.MF", "file", false, listOf("Manifest-Version: 1.0\n".toByteArray())),
            ImageResources.Record(10L, null, "META-INF/native-image/reflect-config.json", "file", false, listOf("[]".toByteArray())),
            ImageResources.Record(11L, null, "META-INF/spring/aot.factories", "file", false, listOf("k=v\n".toByteArray())),
            ImageResources.Record(12L, null, "com/example/Leak.class", "file", false, listOf(byteArrayOf(0xCA.toByte(), 0xFE.toByte()))),
            ImageResources.Record(13L, null, "META-INF/resources/webjars/bad/Bad.class", "file", true, listOf(byteArrayOf(0xCA.toByte()))),
            // Excluded: named module entry (moduleObject != null)
            ImageResources.Record(14L, 999L, "module-config.properties", "file", false, listOf("m=1\n".toByteArray())),
            // Excluded: non-file records
            ImageResources.Record(15L, null, "templates", "directory", false, listOf("welcome.html\n".toByteArray())),
            ImageResources.Record(16L, null, "missing.properties", "negative-or-missing-metadata", null, emptyList()),
            ImageResources.Record(17L, null, "broken.properties", "resource-exception", null, emptyList()),
            // Excluded: prefix-conflicting entries (classpathSafe = false)
            ImageResources.Record(18L, null, "dup", "file", false, listOf("parent".toByteArray())),
            ImageResources.Record(19L, null, "dup/child", "file", false, listOf("child".toByteArray()))
        )
        ImageResources.write(ImageResources.Result(100L, records), sourceOut.resolve("resources"))

        val projectDir = temp.resolve("res-project")
        val result = MavenProjectExporter.export(
            sourceOutDir = sourceOut,
            projectDir = projectDir,
            resolutionReport = null,
            mainClass = "org.example.DemoApplication",
            isSpringBoot = true
        )

        val resOut = projectDir.resolve("src/main/resources")
        assertEquals(6, result.resourceFileCount)

        // Included assertions
        assertEquals("server.port=8080\n", Files.readString(resOut.resolve("application.properties")))
        assertEquals("build.name=petclinic\n", Files.readString(resOut.resolve("META-INF/build-info.properties")))
        assertEquals("<h1>Hi</h1>", Files.readString(resOut.resolve("templates/welcome.html")))
        assertEquals("body{}", Files.readString(resOut.resolve("META-INF/resources/webjars/bootstrap/5.3.6/css/bootstrap.min.css")))
        assertEquals("version=5.3.6\n", Files.readString(resOut.resolve("META-INF/maven/org.webjars/bootstrap/pom.properties")))
        assertEquals("version=2.0.0\n", Files.readString(resOut.resolve("META-INF/maven/org.webjars.npm/htmx/pom.properties")))

        // Excluded assertions
        assertFalse(Files.exists(resOut.resolve("org/springframework/boot/banner.txt")))
        assertFalse(Files.exists(resOut.resolve("META-INF/services/java.sql.Driver")))
        assertFalse(Files.exists(resOut.resolve("META-INF/MANIFEST.MF")))
        assertFalse(Files.exists(resOut.resolve("META-INF/native-image/reflect-config.json")))
        assertFalse(Files.exists(resOut.resolve("META-INF/spring/aot.factories")))
        assertFalse(Files.exists(resOut.resolve("com/example/Leak.class")))
        assertFalse(Files.exists(resOut.resolve("META-INF/resources/webjars/bad/Bad.class")))
        assertFalse(Files.exists(resOut.resolve("module-config.properties")))
        assertFalse(Files.exists(resOut.resolve("missing.properties")))
        assertFalse(Files.exists(resOut.resolve("broken.properties")))
        assertFalse(Files.exists(resOut.resolve("dup")))
        assertFalse(Files.exists(resOut.resolve("dup/child")))
    }

    @Test
    fun generatesPomWithOnlyVerifiedCoordinatesLocalSystemJarAndCompilerConfig() {
        val sourceOut = temp.resolve("pom-src")
        Files.createDirectories(sourceOut)

        val verifiedJar = temp.resolve("repo/org/slf4j/slf4j-api/2.0.17/slf4j-api-2.0.17.jar")
        val springJar = temp.resolve("repo/org/springframework/spring-core/6.2.11/spring-core-6.2.11.jar")
        val localJar = temp.resolve("libs/custom-sdk.jar")
        Files.createDirectories(verifiedJar.parent)
        Files.createDirectories(springJar.parent)
        Files.createDirectories(localJar.parent)
        Files.write(verifiedJar, byteArrayOf())
        Files.write(springJar, byteArrayOf())
        Files.write(localJar, byteArrayOf())

        val report = DependencyResolver.ResolutionReport(
            binaryPath = "/tmp/demo-bin",
            repoRoots = listOf(temp.resolve("repo").toString()),
            scannedJarCount = 3,
            matchedBomAnchors = listOf("org.springframework.boot:spring-boot-dependencies:3.5.6"),
            resolvedArtifacts = listOf(
                DependencyResolver.ResolvedArtifact(
                    path = verifiedJar,
                    coord = DependencyResolver.MavenCoord("org.slf4j", "slf4j-api", "2.0.17"),
                    sha256 = "aaaa1111",
                    classCount = 10,
                    resolutionKind = "bytecode-verified",
                    matchedBinaryClasses = 5,
                    verifiedMethods = 12,
                    verifiedLines = 20,
                    bomAnchored = false
                ),
                DependencyResolver.ResolvedArtifact(
                    path = springJar,
                    coord = DependencyResolver.MavenCoord("org.springframework", "spring-core", "6.2.11"),
                    sha256 = "bbbb2222",
                    classCount = 100,
                    resolutionKind = "bytecode-verified+bom-anchor",
                    matchedBinaryClasses = 40,
                    verifiedMethods = 80,
                    verifiedLines = 150,
                    bomAnchored = true
                ),
                DependencyResolver.ResolvedArtifact(
                    path = localJar,
                    coord = null,
                    sha256 = "cccc3333",
                    classCount = 4,
                    resolutionKind = "bytecode-verified",
                    matchedBinaryClasses = 4,
                    verifiedMethods = 8,
                    verifiedLines = 10,
                    bomAnchored = false
                )
            ),
            ambiguousArtifacts = emptyList(),
            rejectedCandidates = emptyList(),
            unresolvedPackages = emptyList()
        )

        val projectDir = temp.resolve("my-demo-project")
        val result = MavenProjectExporter.export(
            sourceOutDir = sourceOut,
            projectDir = projectDir,
            resolutionReport = report,
            mainClass = "com.acme.demo.DemoMain",
            isSpringBoot = true
        )

        assertEquals(3, result.dependencyCount)
        assertTrue(Files.isRegularFile(result.pomPath))

        val doc = DocumentBuilderFactory.newInstance().newDocumentBuilder().parse(result.pomPath.toFile())
        val root = doc.documentElement
        assertEquals("project", root.tagName)
        // Must NOT fabricate a <parent> POM
        assertEquals(0, root.getElementsByTagName("parent").length)

        val depNodes = root.getElementsByTagName("dependency")
        assertEquals(3, depNodes.length)

        val dep0 = depNodes.item(0) as Element
        assertEquals("org.slf4j", childText(dep0, "groupId"))
        assertEquals("slf4j-api", childText(dep0, "artifactId"))
        assertEquals("2.0.17", childText(dep0, "version"))
        assertNull(childText(dep0, "scope"))
        val dep0Excl = dep0.getElementsByTagName("exclusion")
        assertEquals(1, dep0Excl.length)
        assertEquals("*", childText(dep0Excl.item(0) as Element, "groupId"))
        assertEquals("*", childText(dep0Excl.item(0) as Element, "artifactId"))

        val dep1 = depNodes.item(1) as Element
        assertEquals("org.springframework", childText(dep1, "groupId"))
        assertEquals("spring-core", childText(dep1, "artifactId"))
        assertEquals("6.2.11", childText(dep1, "version"))

        val dep2 = depNodes.item(2) as Element
        assertEquals("system", childText(dep2, "scope"))
        assertEquals(localJar.toAbsolutePath().normalize().toString(), childText(dep2, "systemPath"))

        val pluginNodes = root.getElementsByTagName("plugin")
        assertEquals(1, pluginNodes.length)
        val compilerPlugin = pluginNodes.item(0) as Element
        assertEquals("org.apache.maven.plugins", childText(compilerPlugin, "groupId"))
        assertEquals("maven-compiler-plugin", childText(compilerPlugin, "artifactId"))

        assertEquals("21", compilerPlugin.getElementsByTagName("source").item(0).textContent.trim())
        assertEquals("21", compilerPlugin.getElementsByTagName("target").item(0).textContent.trim())
        val releaseNodes = compilerPlugin.getElementsByTagName("release")
        assertEquals(1, releaseNodes.length)
        assertEquals("21", releaseNodes.item(0).textContent.trim())

        val argNodes = compilerPlugin.getElementsByTagName("arg")
        val compilerArgs = (0 until argNodes.length).map { argNodes.item(it).textContent.trim() }
        assertEquals(listOf("-parameters", "-proc:none"), compilerArgs)
    }

    @Test
    fun generatesExecutableRunScriptAndExecutesEndToEndWithJarAndResources() {
        // Build a tiny real dependency JAR containing dep.Helper
        val depSrcDir = temp.resolve("dep-src")
        val depClassesDir = temp.resolve("dep-classes")
        Files.createDirectories(depSrcDir.resolve("dep"))
        Files.createDirectories(depClassesDir)
        val helperJava = depSrcDir.resolve("dep/Helper.java")
        Files.writeString(
            helperJava,
            "package dep;\npublic class Helper { public static String tag(String s) { return \"[\"+s+\"]\"; } }\n"
        )
        val compiler = ToolProvider.getSystemJavaCompiler()
        assertEquals(0, compiler.run(null, null, null, "-d", depClassesDir.toString(), helperJava.toString()))

        val helperJar = temp.resolve("jars/helper-1.0.0.jar")
        Files.createDirectories(helperJar.parent)
        JarOutputStream(Files.newOutputStream(helperJar)).use { jos ->
            jos.putNextEntry(JarEntry("dep/Helper.class"))
            jos.write(Files.readAllBytes(depClassesDir.resolve("dep/Helper.class")))
            jos.closeEntry()
        }

        // Prepare decompiled sourceOutDir with main class + resource
        val sourceOut = temp.resolve("app-out")
        val mainJava = sourceOut.resolve("com/example/Runner.java")
        Files.createDirectories(mainJava.parent)
        Files.writeString(
            mainJava,
            """
            package com.example;
            import dep.Helper;
            import java.io.InputStream;
            import java.nio.charset.StandardCharsets;
            public class Runner {
                public static void main(String[] args) throws Exception {
                    String res;
                    try (InputStream in = Runner.class.getResourceAsStream("/greeting.txt")) {
                        res = new String(in.readAllBytes(), StandardCharsets.UTF_8).trim();
                    }
                    String aot = System.getProperty("spring.aot.enabled", "false");
                    System.out.println(Helper.tag(res) + "|aot=" + aot + "|args=" + String.join(",", args));
                }
            }
            """.trimIndent()
        )
        ImageResources.write(
            ImageResources.Result(
                1L,
                listOf(ImageResources.Record(2L, null, "greeting.txt", "file", false, listOf("hello-aot\n".toByteArray())))
            ),
            sourceOut.resolve("resources")
        )

        val report = DependencyResolver.ResolutionReport(
            binaryPath = "/tmp/runner",
            repoRoots = listOf(helperJar.parent.toString()),
            scannedJarCount = 1,
            matchedBomAnchors = emptyList(),
            resolvedArtifacts = listOf(
                DependencyResolver.ResolvedArtifact(
                    path = helperJar,
                    coord = DependencyResolver.MavenCoord("com.example", "helper", "1.0.0"),
                    sha256 = "deadbeef",
                    classCount = 1,
                    resolutionKind = "bytecode-verified",
                    matchedBinaryClasses = 1,
                    verifiedMethods = 1,
                    verifiedLines = 1,
                    bomAnchored = false
                )
            ),
            ambiguousArtifacts = emptyList(),
            rejectedCandidates = emptyList(),
            unresolvedPackages = emptyList()
        )

        // 1. Spring Boot mode: -Dspring.aot.enabled=true
        val springProjectDir = temp.resolve("spring-run-proj")
        val springResult = MavenProjectExporter.export(
            sourceOutDir = sourceOut,
            projectDir = springProjectDir,
            resolutionReport = report,
            mainClass = "com.example.Runner",
            isSpringBoot = true
        )

        val isWindows = System.getProperty("os.name").lowercase().contains("win")

        assertTrue(Files.isRegularFile(springResult.runScriptPath))
        assertTrue(Files.isRegularFile(springResult.winRunScriptPath))
        if (!isWindows) {
            assertTrue(Files.isExecutable(springResult.runScriptPath))
        }
        val springScript = Files.readString(springResult.runScriptPath, StandardCharsets.UTF_8)
        assertTrue(springScript.contains("javac -parameters -proc:none"))
        assertTrue(springScript.contains(helperJar.toAbsolutePath().normalize().toString()))
        assertTrue(springScript.contains("-Dspring.aot.enabled=true"))
        assertTrue(springScript.contains("com.example.Runner"))
        assertTrue(springScript.contains("\"\$@\""))

        val springWinScript = Files.readString(springResult.winRunScriptPath, StandardCharsets.UTF_8)
        assertTrue(springWinScript.contains("-parameters -proc:none"))
        assertTrue(springWinScript.contains(helperJar.toAbsolutePath().normalize().toString()))
        assertTrue(springWinScript.contains("-Dspring.aot.enabled=true"))
        assertTrue(springWinScript.contains("com.example.Runner"))

        val springCmd = if (isWindows) {
            listOf("cmd.exe", "/c", springResult.winRunScriptPath.toString(), "alpha", "beta")
        } else {
            listOf(springResult.runScriptPath.toString(), "alpha", "beta")
        }
        val springProc = ProcessBuilder(springCmd)
            .redirectErrorStream(true)
            .start()
        val springOutput = springProc.inputStream.bufferedReader().readText().trim()
        assertEquals(0, springProc.waitFor(), "run script failed: $springOutput")
        assertEquals("[hello-aot]|aot=true|args=alpha,beta", springOutput)

        // 2. Non-Spring Boot mode: no -Dspring.aot.enabled=true
        val plainProjectDir = temp.resolve("plain-run-proj")
        val plainResult = MavenProjectExporter.export(
            sourceOutDir = sourceOut,
            projectDir = plainProjectDir,
            resolutionReport = report,
            mainClass = "com.example.Runner",
            isSpringBoot = false
        )
        val plainScript = Files.readString(plainResult.runScriptPath, StandardCharsets.UTF_8)
        assertFalse(plainScript.contains("-Dspring.aot.enabled=true"))
        val plainWinScript = Files.readString(plainResult.winRunScriptPath, StandardCharsets.UTF_8)
        assertFalse(plainWinScript.contains("-Dspring.aot.enabled=true"))

        val plainCmd = if (isWindows) {
            listOf("cmd.exe", "/c", plainResult.winRunScriptPath.toString(), "gamma")
        } else {
            listOf(plainResult.runScriptPath.toString(), "gamma")
        }
        val plainProc = ProcessBuilder(plainCmd)
            .redirectErrorStream(true)
            .start()
        val plainOutput = plainProc.inputStream.bufferedReader().readText().trim()
        assertEquals(0, plainProc.waitFor(), "run script failed: $plainOutput")
        assertEquals("[hello-aot]|aot=false|args=gamma", plainOutput)
    }

    private fun childText(parent: Element, tag: String): String? {
        val children = parent.childNodes
        for (i in 0 until children.length) {
            val node = children.item(i)
            if (node is Element && node.tagName == tag) {
                return node.textContent.trim()
            }
        }
        return null
    }
}
