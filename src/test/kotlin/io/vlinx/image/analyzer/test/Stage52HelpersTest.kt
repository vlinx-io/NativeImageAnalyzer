package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.ClassCodeGenerator
import io.vlinx.image.analyzer.core.*
import org.junit.jupiter.api.Test
import kotlin.test.*

class Stage52HelpersTest {
    @Test fun rewrapsRawCallResultsInsideNestedExpressions() {
        val callSite = CallSite(0x1000L, target = 0x2000L, indirect = null)
        val raw = Expr.CallResult(callSite, Loc.Reg("rax"), 8)
        val ssaVal = SsaValue(1, Loc.Reg("rax"), 8, 0x1000L, 0x1000L).apply { def = raw }
        val nonRax = Expr.CallResult(callSite, Loc.Reg("xmm0"), 8)
        val blk = SsaBlock(0x1000L, emptyList()).apply {
            stmts.add(Stmt.Call(0x1000L, callSite))
            stmts.add(Stmt.Assign(ssaVal))
        }
        val ssa = SsaFunction(0x1000L, mapOf(0x1000L to blk), listOf(ssaVal), emptyList())

        val nested = Expr.Trunc(
            Expr.Binary(BinOp.ADD, raw, Expr.Const(4, 8), 8),
            4
        )
        val rewritten = InlinedDependencyOps.rewrapCallResults(nested, ssa)
        val bin = assertIs<Expr.Binary>(assertIs<Expr.Trunc>(rewritten).a)
        assertEquals(Expr.Use(ssaVal), bin.a)
        assertEquals(nonRax, InlinedDependencyOps.rewrapCallResults(nonRax, ssa))
    }

    @Test fun parsesGenericTypeParamsAndMethodSignatures() {
        val interfaceSig = "<T:Ljava/lang/Object;U:Ljava/lang/Object;R:Ljava/lang/Object;>Ljava/lang/Object;"
        val pos = intArrayOf(0)
        assertEquals(listOf("T", "U", "R"), ClassCodeGenerator.parseFormalTypeParams(interfaceSig, pos))
        assertEquals(interfaceSig.indexOf('>') + 1, pos[0])

        val methodSig = ClassCodeGenerator.parseMethodGenericSig("(TT;TU;)TR;")!!
        assertTrue(methodSig.ownTypeParams.isEmpty())
        assertEquals(listOf("TT;", "TU;"), methodSig.paramSigs)
        assertEquals("TR;", methodSig.returnSig)

        val scoped = ClassCodeGenerator.parseMethodGenericSig("<X:Ljava/lang/Number;>(TT;TX;[I)Ljava/lang/String;")!!
        assertEquals(setOf("X"), scoped.ownTypeParams)
        assertEquals(listOf("TT;", "TX;", "[I"), scoped.paramSigs)
        assertEquals("Ljava/lang/String;", scoped.returnSig)
    }

    @Test fun parsesRuntimeFieldDescriptorsAndStorageWidths() {
        val (params, ret) = RuntimeDependencyFields.parseMethodDescriptor("(I[Ljava/lang/String;J)Ljava/lang/Object;")!!
        assertEquals(listOf("int", "java.lang.String[]", "long"), params)
        assertEquals("java.lang.Object", ret)
        assertEquals(4, RuntimeDependencyFields.storageWidth("Ljava/lang/Object;"))
        assertEquals(8, RuntimeDependencyFields.storageWidth("J"))
        assertEquals(1, RuntimeDependencyFields.storageWidth("Z"))
        assertEquals("java.lang.String[]", RuntimeDependencyFields.descriptorType("[Ljava/lang/String;"))
    }

    @Test fun parsesEmbeddedPomManifestBuildAndServerInfoProofs() {
        val pomBytes = "groupId=org.springframework.boot\nartifactId=spring-boot\nversion=3.5.0\n".toByteArray()
        val pom = DependencyInference.parsePomProperties("META-INF/maven/org.springframework.boot/spring-boot/pom.properties", pomBytes)
        assertNotNull(pom)
        assertEquals("pom.properties", pom.evidenceKind)
        assertEquals("org.springframework.boot", pom.groupId)
        assertEquals("spring-boot", pom.artifactId)
        assertEquals("3.5.0", pom.version)
        // Incomplete pom.properties must fail closed.
        assertNull(DependencyInference.parsePomProperties("META-INF/maven/a/b/pom.properties", "groupId=a\n".toByteArray()))

        val manifestBytes = (
            "Manifest-Version: 1.0\r\n" +
                "Implementation-Title: Spring Framework\r\n" +
                "Implementation-Version: 6.2.1\r\n" +
                "Automatic-Module-Name: spring.core\r\n\r\n"
            ).toByteArray()
        val man = DependencyInference.parseManifest("META-INF/MANIFEST.MF", manifestBytes)
        assertNotNull(man)
        assertEquals("manifest", man.evidenceKind)
        assertEquals("Spring Framework", man.title)
        assertEquals("6.2.1", man.version)
        assertEquals("spring.core", man.moduleName)

        val serverInfo = DependencyInference.parseServerInfoProperties(
            "org/apache/catalina/util/ServerInfo.properties",
            "server.info=Apache Tomcat/10.1.55\nserver.number=10.1.55.0\n".toByteArray()
        )
        assertNotNull(serverInfo)
        assertEquals("Apache Tomcat", serverInfo.title)
        assertEquals("10.1.55", serverInfo.version)

        val buildInfo = DependencyInference.parseBuildInfoProperties(
            "META-INF/build-info.properties",
            "build.group=lab\nbuild.artifact=boot-http\nbuild.version=1.0.0\n".toByteArray()
        )
        assertNotNull(buildInfo)
        assertEquals("lab", buildInfo.groupId)
        assertEquals("boot-http", buildInfo.artifactId)
        assertEquals("1.0.0", buildInfo.version)
    }

    @Test fun separatesAotPlatformAndCandidatePackagesWithoutFabricatingVersions() {
        val classes = listOf(
            "java.lang.String",
            "com.oracle.svm.core.SubstrateUtil",
            "lab.http.Application",
            "lab.http.PriceController",
            "lab.http.PriceController__BeanDefinitions",
            "lab.http.PriceController__BeanDefinitions$\$Lambda\$1234",
            "org.springframework.boot.SpringApplication",
            "org.springframework.boot.autoconfigure.web.WebMvcAutoConfiguration",
            "org.apache.catalina.core.StandardEngine",
            "org.springframework.boot.autoconfigure.http.\$Proxy127",
            "[Ljava.lang.String;"
        )
        val methodCounts = mapOf(
            "lab.http.Application" to 2,
            "lab.http.PriceController" to 3,
            "org.springframework.boot.SpringApplication" to 10,
            "org.springframework.boot.autoconfigure.web.WebMvcAutoConfiguration" to 4,
            "org.apache.catalina.core.StandardEngine" to 5
        )
        val (aotCount, candidates) = DependencyInference.buildPackageInventory(classes, methodCounts)
        assertEquals(2, aotCount)
        assertEquals(listOf("lab.http", "org.springframework.boot", "org.apache.catalina").toSet(), candidates.map { it.packagePrefix }.toSet())
        val springBoot = candidates.single { it.packagePrefix == "org.springframework.boot" }
        assertEquals(2, springBoot.classCount)
        assertEquals(14, springBoot.methodCount)
        assertTrue(springBoot.note.contains("not proved"))

        val report = DependencyInference.Report(
            binaryPath = "/tmp/app",
            resourceTablePresent = true,
            totalEmbeddedResources = 1,
            totalMappedClasses = classes.size,
            aotClassCount = aotCount,
            provedArtifacts = emptyList(),
            resourceEvidence = emptyList(),
            packageCandidates = candidates
        )
        val formatted = DependencyInference.formatReport(report)
        assertTrue("Level 1: Proved Coordinates & Versions" in formatted)
        assertTrue("Level 2: Embedded Metadata Resources" in formatted)
        assertTrue("Level 3: Non-Platform Package Inventory" in formatted)
    }

    @Test fun parsesNettyVersionsAndInfersMavenGradleCoords() {
        val netty = DependencyInference.parseNettyVersionsProperties(
            "META-INF/io.netty.versions.properties",
            "netty-transport.version=4.1.118.Final\nnetty-transport.buildDate=2025-01-01\n".toByteArray()
        )
        assertEquals(1, netty.size)
        assertEquals("io.netty", netty[0].groupId)
        assertEquals("netty-transport", netty[0].artifactId)
        assertEquals("4.1.118.Final", netty[0].version)

        val m2 = java.nio.file.Path.of("/repo/m2")
        val gradle = java.nio.file.Path.of("/repo/gradle")
        val m2Jar = m2.resolve("org/springframework/spring-core/6.2.19/spring-core-6.2.19.jar")
        assertEquals(
            DependencyResolver.MavenCoord("org.springframework", "spring-core", "6.2.19"),
            DependencyResolver.inferCoordFromPath(m2Jar, listOf(m2, gradle))
        )
        val gradleJar = gradle.resolve("com.fasterxml.jackson.core/jackson-databind/2.21.4/abc123/jackson-databind-2.21.4.jar")
        assertEquals(
            DependencyResolver.MavenCoord("com.fasterxml.jackson.core", "jackson-databind", "2.21.4"),
            DependencyResolver.inferCoordFromPath(gradleJar, listOf(m2, gradle))
        )
    }

    @Test fun resolvesEffectivePomWithParentPropertiesAndImportedBom() {
        val tmp = java.nio.file.Files.createTempDirectory("nia_pom_test_")
        try {
            val childBom = tmp.resolve("child-bom.pom")
            java.nio.file.Files.writeString(
                childBom,
                """
                <project>
                  <groupId>com.example</groupId>
                  <artifactId>child-bom</artifactId>
                  <version>2.0.0</version>
                  <dependencyManagement>
                    <dependencies>
                      <dependency>
                        <groupId>com.example</groupId>
                        <artifactId>lib-b</artifactId>
                        <version>2.1.3</version>
                      </dependency>
                    </dependencies>
                  </dependencyManagement>
                </project>
                """.trimIndent()
            )
            val rootBom = tmp.resolve("root-bom.pom")
            java.nio.file.Files.writeString(
                rootBom,
                """
                <project>
                  <groupId>com.example</groupId>
                  <artifactId>root-bom</artifactId>
                  <version>1.0.0</version>
                  <properties>
                    <tomcat.version>10.1.55</tomcat.version>
                    <child.version>2.0.0</child.version>
                  </properties>
                  <dependencyManagement>
                    <dependencies>
                      <dependency>
                        <groupId>org.apache.tomcat.embed</groupId>
                        <artifactId>tomcat-embed-core</artifactId>
                        <version>${'$'}{tomcat.version}</version>
                      </dependency>
                      <dependency>
                        <groupId>com.example</groupId>
                        <artifactId>child-bom</artifactId>
                        <version>${'$'}{child.version}</version>
                        <type>pom</type>
                        <scope>import</scope>
                      </dependency>
                    </dependencies>
                  </dependencyManagement>
                </project>
                """.trimIndent()
            )
            val childCoord = DependencyResolver.MavenCoord("com.example", "child-bom", "2.0.0")
            val rootCoord = DependencyResolver.MavenCoord("com.example", "root-bom", "1.0.0")
            val eff = DependencyResolver.resolveEffectivePom(
                pomPath = rootBom,
                coordHint = rootCoord,
                pomByCoord = mapOf(childCoord to childBom, rootCoord to rootBom)
            )
            assertNotNull(eff)
            assertEquals("10.1.55", eff.managedVersions["org.apache.tomcat.embed:tomcat-embed-core"])
            assertEquals("2.1.3", eff.managedVersions["com.example:lib-b"])
        } finally {
            tmp.toFile().deleteRecursively()
        }
    }

    @Test fun verifiesJarBytecodeSubsetAndRejectsConflictsFailClosed() {
        val tmp = java.nio.file.Files.createTempDirectory("nia_jar_verify_")
        try {
            val sampleClass = Stage52HelpersTest::class.java
            val className = sampleClass.name
            val entryName = className.replace('.', '/') + ".class"
            val classBytes = sampleClass.classLoader.getResourceAsStream(entryName)!!.use { it.readBytes() }
            val parsed = io.vlinx.image.analyzer.codegen.PlatformBytecode.readClass(classBytes)
            val realMethod = parsed.methods.first { it.name == "parsesRuntimeFieldDescriptorsAndStorageWidths" && it.sourceLines.isNotEmpty() }
            val validLine = realMethod.sourceLines.first()

            val jarPath = tmp.resolve("sample-1.0.0.jar")
            java.util.jar.JarOutputStream(java.nio.file.Files.newOutputStream(jarPath)).use { jos ->
                jos.putNextEntry(java.util.jar.JarEntry(entryName))
                jos.write(classBytes)
                jos.closeEntry()
            }
            val coord = DependencyResolver.MavenCoord("test", "sample", "1.0.0")
            val jarClasses = setOf(className)

            // 1. Exact match + unlinked Object.clone stub (no lines) -> passes
            val okFp = DependencyInference.BinaryFingerprint(
                mainClassOwner = null,
                classes = mapOf(
                    className to DependencyInference.ClassFingerprint(
                        className = className,
                        superName = "java.lang.Object",
                        isInterface = false,
                        interfaces = emptySet(),
                        methodNames = setOf(realMethod.name, "clone"),
                        methodLines = mapOf(realMethod.name to setOf(validLine))
                    )
                )
            )
            val okRes = DependencyResolver.verifyJar(jarPath, coord, jarClasses, okFp)
            assertTrue(okRes.passed, "Expected exact match to pass, got conflicts: ${okRes.conflicts}")
            assertEquals(1, okRes.verifiedMethods)
            assertEquals(1, okRes.verifiedLines)

            // 2. Wrong source line -> fails closed
            val badLineFp = DependencyInference.BinaryFingerprint(
                mainClassOwner = null,
                classes = mapOf(
                    className to okFp.classes[className]!!.copy(methodLines = mapOf(realMethod.name to setOf(65000)))
                )
            )
            val badLineRes = DependencyResolver.verifyJar(jarPath, coord, jarClasses, badLineFp)
            assertFalse(badLineRes.passed)
            assertTrue(badLineRes.conflicts.any { "line mismatch" in it })

            // 3. Missing method -> fails closed
            val badMethodFp = DependencyInference.BinaryFingerprint(
                mainClassOwner = null,
                classes = mapOf(
                    className to okFp.classes[className]!!.copy(methodNames = setOf(realMethod.name, "nonExistentMethod"))
                )
            )
            val badMethodRes = DependencyResolver.verifyJar(jarPath, coord, jarClasses, badMethodFp)
            assertFalse(badMethodRes.passed)
            assertTrue(badMethodRes.conflicts.any { "missing method" in it })

            // 4. Wrong superclass -> fails closed
            val badSuperFp = DependencyInference.BinaryFingerprint(
                mainClassOwner = null,
                classes = mapOf(
                    className to okFp.classes[className]!!.copy(superName = "java.lang.RuntimeException")
                )
            )
            val badSuperRes = DependencyResolver.verifyJar(jarPath, coord, jarClasses, badSuperFp)
            assertFalse(badSuperRes.passed)
            assertTrue(badSuperRes.conflicts.any { "superclass mismatch" in it })

            // 5. Wrong interface flag -> fails closed
            val badIfaceFp = DependencyInference.BinaryFingerprint(
                mainClassOwner = null,
                classes = mapOf(
                    className to okFp.classes[className]!!.copy(isInterface = true)
                )
            )
            val badIfaceRes = DependencyResolver.verifyJar(jarPath, coord, jarClasses, badIfaceFp)
            assertFalse(badIfaceRes.passed)
            assertTrue(badIfaceRes.conflicts.any { "interface mismatch" in it })
        } finally {
            tmp.toFile().deleteRecursively()
        }
    }

    @Test fun fetchesAndBytecodeVerifiesCandidatesFromRemoteMockRepository() {
        val tmp = java.nio.file.Files.createTempDirectory("nia_remote_test_")
        val server = com.sun.net.httpserver.HttpServer.create(java.net.InetSocketAddress("127.0.0.1", 0), 0)
        try {
            // Prepare a real valid JAR containing Stage52HelpersTest.class
            val sampleClass = Stage52HelpersTest::class.java
            val className = sampleClass.name
            val entryName = className.replace('.', '/') + ".class"
            val classBytes = sampleClass.classLoader.getResourceAsStream(entryName)!!.use { it.readBytes() }
            val parsed = io.vlinx.image.analyzer.codegen.PlatformBytecode.readClass(classBytes)
            val realMethod = parsed.methods.first { it.name == "parsesRuntimeFieldDescriptorsAndStorageWidths" && it.sourceLines.isNotEmpty() }
            val validLine = realMethod.sourceLines.first()

            val jarBytes = java.io.ByteArrayOutputStream().apply {
                java.util.jar.JarOutputStream(this).use { jos ->
                    jos.putNextEntry(java.util.jar.JarEntry(entryName))
                    jos.write(classBytes)
                    jos.closeEntry()
                }
            }.toByteArray()

            val metaXml = """
                <metadata><versioning><versions>
                  <version>3.5.14</version>
                  <version>3.5.15</version>
                  <version>3.5.16</version>
                  <version>4.0.0</version>
                </versions></versioning></metadata>
            """.trimIndent().toByteArray()

            fun bomXml(ver: String, tomcatVer: String) = """
                <project>
                  <groupId>org.springframework.boot</groupId>
                  <artifactId>spring-boot-dependencies</artifactId>
                  <version>$ver</version>
                  <properties><tomcat.version>$tomcatVer</tomcat.version></properties>
                  <dependencyManagement><dependencies>
                    <dependency><groupId>org.apache.tomcat.embed</groupId><artifactId>tomcat-embed-core</artifactId><version>${'$'}{tomcat.version}</version></dependency>
                    <dependency><groupId>io.vlinx.test</groupId><artifactId>sample-lib</artifactId><version>2.0.0</version></dependency>
                  </dependencies></dependencyManagement>
                </project>
            """.trimIndent().toByteArray()

            val libPom = """
                <project>
                  <groupId>io.vlinx.test</groupId>
                  <artifactId>sample-lib</artifactId>
                  <version>2.0.0</version>
                </project>
            """.trimIndent().toByteArray()

            val solrJson = """
                {"response":{"numFound":1,"docs":[{"g":"io.vlinx.test","a":"sample-lib","v":"1.0.0"}]}}
            """.trimIndent().toByteArray()

            val routes: Map<String, ByteArray> = mapOf(
                "/maven2/org/springframework/boot/spring-boot-dependencies/maven-metadata.xml" to metaXml,
                "/maven2/org/springframework/boot/spring-boot-dependencies/4.0.0/spring-boot-dependencies-4.0.0.pom" to bomXml("4.0.0", "11.0.1"),
                "/maven2/org/springframework/boot/spring-boot-dependencies/3.5.16/spring-boot-dependencies-3.5.16.pom" to bomXml("3.5.16", "10.1.55"),
                "/maven2/org/springframework/boot/spring-boot-dependencies/3.5.15/spring-boot-dependencies-3.5.15.pom" to bomXml("3.5.15", "10.1.54"),
                "/maven2/org/springframework/boot/spring-boot-dependencies/3.5.14/spring-boot-dependencies-3.5.14.pom" to bomXml("3.5.14", "10.1.53"),
                "/maven2/io/vlinx/test/sample-lib/2.0.0/sample-lib-2.0.0.pom" to libPom,
                "/maven2/io/vlinx/test/sample-lib/2.0.0/sample-lib-2.0.0.jar" to jarBytes
            )

            server.createContext("/maven2") { ex ->
                val data = routes[ex.requestURI.path]
                if (data != null) {
                    ex.sendResponseHeaders(200, data.size.toLong())
                    ex.responseBody.use { it.write(data) }
                } else {
                    ex.sendResponseHeaders(404, -1)
                    ex.close()
                }
            }
            server.createContext("/search") { ex ->
                ex.sendResponseHeaders(200, solrJson.size.toLong())
                ex.responseBody.use { it.write(solrJson) }
            }
            server.start()

            val base = "http://127.0.0.1:${server.address.port}"
            val client = MavenRemoteClient(repoBaseUrl = "$base/maven2", searchBaseUrl = "$base/search")

            val inference = DependencyInference.Report(
                binaryPath = "/tmp/app",
                resourceTablePresent = true,
                totalEmbeddedResources = 1,
                totalMappedClasses = 2,
                aotClassCount = 0,
                provedArtifacts = listOf(
                    DependencyInference.ProvedArtifact(
                        evidenceKind = "server-info.properties",
                        resource = "org/apache/catalina/util/ServerInfo.properties",
                        title = "Apache Tomcat",
                        version = "10.1.55"
                    )
                ),
                resourceEvidence = emptyList(),
                packageCandidates = emptyList()
            )
            val fingerprint = DependencyInference.BinaryFingerprint(
                mainClassOwner = null,
                classes = mapOf(
                    "org.springframework.boot.SpringApplication" to DependencyInference.ClassFingerprint(
                        "org.springframework.boot.SpringApplication", "java.lang.Object", false, emptySet(), emptySet(), emptyMap()
                    ),
                    className to DependencyInference.ClassFingerprint(
                        className = className,
                        superName = "java.lang.Object",
                        isInterface = false,
                        interfaces = emptySet(),
                        methodNames = setOf(realMethod.name),
                        methodLines = mapOf(realMethod.name to setOf(validLine))
                    )
                )
            )
            val cacheDir = tmp.resolve("cache")
            val summary = client.fetchCandidates(
                inference = inference,
                fingerprint = fingerprint,
                alreadyCoveredClasses = setOf("org.springframework.boot.SpringApplication"),
                localBomManaged = emptyMap(),
                cacheDir = cacheDir
            )
            assertEquals(listOf("org.springframework.boot:spring-boot-dependencies:3.5.16"), summary.fetchedBoms)
            // Solr returned 1.0.0, but BOM anchored 2.0.0 and bytecode verification proved 2.0.0!
            assertEquals(listOf("io.vlinx.test:sample-lib:2.0.0"), summary.fetchedJars)
            assertTrue(java.nio.file.Files.isRegularFile(cacheDir.resolve("io/vlinx/test/sample-lib/2.0.0/sample-lib-2.0.0.jar")))

            // Verify version parsing helpers
            assertEquals(listOf("3.5.14", "3.5.15", "3.5.16", "4.0.0"), MavenRemoteClient.parseMetadataVersions(metaXml))
            assertTrue(MavenRemoteClient.compareVersions("10.1.55", "10.1.54") > 0)
            assertTrue(MavenRemoteClient.compareVersions("10.1.9", "10.1.10") < 0)
            assertFalse(MavenRemoteClient.isStableNumericRelease("4.0.0-M1"))
            assertTrue(MavenRemoteClient.isStableNumericRelease("3.5.16"))
        } finally {
            server.stop(0)
            tmp.toFile().deleteRecursively()
        }
    }
}
