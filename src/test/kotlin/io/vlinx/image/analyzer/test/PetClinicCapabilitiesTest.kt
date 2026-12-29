package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.ClassCodeGenerator
import io.vlinx.image.analyzer.binfile.Amd64BinaryFile
import io.vlinx.image.analyzer.binfile.BinaryFile
import io.vlinx.image.analyzer.codegen.PlatformBytecode
import io.vlinx.image.analyzer.core.*
import org.junit.jupiter.api.Test
import org.junit.jupiter.api.io.TempDir
import java.io.ByteArrayOutputStream
import java.lang.reflect.Modifier
import java.nio.file.Files
import java.nio.file.Path
import java.util.jar.JarEntry
import java.util.jar.JarOutputStream
import javax.tools.ToolProvider
import kotlin.test.*

class PetClinicCapabilitiesTest {
    @TempDir lateinit var tempDir: Path

    private fun freshProgramFacts(): ProgramFacts {
        val unsafeClass = Class.forName("sun.misc.Unsafe")
        val theUnsafe = unsafeClass.getDeclaredField("theUnsafe").apply { isAccessible = true }.get(null)
        val allocate = unsafeClass.getMethod("allocateInstance", Class::class.java)
        val binary = allocate.invoke(theUnsafe, Amd64BinaryFile::class.java) as BinaryFile
        return ProgramFacts.of(binary)
    }

    private fun ssaVal(id: Int, block: Long, loc: Loc = Loc.Reg("rax"), width: Int = 8) =
        SsaValue(id, loc, width, block, block + id.toLong())

    // ---------------------------------------------------------------- ClassCodeGenerator

    @Test fun parseClassGenericInterfacesMapsParameterizedInterfacesAndSkipsRawOnes() {
        val formatterSig =
            "Ljava/lang/Object;Lorg/springframework/format/Formatter<Lorg/springframework/samples/petclinic/owner/PetType;>;"
        assertEquals(
            mapOf(
                "org.springframework.format.Formatter" to
                    "org.springframework.format.Formatter<org.springframework.samples.petclinic.owner.PetType>"
            ),
            ClassCodeGenerator.parseClassGenericInterfaces(formatterSig)
        )

        val multiSig =
            "Ljava/lang/Object;" +
                "Ljava/io/Serializable;" +
                "Lorg/springframework/data/jpa/repository/JpaRepository<Lorg/springframework/samples/petclinic/owner/Owner;Ljava/lang/Integer;>;" +
                "Lorg/springframework/context/ApplicationContextInitializer<Lorg/springframework/context/support/GenericApplicationContext;>;" +
                "Lorg/example/Codec<Ljava/util/Map<Ljava/lang/String;+Ljava/util/List<*>;>;-Lorg/example/Pet;>;"
        assertEquals(
            mapOf(
                "org.springframework.data.jpa.repository.JpaRepository" to
                    "org.springframework.data.jpa.repository.JpaRepository<org.springframework.samples.petclinic.owner.Owner, java.lang.Integer>",
                "org.springframework.context.ApplicationContextInitializer" to
                    "org.springframework.context.ApplicationContextInitializer<org.springframework.context.support.GenericApplicationContext>",
                "org.example.Codec" to
                    "org.example.Codec<java.util.Map<java.lang.String, ? extends java.util.List<?>>, ? super org.example.Pet>"
            ),
            ClassCodeGenerator.parseClassGenericInterfaces(multiSig)
        )

        // Formal type params and parameterized superclass are skipped; parameterized superinterface retains type var
        val genericClassSig = "<T:Ljava/lang/Object;>Lorg/example/Base<TT;>;Ljava/lang/Comparable<TT;>;Ljava/io/Serializable;"
        assertEquals(
            mapOf("java.lang.Comparable" to "java.lang.Comparable<T>"),
            ClassCodeGenerator.parseClassGenericInterfaces(genericClassSig)
        )

        // Non-parameterized or malformed signatures produce an empty map
        assertEquals(emptyMap(), ClassCodeGenerator.parseClassGenericInterfaces("Ljava/lang/Object;Ljava/io/Serializable;"))
        assertEquals(emptyMap(), ClassCodeGenerator.parseClassGenericInterfaces(""))
        assertEquals(emptyMap(), ClassCodeGenerator.parseClassGenericInterfaces("invalid"))

        // Companion field generic signature parser
        assertEquals(
            "java.util.Set<org.springframework.samples.petclinic.owner.Pet>",
            ClassCodeGenerator.parseFieldGenericJavaType("Ljava/util/Set<Lorg/springframework/samples/petclinic/owner/Pet;>;")
        )
        assertEquals(
            "java.util.List<java.lang.String[]>",
            ClassCodeGenerator.parseFieldGenericJavaType("Ljava/util/List<[Ljava/lang/String;>;")
        )
        assertNull(ClassCodeGenerator.parseFieldGenericJavaType("Ljava/util/List<Ljava/lang/String;>;extra"))
    }

    @Test fun parseMethodGenericJavaTypesHandlesTypeVarsPrimitivesArraysWildcardsAndInvalid() {
        assertEquals(
            listOf("java.lang.String", "java.util.Locale") to "T",
            ClassCodeGenerator.parseMethodGenericJavaTypes("(Ljava/lang/String;Ljava/util/Locale;)TT;")
        )
        assertEquals(
            listOf("T", "java.util.Locale") to "java.lang.String",
            ClassCodeGenerator.parseMethodGenericJavaTypes("(TT;Ljava/util/Locale;)Ljava/lang/String;")
        )
        assertEquals(
            listOf("C") to "void",
            ClassCodeGenerator.parseMethodGenericJavaTypes("(TC;)V")
        )
        assertEquals(
            listOf(
                "java.util.List<? extends R>",
                "java.util.Map<java.lang.String, ?>",
                "java.util.function.Consumer<? super R>",
                "int[]",
                "java.lang.String[][]",
                "byte", "char", "short", "int", "long", "float", "double"
            ) to "boolean",
            ClassCodeGenerator.parseMethodGenericJavaTypes(
                "<R:Ljava/lang/Number;>(Ljava/util/List<+TR;>;Ljava/util/Map<Ljava/lang/String;*>;Ljava/util/function/Consumer<-TR;>;[I[[Ljava/lang/String;BCSIJFD)Z"
            )
        )

        assertNull(ClassCodeGenerator.parseMethodGenericJavaTypes(""))
        assertNull(ClassCodeGenerator.parseMethodGenericJavaTypes("()"))
        assertNull(ClassCodeGenerator.parseMethodGenericJavaTypes("TT;"))
        assertNull(ClassCodeGenerator.parseMethodGenericJavaTypes("(Ljava/lang/String)V"))
        assertNull(ClassCodeGenerator.parseMethodGenericJavaTypes("(Q)V"))
    }

    @Test fun specializeBridgeMethodSpecializesReturnTypeAndCastsNonNullReturns() {
        val erasedParse = """
            public java.lang.Object parse(java.lang.String arg0, java.util.Locale arg1) {
                if (arg0 == null) {
                    return null;
                }
                java.lang.Object found = findPetType(arg0);
                return found;
            }
        """.trimIndent()

        val specialized = ClassCodeGenerator.specializeBridgeMethod(
            code = erasedParse,
            name = "parse",
            erasedParams = listOf("java.lang.String", "java.util.Locale"),
            erasedRet = "java.lang.Object",
            realParams = listOf("java.lang.String", "java.util.Locale"),
            realRet = "org.springframework.samples.petclinic.owner.PetType"
        )
        val expected = """
            public org.springframework.samples.petclinic.owner.PetType parse(java.lang.String arg0, java.util.Locale arg1) {
                if (arg0 == null) {
                    return null;
                }
                java.lang.Object found = findPetType(arg0);
                return ((org.springframework.samples.petclinic.owner.PetType) (found));
            }
        """.trimIndent()
        assertEquals(expected, specialized)

        // Zero-arg bridge method specializing return type (e.g. Supplier<Owner>.get())
        val zeroArg = """
                public java.lang.Object get() {
                    return this.cached;
                }
        """.trimIndent()
        val zeroArgSpecialized = ClassCodeGenerator.specializeBridgeMethod(
            code = zeroArg,
            name = "get",
            erasedParams = emptyList(),
            erasedRet = "java.lang.Object",
            realParams = emptyList(),
            realRet = "org.springframework.samples.petclinic.owner.Owner"
        )
        assertTrue(zeroArgSpecialized.contains("public org.springframework.samples.petclinic.owner.Owner get()"))
        assertTrue(zeroArgSpecialized.contains("return ((org.springframework.samples.petclinic.owner.Owner) (this.cached));"))
    }

    @Test fun specializeBridgeMethodSpecializesParametersAndHandlesVoidAndMismatch() {
        val erasedPrint = """
            public java.lang.String print(java.lang.Object arg0, java.util.Locale arg1) {
                java.lang.String name = arg0.toString();
                return name;
            }
        """.trimIndent()
        val specializedPrint = ClassCodeGenerator.specializeBridgeMethod(
            code = erasedPrint,
            name = "print",
            erasedParams = listOf("java.lang.Object", "java.util.Locale"),
            erasedRet = "java.lang.String",
            realParams = listOf("org.springframework.samples.petclinic.owner.PetType", "java.util.Locale"),
            realRet = "java.lang.String"
        )
        assertEquals(
            """
                public java.lang.String print(org.springframework.samples.petclinic.owner.PetType arg0, java.util.Locale arg1) {
                    java.lang.String name = arg0.toString();
                    return name;
                }
            """.trimIndent(),
            specializedPrint
        )

        // Void method parameter specialization (e.g. ApplicationContextInitializer.initialize)
        val erasedInit = """
            public void initialize(org.springframework.context.ConfigurableApplicationContext arg0) {
                registerBeans(arg0);
            }
        """.trimIndent()
        val specializedInit = ClassCodeGenerator.specializeBridgeMethod(
            code = erasedInit,
            name = "initialize",
            erasedParams = listOf("org.springframework.context.ConfigurableApplicationContext"),
            erasedRet = "void",
            realParams = listOf("org.springframework.context.support.GenericApplicationContext"),
            realRet = "void"
        )
        assertTrue(
            specializedInit.startsWith(
                "public void initialize(org.springframework.context.support.GenericApplicationContext arg0)"
            )
        )

        // Simultaneous parameter and return specialization
        val erasedConvert = """
            protected java.lang.Object convert(java.lang.Object source) {
                if (source == null) {
                    return null;
                }
                return parseValue(source);
            }
        """.trimIndent()
        val specializedConvert = ClassCodeGenerator.specializeBridgeMethod(
            code = erasedConvert,
            name = "convert",
            erasedParams = listOf("java.lang.Object"),
            erasedRet = "java.lang.Object",
            realParams = listOf("java.lang.String"),
            realRet = "java.lang.Integer"
        )
        assertTrue(specializedConvert.contains("protected java.lang.Integer convert(java.lang.String source)"))
        assertTrue(specializedConvert.contains("return null;"))
        assertTrue(specializedConvert.contains("return ((java.lang.Integer) (parseValue(source)));"))

        // Arity mismatch leaves the method header untouched
        val unchanged = ClassCodeGenerator.specializeBridgeMethod(
            code = "public void initialize(java.lang.Object a) {}",
            name = "initialize",
            erasedParams = listOf("java.lang.Object", "java.lang.Object"),
            erasedRet = "void",
            realParams = listOf("java.lang.String", "java.lang.String"),
            realRet = "void"
        )
        assertEquals("public void initialize(java.lang.Object a) {}", unchanged)
    }

    @Test fun reflectedMethodAccessRewritesZeroArgVisibilityAndMasksNonAccessModifiers() {
        // Add public to package-private method
        assertEquals(
            "public void init() {}",
            ClassCodeGenerator.reflectedMethodAccess("void init() {}", "init", Modifier.PUBLIC)
        )
        // Replace private with protected, masking out FINAL/SYNCHRONIZED/STATIC bits
        assertEquals(
            "    protected java.lang.String[] getTags() {}",
            ClassCodeGenerator.reflectedMethodAccess(
                "    private java.lang.String[] getTags() {}",
                "getTags",
                Modifier.PROTECTED or Modifier.FINAL or Modifier.SYNCHRONIZED or Modifier.STATIC
            )
        )
        // Strip modifier to package-private when access bits (modifiers & 7) are 0
        assertEquals(
            "demo.Outer\$Inner build() {}",
            ClassCodeGenerator.reflectedMethodAccess("public demo.Outer\$Inner build() {}", "build", Modifier.FINAL)
        )
        // Cross-package promotion pattern forces public even if reflected modifier was private
        val promoted = (Modifier.PRIVATE and (Modifier.PRIVATE or Modifier.PROTECTED).inv()) or Modifier.PUBLIC
        assertEquals(
            "public int size() {}",
            ClassCodeGenerator.reflectedMethodAccess("private int size() {}", "size", promoted)
        )
        // Methods with arguments and unrelated names remain unchanged
        assertEquals(
            "void init(int x) {}",
            ClassCodeGenerator.reflectedMethodAccess("void init(int x) {}", "init", Modifier.PUBLIC)
        )
        assertEquals(
            "private void other() {}",
            ClassCodeGenerator.reflectedMethodAccess("private void other() {}", "init", Modifier.PUBLIC)
        )
    }

    // ---------------------------------------------------------------- ProgramFacts

    @Test fun programFactsRecordsAndReplaysInlinedBeanFactoriesIdempotently() {
        val facts = freshProgramFacts()
        val owner = "org.springframework.samples.petclinic.system.CacheConfiguration"
        val factoryMethod = "petclinicCacheConfigurationCustomizer"
        val allocClass = "org.springframework.samples.petclinic.system.CacheConfiguration\$\$Lambda\$1"

        assertNull(facts.inlinedBeanFactory(owner, factoryMethod))

        facts.beginRound()
        facts.recordInlinedBeanFactory(owner, factoryMethod, allocClass, 16L)
        assertTrue(facts.changed)
        assertEquals(
            ProgramFacts.InlinedBeanFactory(owner, factoryMethod, allocClass, 16L),
            facts.inlinedBeanFactory(owner, factoryMethod)
        )

        // Re-recording the exact same fact is idempotent and does not trigger another fixed-point round
        facts.beginRound()
        facts.recordInlinedBeanFactory(owner, factoryMethod, allocClass, 16L)
        assertFalse(facts.changed)
        assertEquals(
            ProgramFacts.InlinedBeanFactory(owner, factoryMethod, allocClass, 16L),
            facts.inlinedBeanFactory(owner, factoryMethod)
        )

        // Null thisFieldOffset (stateless bean factory) and distinct keys are tracked independently
        facts.beginRound()
        facts.recordInlinedBeanFactory(owner, "statelessBean", "demo.StatelessBean", null)
        assertTrue(facts.changed)
        assertEquals(
            ProgramFacts.InlinedBeanFactory(owner, "statelessBean", "demo.StatelessBean", null),
            facts.inlinedBeanFactory(owner, "statelessBean")
        )
        assertEquals(
            ProgramFacts.InlinedBeanFactory(owner, factoryMethod, allocClass, 16L),
            facts.inlinedBeanFactory(owner, factoryMethod)
        )

        facts.beginRound()
        facts.recordInlinedBeanFactory("demo.OtherConfig", factoryMethod, "demo.OtherBean", 24L)
        assertTrue(facts.changed)
        assertEquals(
            ProgramFacts.InlinedBeanFactory("demo.OtherConfig", factoryMethod, "demo.OtherBean", 24L),
            facts.inlinedBeanFactory("demo.OtherConfig", factoryMethod)
        )
    }

    @Test fun programFactsPoisonsConflictingInlinedBeanFactoriesFailClosedWithoutOscillation() {
        val facts = freshProgramFacts()
        val owner = "demo.BeanConfig"

        // Conflict on allocated class poisons to null
        facts.beginRound()
        facts.recordInlinedBeanFactory(owner, "service", "demo.ServiceA", 16L)
        assertTrue(facts.changed)
        facts.beginRound()
        facts.recordInlinedBeanFactory(owner, "service", "demo.ServiceB", 16L)
        assertTrue(facts.changed)
        assertNull(facts.inlinedBeanFactory(owner, "service"))

        // Once poisoned, subsequent recordings (even with original values) stay null and do not flip changed
        facts.beginRound()
        facts.recordInlinedBeanFactory(owner, "service", "demo.ServiceA", 16L)
        assertFalse(facts.changed)
        assertNull(facts.inlinedBeanFactory(owner, "service"))

        // Conflict on thisFieldOffset (16L vs 24L) poisons to null
        facts.beginRound()
        facts.recordInlinedBeanFactory(owner, "offsetConflict", "demo.ServiceC", 16L)
        facts.beginRound()
        facts.recordInlinedBeanFactory(owner, "offsetConflict", "demo.ServiceC", 24L)
        assertTrue(facts.changed)
        assertNull(facts.inlinedBeanFactory(owner, "offsetConflict"))

        // Conflict on thisFieldOffset (non-null vs null) poisons to null
        facts.beginRound()
        facts.recordInlinedBeanFactory(owner, "nullOffsetConflict", "demo.ServiceD", 16L)
        facts.beginRound()
        facts.recordInlinedBeanFactory(owner, "nullOffsetConflict", "demo.ServiceD", null)
        assertTrue(facts.changed)
        assertNull(facts.inlinedBeanFactory(owner, "nullOffsetConflict"))

        // Re-observing after poisoning stays stable
        facts.beginRound()
        facts.recordInlinedBeanFactory(owner, "nullOffsetConflict", "demo.ServiceD", 16L)
        assertFalse(facts.changed)
        assertNull(facts.inlinedBeanFactory(owner, "nullOffsetConflict"))
    }

    // ---------------------------------------------------------------- PureRegions.CanonicalInputs

    @Test fun canonicalInputsDefaultTrailingLambdaStopsAtLoadsAndExpandsWithExpandBlock() {
        val headBlock = 0x1000L
        val otherBlock = 0x2000L
        val ptr = Expr.Entry(Loc.Reg("rdi"), 8)
        val fieldAddr = Expr.Binary(BinOp.ADD, ptr, Expr.Const(12, 8), 8)

        val headLoad = ssaVal(1, headBlock, width = 4).apply { def = Expr.Load(fieldAddr, 4) }
        val headZextLoad = ssaVal(2, headBlock, width = 8).apply {
            def = Expr.Ext(Expr.Load(fieldAddr, 4), signed = false, width = 8)
        }
        val headSextLoad = ssaVal(3, headBlock, width = 8).apply {
            def = Expr.Ext(Expr.Load(fieldAddr, 4), signed = true, width = 8)
        }
        val otherLoad = ssaVal(4, otherBlock, width = 4).apply { def = Expr.Load(fieldAddr, 4) }
        val otherZextLoad = ssaVal(5, otherBlock, width = 8).apply {
            def = Expr.Ext(Expr.Load(fieldAddr, 4), signed = false, width = 8)
        }
        val headCall = ssaVal(6, headBlock, width = 8).apply {
            def = Expr.CallResult(CallSite(headBlock + 8, target = 0x3000L, indirect = null), Loc.Reg("rax"), 8)
        }
        val headUndefined = ssaVal(7, headBlock, width = 8) // def == null

        // Default expandBlock = null via trailing lambda syntax: loads and unsigned zext-loads stop at Leaf
        val defaultInputs = PureRegions.CanonicalInputs { (it as? Expr.Const)?.value }
        assertEquals(PureRegions.Canon.Leaf(headLoad), defaultInputs.canon(headLoad))
        assertEquals(PureRegions.Canon.Leaf(headZextLoad), defaultInputs.canon(headZextLoad))
        assertEquals(PureRegions.Canon.Def(headSextLoad), defaultInputs.canon(headSextLoad))
        assertEquals(PureRegions.Canon.Leaf(otherLoad), defaultInputs.canon(otherLoad))
        assertEquals(PureRegions.Canon.Leaf(otherZextLoad), defaultInputs.canon(otherZextLoad))

        // With expandBlock = headBlock (both named-arg and positional trailing-lambda forms):
        // loads and unsigned zext-loads in headBlock expand to Def; other blocks, CallResult, and null def stay Leaf
        for (inputs in listOf(
            PureRegions.CanonicalInputs(expandBlock = headBlock) { (it as? Expr.Const)?.value },
            PureRegions.CanonicalInputs(headBlock) { (it as? Expr.Const)?.value }
        )) {
            assertEquals(PureRegions.Canon.Def(headLoad), inputs.canon(headLoad))
            assertEquals(PureRegions.Canon.Def(headZextLoad), inputs.canon(headZextLoad))
            assertEquals(PureRegions.Canon.Def(headSextLoad), inputs.canon(headSextLoad))
            assertEquals(PureRegions.Canon.Leaf(otherLoad), inputs.canon(otherLoad))
            assertEquals(PureRegions.Canon.Leaf(otherZextLoad), inputs.canon(otherZextLoad))
            assertEquals(PureRegions.Canon.Leaf(headCall), inputs.canon(headCall))
            assertEquals(PureRegions.Canon.Leaf(headUndefined), inputs.canon(headUndefined))
        }
    }

    @Test fun canonicalInputsPropagatesExpandedHeadBlockLoadsThroughUsesAndPhis() {
        val headBlock = 0x1000L
        val otherBlock = 0x2000L
        val ptr = Expr.Entry(Loc.Reg("rdi"), 8)
        val headLoad = ssaVal(1, headBlock, width = 4).apply { def = Expr.Load(ptr, 4) }
        val otherLoad = ssaVal(2, otherBlock, width = 4).apply { def = Expr.Load(ptr, 4) }

        val copyInOther = ssaVal(3, otherBlock, width = 4).apply { def = Expr.Use(headLoad) }
        val unifiedPhi = ssaVal(4, otherBlock, width = 4).apply {
            phiInputs = mutableMapOf(headBlock to Expr.Use(headLoad), otherBlock to Expr.Use(copyInOther))
        }
        val conflictingPhi = ssaVal(5, otherBlock, width = 4).apply {
            phiInputs = mutableMapOf(headBlock to Expr.Use(headLoad), otherBlock to Expr.Use(otherLoad))
        }
        val r14Entry = Expr.Entry(Loc.Reg("r14"), 8)
        val rdiEntry = Expr.Entry(Loc.Reg("rdi"), 8)
        val r14Phi = ssaVal(6, otherBlock, width = 8).apply {
            phiInputs = mutableMapOf(headBlock to r14Entry, otherBlock to Expr.Const(0x100000L, 8))
        }
        val rdiPhi = ssaVal(7, otherBlock, width = 8).apply {
            phiInputs = mutableMapOf(headBlock to rdiEntry)
        }

        val inputs = PureRegions.CanonicalInputs(expandBlock = headBlock) { expr ->
            when (expr) {
                is Expr.Const -> expr.value
                is Expr.Entry -> if (expr.loc == Loc.Reg("r14")) 0x100000L else null
                else -> null
            }
        }
        assertEquals(PureRegions.Canon.Def(headLoad), inputs.canon(copyInOther))
        assertEquals(PureRegions.Canon.Def(headLoad), inputs.canon(unifiedPhi))
        assertEquals(PureRegions.Canon.Leaf(conflictingPhi), inputs.canon(conflictingPhi))
        assertEquals(PureRegions.Canon.Const(0x100000L), inputs.canon(r14Phi))
        assertEquals(PureRegions.Canon.Leaf(rdiEntry), inputs.canon(rdiPhi))
    }

    // ---------------------------------------------------------------- DependencyResolver

    @Test fun resolveEffectivePomEnforcesDirectAndFirstImportedBomPrecedence() {
        val parentPom = tempDir.resolve("parent-1.0.0.pom")
        Files.writeString(
            parentPom,
            """
            <project>
              <groupId>org.example</groupId>
              <artifactId>parent</artifactId>
              <version>1.0.0</version>
              <properties>
                <shared.ver>1.0.0</shared.ver>
              </properties>
              <dependencyManagement>
                <dependencies>
                  <dependency>
                    <groupId>org.example</groupId>
                    <artifactId>lib-direct-before</artifactId>
                    <version>${'$'}{shared.ver}</version>
                  </dependency>
                  <dependency>
                    <groupId>org.example</groupId>
                    <artifactId>lib-parent-only</artifactId>
                    <version>1.0.1</version>
                  </dependency>
                </dependencies>
              </dependencyManagement>
            </project>
            """.trimIndent()
        )

        val bomFirst = tempDir.resolve("bom-first-1.0.0.pom")
        Files.writeString(
            bomFirst,
            """
            <project>
              <groupId>org.example</groupId>
              <artifactId>bom-first</artifactId>
              <version>1.0.0</version>
              <dependencyManagement>
                <dependencies>
                  <dependency>
                    <groupId>org.example</groupId>
                    <artifactId>lib-direct-before</artifactId>
                    <version>1.5.0</version>
                  </dependency>
                  <dependency>
                    <groupId>org.example</groupId>
                    <artifactId>lib-direct-after</artifactId>
                    <version>1.6.0</version>
                  </dependency>
                  <dependency>
                    <groupId>org.example</groupId>
                    <artifactId>lib-bom-order</artifactId>
                    <version>3.1.0</version>
                  </dependency>
                  <dependency>
                    <groupId>org.example</groupId>
                    <artifactId>lib-bom1-only</artifactId>
                    <version>4.0.0</version>
                  </dependency>
                  <dependency>
                    <groupId>org.example</groupId>
                    <artifactId>lib-parent-only</artifactId>
                    <version>9.0.0</version>
                  </dependency>
                </dependencies>
              </dependencyManagement>
            </project>
            """.trimIndent()
        )

        val bomSecond = tempDir.resolve("bom-second-1.0.0.pom")
        Files.writeString(
            bomSecond,
            """
            <project>
              <groupId>org.example</groupId>
              <artifactId>bom-second</artifactId>
              <version>1.0.0</version>
              <dependencyManagement>
                <dependencies>
                  <dependency>
                    <groupId>org.example</groupId>
                    <artifactId>lib-bom-order</artifactId>
                    <version>3.9.0</version>
                  </dependency>
                  <dependency>
                    <groupId>org.example</groupId>
                    <artifactId>lib-bom2-only</artifactId>
                    <version>5.0.0</version>
                  </dependency>
                </dependencies>
              </dependencyManagement>
            </project>
            """.trimIndent()
        )

        val appBom = tempDir.resolve("app-bom-2.0.0.pom")
        Files.writeString(
            appBom,
            """
            <project>
              <parent>
                <groupId>org.example</groupId>
                <artifactId>parent</artifactId>
                <version>1.0.0</version>
              </parent>
              <artifactId>app-bom</artifactId>
              <version>2.0.0</version>
              <properties>
                <shared.ver>2.0.0</shared.ver>
              </properties>
              <dependencyManagement>
                <dependencies>
                  <dependency>
                    <groupId>org.example</groupId>
                    <artifactId>lib-direct-before</artifactId>
                    <version>${'$'}{shared.ver}</version>
                  </dependency>
                  <dependency>
                    <groupId>org.example</groupId>
                    <artifactId>bom-first</artifactId>
                    <version>1.0.0</version>
                    <type>pom</type>
                    <scope>import</scope>
                  </dependency>
                  <dependency>
                    <groupId>org.example</groupId>
                    <artifactId>bom-second</artifactId>
                    <version>1.0.0</version>
                    <type>pom</type>
                    <scope>import</scope>
                  </dependency>
                  <dependency>
                    <groupId>org.example</groupId>
                    <artifactId>lib-direct-after</artifactId>
                    <version>2.5.0</version>
                  </dependency>
                </dependencies>
              </dependencyManagement>
              <dependencies>
                <dependency><groupId>org.example</groupId><artifactId>lib-direct-before</artifactId></dependency>
                <dependency><groupId>org.example</groupId><artifactId>lib-direct-after</artifactId></dependency>
                <dependency><groupId>org.example</groupId><artifactId>lib-bom-order</artifactId></dependency>
                <dependency><groupId>org.example</groupId><artifactId>lib-bom1-only</artifactId></dependency>
                <dependency><groupId>org.example</groupId><artifactId>lib-bom2-only</artifactId></dependency>
                <dependency><groupId>org.example</groupId><artifactId>lib-parent-only</artifactId></dependency>
                <dependency><groupId>org.example</groupId><artifactId>lib-explicit</artifactId><version>7.7.7</version></dependency>
              </dependencies>
            </project>
            """.trimIndent()
        )

        val parentCoord = DependencyResolver.MavenCoord("org.example", "parent", "1.0.0")
        val bom1Coord = DependencyResolver.MavenCoord("org.example", "bom-first", "1.0.0")
        val bom2Coord = DependencyResolver.MavenCoord("org.example", "bom-second", "1.0.0")
        val appCoord = DependencyResolver.MavenCoord("org.example", "app-bom", "2.0.0")

        val eff = assertNotNull(
            DependencyResolver.resolveEffectivePom(
                pomPath = appBom,
                coordHint = appCoord,
                pomByCoord = mapOf(
                    parentCoord to parentPom,
                    bom1Coord to bomFirst,
                    bom2Coord to bomSecond,
                    appCoord to appBom
                )
            )
        )

        // Direct dependencyManagement wins over both parent and imported BOM (whether declared before or after import)
        assertEquals("2.0.0", eff.managedVersions["org.example:lib-direct-before"])
        assertEquals("2.5.0", eff.managedVersions["org.example:lib-direct-after"])
        // First imported BOM wins over second imported BOM
        assertEquals("3.1.0", eff.managedVersions["org.example:lib-bom-order"])
        // Parent managed entry is preserved over imported BOMs via putIfAbsent
        assertEquals("1.0.1", eff.managedVersions["org.example:lib-parent-only"])
        // Disjoint entries from both imported BOMs are merged
        assertEquals("4.0.0", eff.managedVersions["org.example:lib-bom1-only"])
        assertEquals("5.0.0", eff.managedVersions["org.example:lib-bom2-only"])

        // Direct dependencies with omitted versions inherit effective managed versions; explicit version is preserved
        val depVerByGa = eff.dependencies.associate { it.ga to it.version }
        assertEquals("2.0.0", depVerByGa["org.example:lib-direct-before"])
        assertEquals("2.5.0", depVerByGa["org.example:lib-direct-after"])
        assertEquals("3.1.0", depVerByGa["org.example:lib-bom-order"])
        assertEquals("4.0.0", depVerByGa["org.example:lib-bom1-only"])
        assertEquals("5.0.0", depVerByGa["org.example:lib-bom2-only"])
        assertEquals("1.0.1", depVerByGa["org.example:lib-parent-only"])
        assertEquals("7.7.7", depVerByGa["org.example:lib-explicit"])
    }

    @Test fun resolveEffectivePomHandlesNestedImportsInterpolationExclusionsAndCycles() {
        val leafBom = tempDir.resolve("leaf-bom-1.0.0.pom")
        Files.writeString(
            leafBom,
            """
            <project>
              <groupId>org.example</groupId>
              <artifactId>leaf-bom</artifactId>
              <version>1.0.0</version>
              <properties>
                <a.ver>${'$'}{b.ver}</a.ver>
                <b.ver>2.19.2</b.ver>
              </properties>
              <dependencyManagement>
                <dependencies>
                  <dependency>
                    <groupId>com.fasterxml.jackson.core</groupId>
                    <artifactId>jackson-annotations</artifactId>
                    <version>${'$'}{a.ver}</version>
                  </dependency>
                  <dependency>
                    <groupId>org.example</groupId>
                    <artifactId>self-versioned</artifactId>
                    <version>${'$'}{project.version}</version>
                  </dependency>
                </dependencies>
              </dependencyManagement>
            </project>
            """.trimIndent()
        )

        val midPom = tempDir.resolve("mid-lib-3.5.6.pom")
        Files.writeString(
            midPom,
            """
            <project>
              <parent>
                <groupId>org.example</groupId>
                <artifactId>leaf-bom</artifactId>
                <version>1.0.0</version>
              </parent>
              <artifactId>mid-lib</artifactId>
              <version>3.5.6</version>
              <dependencies>
                <dependency>
                  <groupId>com.fasterxml.jackson.core</groupId>
                  <artifactId>jackson-annotations</artifactId>
                  <scope>runtime</scope>
                  <optional>true</optional>
                  <classifier>jdk15</classifier>
                  <exclusions>
                    <exclusion>
                      <groupId>commons-logging</groupId>
                      <artifactId>commons-logging</artifactId>
                    </exclusion>
                  </exclusions>
                </dependency>
                <dependency>
                  <groupId>org.example</groupId>
                  <artifactId>parent-ver-ref</artifactId>
                  <version>${'$'}{project.parent.version}</version>
                </dependency>
              </dependencies>
            </project>
            """.trimIndent()
        )

        val leafCoord = DependencyResolver.MavenCoord("org.example", "leaf-bom", "1.0.0")
        val midCoord = DependencyResolver.MavenCoord("org.example", "mid-lib", "3.5.6")

        // parsePom inherits groupId from parent when omitted
        val rawMid = assertNotNull(DependencyResolver.parsePom(midPom))
        assertEquals(midCoord, rawMid.coord)
        assertEquals(leafCoord, rawMid.parent)

        val effMid = assertNotNull(
            DependencyResolver.resolveEffectivePom(
                pomPath = midPom,
                coordHint = midCoord,
                pomByCoord = mapOf(leafCoord to leafBom, midCoord to midPom)
            )
        )
        assertEquals("2.19.2", effMid.managedVersions["com.fasterxml.jackson.core:jackson-annotations"])
        assertEquals("1.0.0", effMid.managedVersions["org.example:self-versioned"])

        val jacksonDep = effMid.dependencies.single { it.ga == "com.fasterxml.jackson.core:jackson-annotations" }
        assertEquals("2.19.2", jacksonDep.version)
        assertEquals("runtime", jacksonDep.scope)
        assertTrue(jacksonDep.optional)
        assertEquals("jdk15", jacksonDep.classifier)
        assertEquals(setOf("commons-logging:commons-logging"), jacksonDep.exclusions)

        val parentRefDep = effMid.dependencies.single { it.ga == "org.example:parent-ver-ref" }
        assertEquals("1.0.0", parentRefDep.version)

        // Cyclic BOM import terminates cleanly without StackOverflowError
        val cycA = tempDir.resolve("cyc-a-1.0.0.pom")
        val cycB = tempDir.resolve("cyc-b-1.0.0.pom")
        Files.writeString(
            cycA,
            """
            <project>
              <groupId>org.example</groupId><artifactId>cyc-a</artifactId><version>1.0.0</version>
              <dependencyManagement><dependencies>
                <dependency><groupId>org.example</groupId><artifactId>cyc-b</artifactId><version>1.0.0</version><type>pom</type><scope>import</scope></dependency>
                <dependency><groupId>org.example</groupId><artifactId>ok-lib</artifactId><version>1.2.3</version></dependency>
              </dependencies></dependencyManagement>
            </project>
            """.trimIndent()
        )
        Files.writeString(
            cycB,
            """
            <project>
              <groupId>org.example</groupId><artifactId>cyc-b</artifactId><version>1.0.0</version>
              <dependencyManagement><dependencies>
                <dependency><groupId>org.example</groupId><artifactId>cyc-a</artifactId><version>1.0.0</version><type>pom</type><scope>import</scope></dependency>
              </dependencies></dependencyManagement>
            </project>
            """.trimIndent()
        )
        val cycACoord = DependencyResolver.MavenCoord("org.example", "cyc-a", "1.0.0")
        val cycBCoord = DependencyResolver.MavenCoord("org.example", "cyc-b", "1.0.0")
        val effCyc = assertNotNull(
            DependencyResolver.resolveEffectivePom(
                pomPath = cycA,
                coordHint = cycACoord,
                pomByCoord = mapOf(cycACoord to cycA, cycBCoord to cycB)
            )
        )
        assertEquals("1.2.3", effCyc.managedVersions["org.example:ok-lib"])

        // Direct interpolate helper stops on unresolved placeholders without looping
        assertEquals("1.2.3", DependencyResolver.interpolate("${'$'}{x}", mapOf("x" to "${'$'}{y}", "y" to "1.2.3")))
        assertEquals("${'$'}{missing}", DependencyResolver.interpolate("${'$'}{missing}", emptyMap()))
    }

    @Test fun verifyJarAcceptsInheritedZeroLineMethodsAndRejectsLineOrMissingMethodConflicts() {
        val srcDir = Files.createDirectories(tempDir.resolve("src"))
        val classesDir = Files.createDirectories(tempDir.resolve("classes"))
        val baseSrc = srcDir.resolve("demo/BaseService.java").toFile().apply {
            parentFile.mkdirs()
            writeText(
                """
                package demo;
                public class BaseService {
                    public String baseOp() {
                        return "base";
                    }
                }
                """.trimIndent()
            )
        }
        val subSrc = srcDir.resolve("demo/SubService.java").toFile().apply {
            parentFile.mkdirs()
            writeText(
                """
                package demo;
                public class SubService extends BaseService {
                    public String subOp() {
                        return baseOp();
                    }
                }
                """.trimIndent()
            )
        }
        val errors = ByteArrayOutputStream()
        assertEquals(
            0,
            ToolProvider.getSystemJavaCompiler().run(
                null, null, errors, "-g", "-proc:none", "-d", classesDir.toString(), baseSrc.path, subSrc.path
            ),
            errors.toString()
        )

        val jarPath = tempDir.resolve("service-1.0.0.jar")
        JarOutputStream(Files.newOutputStream(jarPath)).use { jos ->
            for (rel in listOf("demo/BaseService.class", "demo/SubService.class")) {
                jos.putNextEntry(JarEntry(rel))
                jos.write(Files.readAllBytes(classesDir.resolve(rel)))
                jos.closeEntry()
            }
        }

        val subInfo = PlatformBytecode.readClass(Files.readAllBytes(classesDir.resolve("demo/SubService.class")))
        val subOpLine = subInfo.methods.single { it.name == "subOp" }.sourceLines.first()
        val coord = DependencyResolver.MavenCoord("demo", "service", "1.0.0")
        val jarClasses = setOf("demo.BaseService", "demo.SubService")

        // Inherited zero-line method (`baseOp` from BaseService) + Object method (`toString`) pass
        val inheritedOkFp = DependencyInference.BinaryFingerprint(
            mainClassOwner = null,
            classes = mapOf(
                "demo.SubService" to DependencyInference.ClassFingerprint(
                    className = "demo.SubService",
                    superName = "demo.BaseService",
                    isInterface = false,
                    interfaces = emptySet(),
                    methodNames = setOf("subOp", "baseOp", "toString"),
                    methodLines = mapOf("subOp" to setOf(subOpLine))
                )
            )
        )
        val okRes = DependencyResolver.verifyJar(jarPath, coord, jarClasses, inheritedOkFp)
        assertTrue(okRes.passed, "Expected inherited zero-line method to pass, got: ${okRes.conflicts}")
        assertEquals(1, okRes.verifiedMethods)
        assertEquals(1, okRes.verifiedLines)

        // Positive line numbers attributed to a non-declared inherited method fail closed
        val inheritedWithLineFp = DependencyInference.BinaryFingerprint(
            mainClassOwner = null,
            classes = mapOf(
                "demo.SubService" to inheritedOkFp.classes.getValue("demo.SubService").copy(
                    methodLines = mapOf("subOp" to setOf(subOpLine), "baseOp" to setOf(99))
                )
            )
        )
        val badInheritedRes = DependencyResolver.verifyJar(jarPath, coord, jarClasses, inheritedWithLineFp)
        assertFalse(badInheritedRes.passed)
        assertTrue(badInheritedRes.conflicts.any { "missing method: demo.SubService.baseOp" in it })

        // Unrelated missing method fails closed even with 0 observed lines
        val missingFp = DependencyInference.BinaryFingerprint(
            mainClassOwner = null,
            classes = mapOf(
                "demo.SubService" to inheritedOkFp.classes.getValue("demo.SubService").copy(
                    methodNames = setOf("subOp", "ghostOp")
                )
            )
        )
        val missingRes = DependencyResolver.verifyJar(jarPath, coord, jarClasses, missingFp)
        assertFalse(missingRes.passed)
        assertTrue(missingRes.conflicts.any { "missing method: demo.SubService.ghostOp" in it })
    }
}
