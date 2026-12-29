package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.codegen.PlatformBytecode
import io.vlinx.image.analyzer.core.*
import org.junit.jupiter.api.Test
import org.junit.jupiter.api.io.TempDir
import java.io.ByteArrayOutputStream
import java.nio.file.Files
import java.nio.file.Path
import javax.tools.ToolProvider
import kotlin.test.*

class RegistrationInferenceTest {
    @TempDir lateinit var directory: Path

    @Test fun extractsAndMatchesEqualsTailFieldsBeforeSuperCall() {
        val sources = mapOf(
            "demo/Base.java" to """
                package demo;
                public class Base {
                    private String tag;
                    @Override public boolean equals(Object o) {
                        return this == o || (o instanceof Base b && java.util.Objects.equals(tag, b.tag));
                    }
                }
            """.trimIndent(),
            "demo/Child.java" to """
                package demo;
                public class Child extends Base {
                    private String name;
                    private boolean flagA;
                    private boolean flagB;
                    private int role;
                    @Override public boolean equals(Object o) {
                        if (this == o) return true;
                        if (!(o instanceof Child c)) return false;
                        return java.util.Objects.equals(name, c.name)
                            && this.flagA == c.flagA
                            && this.flagB == c.flagB
                            && this.role == c.role
                            && super.equals(o);
                    }
                }
            """.trimIndent()
        )
        val srcFiles = sources.map { (name, text) ->
            directory.resolve(name).toFile().also { it.parentFile.mkdirs(); it.writeText(text) }
        }
        val errors = ByteArrayOutputStream()
        assertEquals(0, ToolProvider.getSystemJavaCompiler().run(null, null, errors,
            "-proc:none", "-d", directory.toString(), *srcFiles.map { it.path }.toTypedArray()), errors.toString())

        val info = PlatformBytecode.readClass(Files.readAllBytes(directory.resolve("demo/Child.class")))
        val eqMethod = info.methods.single { it.name == "equals" && it.descriptor == "(Ljava/lang/Object;)Z" }
        val (anchor, tail) = assertNotNull(RuntimeDependencyFields.equalsTailFields("demo.Child", eqMethod) { sub, sup ->
            sub == sup || (sub == "demo.Child" && sup == "demo.Base")
        })
        assertEquals("demo.Base", anchor.owner)
        assertEquals(listOf("flagA" to "Z", "flagB" to "Z", "role" to "I"), tail.map { it.name to it.descriptor })

        // Build matching SSA chain: [call Objects.equals] -> [+89 w=1] -> [+90 w=1] -> [+76 w=4] -> [call super.equals]
        val ssa = buildEqualsTailSsa(
            comparisons = listOf(Triple(89L, 1, Cc.E), Triple(90L, 1, Cc.E), Triple(76L, 4, Cc.E)),
            includePriorCall = true
        )
        val matched = assertNotNull(RuntimeDependencyFields.matchEqualsTailInSsa(ssa, tail) { it == 0x23e52a0L })
        assertEquals(listOf(89L to "flagA", 90L to "flagB", 76L to "role"), matched.map { it.first to it.second.name })
    }

    @Test fun rejectsAmbiguousBoundaryOrTruncatedEqualsTailComparisons() {
        val tail = listOf(
            PlatformBytecode.Member("demo.Child", "flagB", "Z"),
            PlatformBytecode.Member("demo.Child", "role", "I")
        )
        // Missing prior call stops only at an extra matching comparison -> fail closed!
        val withExtraCmp = buildEqualsTailSsa(
            comparisons = listOf(Triple(88L, 1, Cc.E), Triple(90L, 1, Cc.E), Triple(76L, 4, Cc.E)),
            includePriorCall = false
        )
        assertNull(RuntimeDependencyFields.matchEqualsTailInSsa(withExtraCmp, tail) { it == 0x23e52a0L })

        // Wrong width (width 1 for an I field) -> fail closed!
        val wrongWidth = buildEqualsTailSsa(
            comparisons = listOf(Triple(90L, 1, Cc.E), Triple(76L, 1, Cc.E)),
            includePriorCall = true
        )
        assertNull(RuntimeDependencyFields.matchEqualsTailInSsa(wrongWidth, tail) { it == 0x23e52a0L })

        // Inverted branch polarity (Cc.NE leading to super.equals) -> fail closed!
        val wrongPolarity = buildEqualsTailSsa(
            comparisons = listOf(Triple(90L, 1, Cc.E), Triple(76L, 4, Cc.NE)),
            includePriorCall = true
        )
        assertNull(RuntimeDependencyFields.matchEqualsTailInSsa(wrongPolarity, tail) { it == 0x23e52a0L })
    }

    @Test fun tracksCrossPackageSingletonsAndSignatureDependenciesInProgramFacts() {
        val access = ReconstructedMemberAccess()
        access.allocation("ext.Lam", "app.Reg")
        assertEquals("public ", access.allocationModifier("ext.Lam") { _, _ -> false })
        access.allocation("same.Lam", "same.Reg")
        assertEquals("", access.allocationModifier("same.Lam") { _, _ -> false })
    }

    private fun buildEqualsTailSsa(
        comparisons: List<Triple<Long, Int, Cc>>,
        includePriorCall: Boolean
    ): SsaFunction {
        val thisVal = SsaValue(1, Loc.Reg("rdi"), 8, 0x100L, 0x100L)
        val otherVal = SsaValue(2, Loc.Reg("rsi"), 8, 0x100L, 0x100L)
        val values = mutableListOf(thisVal, otherVal)
        val blocks = LinkedHashMap<Long, SsaBlock>()

        val retAddr = 0x900L
        val retBlk = SsaBlock(retAddr, emptyList())
        var nextId = 10
        var addr = 0x200L

        val entryAddr = 0x100L
        val entryBlk = SsaBlock(entryAddr, emptyList())
        if (includePriorCall) {
            entryBlk.stmts.add(Stmt.Call(entryAddr, CallSite(entryAddr, target = 0x264e3a0L, indirect = null)))
        }

        val cmpBlocks = comparisons.map { (offset, width, cc) ->
            val blkAddr = addr
            addr += 0x20L
            val blk = SsaBlock(blkAddr, emptyList())
            val l1 = Expr.Load(Expr.Binary(BinOp.ADD, Expr.Use(thisVal), Expr.Const(offset, 8), 8), width)
            val l2 = Expr.Load(Expr.Binary(BinOp.ADD, Expr.Use(otherVal), Expr.Const(offset, 8), 8), width)
            val lhs = if (width < 4) {
                val ext = SsaValue(nextId++, Loc.Reg("rax"), 8, blkAddr, blkAddr).apply {
                    def = Expr.Ext(Expr.Ext(l1, true, 4), false, 8)
                }
                values.add(ext)
                blk.stmts.add(Stmt.Assign(ext))
                Expr.Trunc(Expr.Use(ext), width)
            } else {
                val ext = SsaValue(nextId++, Loc.Reg("rax"), 8, blkAddr, blkAddr).apply {
                    def = Expr.Ext(l1, false, 8)
                }
                values.add(ext)
                blk.stmts.add(Stmt.Assign(ext))
                Expr.Trunc(Expr.Use(ext), 4)
            }
            val flags = SsaValue(nextId++, Loc.Reg("flags"), 8, blkAddr, blkAddr).apply {
                def = Expr.Flags(FlagKind.CMP, lhs, l2, width)
            }
            values.add(flags)
            blk.stmts.add(Stmt.Assign(flags))
            Triple(blk, flags, cc)
        }

        val callAddr = addr
        val callBlk = SsaBlock(callAddr, emptyList()).apply {
            stmts.add(Stmt.Call(callAddr, CallSite(callAddr, target = 0x23e52a0L, indirect = null)))
            stmts.add(Stmt.Return(callAddr + 4, emptyMap()))
        }

        val firstTarget = cmpBlocks.first().first.start
        entryBlk.succ.add(firstTarget)
        cmpBlocks.first().first.pred.add(entryAddr)
        blocks[entryAddr] = entryBlk

        for (i in cmpBlocks.indices) {
            val (blk, flags, cc) = cmpBlocks[i]
            val passTarget = if (i + 1 < cmpBlocks.size) cmpBlocks[i + 1].first.start else callAddr
            val failAddr = blk.start + 0x10L
            val failBlk = SsaBlock(failAddr, emptyList()).apply {
                val z = SsaValue(nextId++, Loc.Reg("rax"), 8, failAddr, failAddr).apply { def = Expr.Const(0, 8) }
                values.add(z)
                stmts.add(Stmt.Assign(z))
                stmts.add(Stmt.Return(failAddr + 4, emptyMap()))
            }
            blk.stmts.add(Stmt.Branch(blk.start + 8, Expr.Cond(cc, Expr.Use(flags)), passTarget, failAddr))
            blk.succ.add(passTarget); blk.succ.add(failAddr)
            failBlk.pred.add(blk.start)
            val passBlk = if (i + 1 < cmpBlocks.size) cmpBlocks[i + 1].first else callBlk
            passBlk.pred.add(blk.start)
            blocks[blk.start] = blk
            blocks[failAddr] = failBlk
        }
        blocks[callAddr] = callBlk
        blocks[retAddr] = retBlk
        return SsaFunction(entryAddr, blocks, values, emptyList())
    }

    @Test fun parsesInnerClassVisibilityAndSourceNamesFromJarBytecode() {
        val sources = mapOf(
            "a/Outer.java" to """
                package a;
                public class Outer {
                    public static class PubInner {}
                    protected static class ProtInner {}
                    static class PkgInner {}
                    private static class PrivInner {}
                }
            """.trimIndent()
        )
        val classesDir = Files.createDirectories(directory.resolve("classes"))
        val srcFiles = sources.map { (name, text) ->
            directory.resolve("src/$name").toFile().also { it.parentFile.mkdirs(); it.writeText(text) }
        }
        val errors = ByteArrayOutputStream()
        assertEquals(0, ToolProvider.getSystemJavaCompiler().run(null, null, errors,
            "-proc:none", "-d", classesDir.toString(), *srcFiles.map { it.path }.toTypedArray()), errors.toString())

        val jarPath = directory.resolve("dep.jar")
        java.util.jar.JarOutputStream(Files.newOutputStream(jarPath)).use { jos ->
            Files.walk(classesDir).filter { Files.isRegularFile(it) }.forEach { file ->
                val entryName = classesDir.relativize(file).toString().replace('\\', '/')
                jos.putNextEntry(java.util.jar.JarEntry(entryName))
                jos.write(Files.readAllBytes(file))
                jos.closeEntry()
            }
        }

        val index = RuntimeDependencies.Index.read(listOf(jarPath))
        assertEquals("a.Outer.PubInner", index.sourceTypeName("a.Outer\$PubInner"))
        assertEquals("a.Outer.PkgInner", index.sourceTypeName("a.Outer\$PkgInner"))
        assertTrue(index.isSourceAccessible("b.Caller", "a.Outer\$PubInner"))
        assertFalse(index.isSourceAccessible("b.Caller", "a.Outer\$ProtInner"))
        assertFalse(index.isSourceAccessible("b.Caller", "a.Outer\$PkgInner"))
        assertFalse(index.isSourceAccessible("b.Caller", "a.Outer\$PrivInner"))
        assertTrue(index.isSourceAccessible("a.SamePkg", "a.Outer\$PubInner"))
        assertTrue(index.isSourceAccessible("a.SamePkg", "a.Outer\$ProtInner"))
        assertTrue(index.isSourceAccessible("a.SamePkg", "a.Outer\$PkgInner"))
        assertFalse(index.isSourceAccessible("a.SamePkg", "a.Outer\$PrivInner"))
    }
}
