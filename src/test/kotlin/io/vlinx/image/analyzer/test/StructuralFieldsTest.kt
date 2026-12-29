package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.core.*
import org.junit.jupiter.api.Test
import org.junit.jupiter.api.io.TempDir
import java.net.URLClassLoader
import java.nio.file.Files
import java.nio.file.Path
import javax.tools.ToolProvider
import kotlin.test.*

class StructuralFieldsTest {
    private val key = "Holder" to 8L

    @Test fun aContractRecordsStorageInsteadOfInventingANominalClass() {
        val fields = StructuralFields()
        assertNull(fields.slots(listOf(key)))
        fields.read(key, 4, 4, emptySet())
        fields.read(key, 8, 8, setOf("fp"))
        val slots = assertNotNull(fields.slots(listOf(key)))
        assertEquals(listOf(StructuralFields.Slot(4, 4, "int"), StructuralFields.Slot(8, 8, "double")), slots)
        assertTrue(StructuralFields.declaration(StructuralFields.name("Holder", 8), slots).contains("public interface"))
    }

    @Test fun overlapsAndConflictingUsesCannotMakeOneContract() {
        for ((width, kinds) in listOf(8 to emptySet(), 4 to setOf("fp"))) {
            val fields = StructuralFields()
            fields.read(key, 4, 4, emptySet())
            fields.read(key, 4, width, kinds)
            assertNull(fields.slots(listOf(key)))
        }
        val fields = StructuralFields()
        fields.read(key, 4, 8, emptySet())
        fields.read(key, 8, 4, emptySet())
        assertNull(fields.slots(listOf(key)))
    }

    @Test fun escapesHeadersReferenceLeavesAndUnmodeledWidthsInvalidateTheContract() {
        for ((offset, width, kinds) in listOf(Triple(0L, 4, emptySet()), Triple(8L, 4, setOf("ref")),
                Triple(8L, 16, emptySet()), Triple(8L, 1, setOf("fp")))) {
            val fields = StructuralFields()
            fields.read(key, 4, 4, emptySet())
            fields.read(key, offset, width, kinds)
            assertNull(fields.slots(listOf(key)))
        }
        val fields = StructuralFields()
        fields.read(key, 4, 4, emptySet())
        fields.block(key)
        assertNull(fields.slots(listOf(key)))
    }

    @Test fun onlyOneCompressedReferencePlusConstantOffsetIsAnAddress() {
        val heap = Expr.Entry(Loc.Reg("r14"), 8)
        val load = Expr.Load(Expr.Entry(Loc.Reg("rdi"), 8), 4)
        val scaled = Expr.Binary(BinOp.MUL, Expr.Ext(load, false, 8), Expr.Const(8, 8), 8)
        val ref = Expr.Binary(BinOp.ADD, heap, scaled, 8)
        val address = Expr.Binary(BinOp.ADD, ref, Expr.Const(12, 8), 8)
        assertEquals(ref to 12L, StructuralFields.address(address))
        assertNull(StructuralFields.address(Expr.Binary(BinOp.ADD, address, scaled, 8)))
        assertNull(StructuralFields.address(Expr.Binary(BinOp.ADD, address, Expr.Entry(Loc.Reg("rcx"), 8), 8)))
        assertNull(StructuralFields.address(scaled))
    }

    @Test fun nullChecksDoNotPermitMaskedTestsOrReferenceIdentityObservations() {
        val p = Expr.Entry(Loc.Reg("rax"), 4)
        val q = Expr.Entry(Loc.Reg("rcx"), 4)
        fun cond(kind: FlagKind, a: Expr, b: Expr, width: Int) = Expr.Cond(Cc.E, Expr.Flags(kind, a, b, width))
        assertTrue(StructuralFields.nullComparison(cond(FlagKind.TEST, p, p, 4)))
        assertTrue(StructuralFields.nullComparison(cond(FlagKind.CMP, p, Expr.Const(0, 4), 4)))
        assertFalse(StructuralFields.nullComparison(cond(FlagKind.CMP, p, q, 4)))
        assertFalse(StructuralFields.nullComparison(cond(FlagKind.TEST, p, Expr.Const(1, 4), 4)))
        assertFalse(StructuralFields.nullComparison(cond(FlagKind.TEST, p, p, 1)))
    }

    @Test fun escapeDiscoveryFollowsCopiesAndPhisButNotPrimitiveLoadAddresses() {
        val pointer = Expr.Load(Expr.Entry(Loc.Reg("rdi"), 8), 4)
        val scalar = Expr.Load(Expr.Binary(BinOp.ADD, pointer, Expr.Const(4, 8), 8), 4)
        fun sources(e: Expr) = if (e == pointer) setOf(key) else emptySet()
        assertTrue(StructuralFields.references(scalar, ::sources).isEmpty())
        assertEquals(setOf(key), StructuralFields.references(pointer, ::sources))
        val copy = SsaValue(1, Loc.Reg("rax"), 4, 0, 10).also { it.def = pointer }
        val phi = SsaValue(2, Loc.Reg("rcx"), 4, 20, 20).also {
            it.phiInputs = linkedMapOf(0L to Expr.Use(copy), 10L to Expr.Const(0, 4))
        }
        assertEquals(setOf(key), StructuralFields.references(Expr.Use(phi), ::sources))
        val call = Expr.Apply("Api", "consume", "", listOf(Expr.Use(phi)), 4)
        assertEquals(setOf(key), StructuralFields.references(call, ::sources))
        val nullTest = Expr.Cond(Cc.E, Expr.Flags(FlagKind.TEST, pointer, pointer, 4))
        assertTrue(StructuralFields.references(nullTest, ::sources).isEmpty())
        val identity = Expr.Cond(Cc.E, Expr.Flags(FlagKind.CMP, pointer, Expr.Entry(Loc.Reg("rcx"), 4), 4))
        assertEquals(setOf(key), StructuralFields.references(identity, ::sources))
    }

    @Test fun generatedContractsPreserveAliasingInheritanceAndAllByteBits(@TempDir dir: Path) {
        val integer = StructuralFields.Slot(4, 4, "int")
        val wide = StructuralFields.Slot(8, 8, "long")
        val narrow = StructuralFields.Slot(16, 1, "byte")
        val files = mapOf(
            "First" to StructuralFields.declaration("First", listOf(integer)),
            "Second" to StructuralFields.declaration("Second", listOf(integer, wide, narrow)),
            "Base" to "public class Base implements First { int f_4; ${integer.bridge("f_4")} }",
            "Cell" to "public class Cell extends Base implements Second { long f_8; byte f_10; ${wide.bridge("f_8")} ${narrow.bridge("f_10")} }",
            "Check" to """
                public class Check {
                    public static boolean run() {
                        Cell cell = new Cell(); First a = cell; Second b = cell;
                        if ((Object) a != (Object) b) return false;
                        cell.f_4 = -123; cell.f_8 = Long.MIN_VALUE;
                        if (a.${integer.getter}() != -123 || b.${integer.getter}() != -123 || b.${wide.getter}() != Long.MIN_VALUE) return false;
                        cell.f_4 = 819;
                        if (a.${integer.getter}() != 819 || b.${integer.getter}() != 819) return false;
                        for (int i = 0; i < 256; i++) {
                            cell.f_10 = (byte) i;
                            if (b.${narrow.getter}() != (byte) i || (b.${narrow.getter}() & 255) != i) return false;
                        }
                        try { a = null; a.${integer.getter}(); return false; }
                        catch (NullPointerException expected) { return true; }
                    }
                }
            """.trimIndent()
        )
        val paths = files.map { (name, code) -> dir.resolve("$name.java").also { Files.writeString(it, code) }.toString() }
        assertEquals(0, ToolProvider.getSystemJavaCompiler().run(null, null, null, "-proc:none", "-d", dir.toString(), *paths.toTypedArray()))
        URLClassLoader(arrayOf(dir.toUri().toURL()), null).use { loader ->
            assertEquals(true, loader.loadClass("Check").getMethod("run").invoke(null))
        }
    }
}
