package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.core.*
import org.junit.jupiter.api.Test
import org.junit.jupiter.api.io.TempDir
import java.io.ByteArrayOutputStream
import java.net.URLClassLoader
import java.nio.file.Path
import javax.tools.ToolProvider
import kotlin.test.*

class ConstructorDelegationTest {
    @Test fun bridgeTypesConvergeWithoutRetainingStaleOverloads() {
        val bridges = ConstructorDelegation.Bridges()
        assertTrue(bridges.record("Child", 100, "Base", "Base", listOf("java.lang.Object")))
        assertTrue(bridges.record("Child", 200, "Base", "Base", listOf("int")))
        assertTrue(bridges.record("Other", 100, "Base", "Base", listOf("java.lang.Object")))
        assertTrue(bridges.record("Child", 100, "Base", "Base", listOf("Token")))
        assertFalse(bridges.record("Child", 100, "Base", "Base", listOf("Token")))
        val members = bridges.members("Child").joinToString("\n")
        assertFalse("java.lang.Object" in members)
        assertTrue("Token arg0" in members)
        assertTrue("int arg0" in members)
        assertTrue("java.lang.Object" in bridges.members("Other").joinToString())
    }
    @Test fun callerStackProvesOnlyTheInlinedPartOfTheAncestorChain() {
        fun frame(owner: String) = io.vlinx.image.analyzer.meta.svm.SVMMethodMapping.ResolvedInlineFrame(owner, "<init>", 1)
        assertTrue(ConstructorDelegation.inlineChain(listOf("Child"), listOf(frame("Child"))))
        assertTrue(ConstructorDelegation.inlineChain(listOf("Child","Middle"), listOf(frame("Middle"),frame("Child"))))
        assertFalse(ConstructorDelegation.inlineChain(listOf("Child","Middle"), listOf(frame("Child"))))
        assertFalse(ConstructorDelegation.inlineChain(listOf("Child","Middle"), listOf(frame("Unrelated"),frame("Child"))))
    }
    private val allocation = CallSite(10, 100, null)
    private val receiver = Expr.CallResult(allocation, Loc.Reg("rax"), 8)
    private val target = Stmt.Call(30, CallSite(30, 200, null))
    private fun store(off: Long = 4, width: Int = 4, value: Long = 0, base: Expr = receiver) =
        Stmt.Store(20, Expr.Binary(BinOp.ADD, base, Expr.Const(off, 8), 8), Expr.Const(value, width), width)
    private fun prove(vararg prefix: Stmt): List<Stmt.Store>? {
        val b = SsaBlock(0, emptyList()).also { it.stmts.addAll(listOf(Stmt.Call(10, allocation)) + prefix + target) }
        return ConstructorDelegation.zeros(SsaFunction(0, mapOf(0L to b), emptyList(), emptyList()), allocation, target, 40,
            { (it as? Expr.Binary)?.a }, { ((it as? Expr.Binary)?.b as? Expr.Const)?.value },
            { value, _ -> (value as? Expr.Const)?.value == 0L })
    }
    @Test fun onlyPrivateInBoundsZeroStoresMayPrecedeSuper() {
        val zero = store(width = 32)
        assertEquals(listOf(zero), prove(zero))
        assertEquals(emptyList(), prove())
        assertNull(prove(store(value = 1)))
        assertNull(prove(store(off = 0)))
        assertNull(prove(store(off = 36, width = 8)))
        assertNull(prove(store(base = Expr.Entry(Loc.Reg("rdi"), 8))))
    }
    @Test fun callsReadsAndBranchesAreObservable() {
        assertNull(prove(Stmt.Call(15, CallSite(15, 500, null))))
        assertNull(prove(Stmt.Branch(15, Expr.Const(1, 1), 20, 30)))
        val v = SsaValue(1, Loc.Reg("rax"), 8, 0, 15).also { it.def = Expr.Load(receiver, 8) }
        assertNull(prove(Stmt.Assign(v)))
        v.def = Expr.Binary(BinOp.SDIV, Expr.Const(3, 4), Expr.Entry(Loc.Reg("rsi"), 4), 4)
        assertNull(prove(Stmt.Assign(v)))
    }
    @Test fun cyclicPrefixCannotBeMovedIntoJavaDelegation() {
        val a = SsaBlock(0, emptyList()).also { it.stmts.add(Stmt.Call(10, allocation)); it.succ.add(20) }
        val b = SsaBlock(20, emptyList()).also { it.pred.addAll(listOf(0,20)); it.succ.addAll(listOf(20,30)) }
        val c = SsaBlock(30, emptyList()).also { it.pred.add(20); it.stmts.add(target) }
        assertNull(ConstructorDelegation.zeros(SsaFunction(0, mapOf(0L to a,20L to b,30L to c),emptyList(),emptyList()),
            allocation,target,40,{null},{null},{_,_->true}))
    }
    @Test fun anAllocationFromThePreviousIterationCannotInitializeThisCall() {
        val b = SsaBlock(0, emptyList()).also {
            it.stmts.addAll(listOf(target, Stmt.Call(10, allocation)))
            it.pred.add(0); it.succ.add(0)
        }
        assertNull(ConstructorDelegation.zeros(SsaFunction(0,mapOf(0L to b),emptyList(),emptyList()),
            allocation,target,40,{null},{null},{_,_->true}))
    }
    @Test fun liftedArgumentsCannotReadFieldsOrUseCalculatedLocals() {
        val entry = Expr.Entry(Loc.Reg("rdi"), 8)
        assertEquals(entry, ConstructorDelegation.argument(entry))
        assertNull(ConstructorDelegation.argument(Expr.Load(entry,4)))
        assertNull(ConstructorDelegation.argument(Expr.Binary(BinOp.ADD,entry,Expr.Const(1,8),8)))
    }
    @TempDir lateinit var directory: Path
    @Test fun parameterizedBridgeExecutesOnlySelectedAncestorAndKeepsOrder() {
        val source = directory.resolve("DelegationFixture.java").toFile()
        val params = listOf("int", "java.lang.Object")
        source.writeText("""
            public class DelegationFixture {
                static int trace;
                static class Base {
                    int value; Object token;
                    Base(int value, Object token) { trace = trace * 10 + 1; this.value = value; this.token = token; }
                }
                static class Middle extends Base {
                    Middle() { super(999, null); trace = trace * 10 + 9; }
                    ${ConstructorDelegation.members("Middle", "Base", "Base", params).joinToString("\n")}
                }
                static class Leaf extends Middle {
                    int extra;
                    ${ConstructorDelegation.members("Leaf", "Middle", "Base", params).joinToString("\n")}
                    Leaf(int value, Object token) {
                        ${ConstructorDelegation.delegation("Leaf", "Base", listOf("value", "token"))}
                        extra = 7; trace = trace * 10 + 2;
                    }
                }
                public static boolean run() {
                    Object token = new Object();
                    Leaf first = ${ConstructorDelegation.allocation("Leaf", "Base", listOf("-19", "token"))};
                    if (trace != 1 || first.value != -19 || first.token != token || first.extra != 0) return false;
                    Leaf second = new Leaf(23, token);
                    return trace == 112 && second.value == 23 && second.token == token && second.extra == 7;
                }
            }
        """.trimIndent())
        val errors = ByteArrayOutputStream()
        assertEquals(0, ToolProvider.getSystemJavaCompiler().run(null,null,errors,"-proc:none","-d",directory.toString(),source.toString()), errors.toString())
        URLClassLoader(arrayOf(directory.toUri().toURL()),javaClass.classLoader).use {
            assertEquals(true,it.loadClass("DelegationFixture").getMethod("run").invoke(null))
        }
    }
}
