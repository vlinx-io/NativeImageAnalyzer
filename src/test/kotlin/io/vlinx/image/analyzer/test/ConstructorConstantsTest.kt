package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.core.*
import org.junit.jupiter.api.Test
import kotlin.test.*

class ConstructorConstantsTest {
    private val receiver = Expr.Entry(Loc.Reg("rdi"), 8)
    private val superCall = Stmt.Call(10, CallSite(10, 100, null))
    private fun store(value: Long, width: Int) = Stmt.Store(20,
        Expr.Binary(BinOp.ADD, receiver, Expr.Const(28, 8), 8), Expr.Const(value, width), width)
    private fun check(store: Stmt.Store, type: String?, base: Expr = receiver,
                      extra: Stmt? = null, exitValue: Expr = receiver, split: Boolean = false,
                      secondExit: Boolean = false): String? {
        val exit = Stmt.Return(30, mapOf(Loc.Reg("rax") to exitValue))
        val first = SsaBlock(0, emptyList()).also { it.stmts.add(superCall) }
        val last = if (split) SsaBlock(15, emptyList()) else first
        extra?.let(last.stmts::add)
        last.stmts.addAll(listOf(store, exit))
        val blocks = listOf(first, last).associateBy { it.start }
        val exits = listOf(exit to exitValue) + if (secondExit) listOf(Stmt.Return(40, emptyMap()) to receiver) else emptyList()
        return ConstructorConstants.assignment(SsaFunction(0, blocks, emptyList(), emptyList()),
            superCall, receiver, store, base, type, exits)
    }

    @Test fun integralBitsUseIndependentFieldWidths() {
        assertEquals("-1", check(store(0xffffffffL, 4), "int"))
        assertEquals("-128", check(store(128, 1), "byte"))
        assertEquals("-32768", check(store(32768, 2), "short"))
        assertEquals("(char) 65535", check(store(-1, 2), "char"))
        assertEquals("${Long.MIN_VALUE}L", check(store(Long.MIN_VALUE, 8), "long"))
    }

    @Test fun booleanRequiresProvenTypeAndCanonicalBits() {
        assertEquals("true", check(store(1, 1), "boolean"))
        assertEquals("false", check(store(0, 1), "boolean"))
        assertNull(check(store(2, 1), "boolean"))
    }

    @Test fun unknownReferenceFloatingAndWidthConflictsStayUnsupported() {
        for (type in listOf(null, "?", "Node", "float", "double"))
            assertNull(check(store(1, 4), type))
        assertNull(check(store(1, 4), "long"))
        assertNull(check(store(1, 8), "int"))
    }

    @Test fun storeAndExitMustReferToTheConstructedReceiver() {
        val other = Expr.Entry(Loc.Reg("rsi"), 8)
        assertNull(check(store(7, 4), "int", base = other))
        assertNull(check(store(7, 4), "int", exitValue = other))
        val copy = SsaValue(1, Loc.Reg("rax"), 8, 0, 12).also { it.def = receiver }
        assertEquals("7", check(store(7, 4), "int", base = Expr.Use(copy), exitValue = Expr.Use(copy)))
    }

    @Test fun branchAndInterveningCallsCannotBecomeUnconditionalInitializers() {
        assertNull(check(store(7, 4), "int", split = true))
        assertNull(check(store(7, 4), "int", secondExit = true))
        assertNull(check(store(7, 4), "int", extra = Stmt.Call(15, CallSite(15, 200, null))))
        assertNull(check(store(7, 4), "int", extra = Stmt.Branch(15, Expr.Const(1, 1), 20, 30)))
    }
}
