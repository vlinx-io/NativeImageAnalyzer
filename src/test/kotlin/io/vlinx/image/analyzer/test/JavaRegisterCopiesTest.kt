package io.vlinx.image.analyzer.test
import io.vlinx.image.analyzer.codegen.JavaRegisterCopies
import org.junit.jupiter.api.Test
import kotlin.test.*
class JavaRegisterCopiesTest {
    private fun clean(code: String) = JavaRegisterCopies.remove(code.trimIndent(), { false }, { _, _ -> -1 })
    @Test fun mutuallyExclusiveValuesBothReachTheFinalRead() {
        val code = """
            if (flag) {
                int value = left;
            } else {
                value = right;
            }
            consume(value);
        """
        val result = clean(code)
        assertContains(result, "int value = left;")
        assertContains(result, "value = right;")
    }
    @Test fun conditionalOverwriteDoesNotEraseTheDefault() {
        val result = clean("""
            int value = first;
            if (flag) {
                value = second;
            }
            consume(value);
        """)
        assertContains(result,"int value = first;")
    }
    @Test fun unconditionalOverwriteCanCarryTheDeclaration() {
        assertEquals("int value = second;\nconsume(value);", clean("""
            int value = first;
            value = second;
            consume(value);
        """))
    }
}
