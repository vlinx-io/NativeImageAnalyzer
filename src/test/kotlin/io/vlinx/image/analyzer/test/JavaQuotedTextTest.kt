package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.codegen.JavaQuotedText
import io.vlinx.image.analyzer.codegen.JavaDeclarations
import org.junit.jupiter.api.Test
import kotlin.test.*

class JavaQuotedTextTest {
    @Test fun qualifiedNamesInsideRuntimeStringsMustSurviveImports() {
        val source = "java.lang.Class.forName(\"java.lang.String\");"
        val masked = JavaQuotedText.mask(source)
        assertEquals("Class.forName(\"java.lang.String\");", masked.restore(masked.text.replace("java.lang.", "")))
    }
    @Test fun escapedQuotesAndCharacterLiteralsRoundTrip() {
        val source = "String s = \"a\\\"java.lang.String\\\\b\"; char q = '\\''; java.lang.String v = s;"
        val masked = JavaQuotedText.mask(source)
        assertEquals(source, masked.restore(masked.text))
        assertEquals(source.replace("java.lang.String v", "String v"), masked.restore(masked.text.replace("java.lang.String", "String")))
    }
    @Test fun declaredReferenceValuesAreNotUndefinedPrintArguments() {
        assertEquals("result", JavaDeclarations.initializedName("Object result = field.get(instance);"))
        assertEquals("items", JavaDeclarations.initializedName("final demo.Outer\$Inner<String>[] items = load();"))
        assertNull(JavaDeclarations.initializedName("return result = get();"))
        assertNull(JavaDeclarations.initializedName("result = get();"))
    }
}
