package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.ClassCodeGenerator
import io.vlinx.image.analyzer.FieldLayoutAnalyzer
import io.vlinx.image.analyzer.ProgramAnalyzer
import java.net.URLClassLoader
import java.nio.file.Files
import javax.tools.ToolProvider
import org.junit.jupiter.api.Test
import kotlin.test.*

class JavaReflectedClassTest {
    @Test fun generatedConstructorAndFieldMetadataWorkThroughReflection() {
        val result=ProgramAnalyzer.ClassResult("RecordValue",emptyList(),listOf(
            FieldLayoutAnalyzer.InferredField(20,"number","int",0),
            FieldLayoutAnalyzer.InferredField(12,"text","java.lang.String",0)),constructors=listOf(
            ProgramAnalyzer.RecoveredConstructor(listOf("java.lang.String","int"),1,listOf(
                ProgramAnalyzer.ConstructorAssignment("text",0),ProgramAnalyzer.ConstructorAssignment("number",1)))),
            fieldModifiers=mapOf(20 to 2,12 to 1))
        val dir=Files.createTempDirectory("native-reflected-class")
        try {
            val source=dir.resolve("RecordValue.java");Files.writeString(source,ClassCodeGenerator.generate(result))
            assertEquals(0,ToolProvider.getSystemJavaCompiler().run(null,null,null,"-proc:none","-d",dir.toString(),source.toString()))
            URLClassLoader(arrayOf(dir.toUri().toURL()),null).use { loader ->
                val type=loader.loadClass("RecordValue");val ctor=type.getConstructor(String::class.java,Integer.TYPE)
                val number=type.getDeclaredField("number");number.isAccessible=true
                assertEquals(2,number.modifiers)
                val text=type.getField("text")
                for (n in listOf(Int.MIN_VALUE,-1,0,Int.MAX_VALUE)) for (s in listOf(null,"文字")) {
                    val instance=ctor.newInstance(s,n)
                    assertEquals(n,number.getInt(instance));assertEquals(s,text.get(instance))
                }
            }
        } finally { dir.toFile().deleteRecursively() }
    }
    @Test fun metadataNamesDoNotRewriteLiteralsOrUnrelatedLocals() {
        val code="this.field_0x14 = otherValue.field_0x14; String field_0x14 = \"this.field_0x14\";"
        assertEquals("this.number = otherValue.number; String field_0x14 = \"this.field_0x14\";",
            ClassCodeGenerator.instanceFieldAliases(code,mapOf("field_0x14" to "number")))
        assertEquals("public void display() {}",ClassCodeGenerator.reflectedMethodAccess("void display() {}","display",1))
        assertEquals("void display(int n) {}",ClassCodeGenerator.reflectedMethodAccess("void display(int n) {}","display",1))
    }
}
