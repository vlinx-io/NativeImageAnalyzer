package io.vlinx.image.analyzer.test
import io.vlinx.image.analyzer.ir1.analysis.NativeInlineMain
import io.vlinx.image.analyzer.meta.svm.SVMMethodMapping.ResolvedInlineFrame
import org.junit.jupiter.api.Test
import kotlin.test.*
class NativeInlineMainTest {
    private fun stack(owner: String) = listOf(ResolvedInlineFrame(owner,"main",17),
        ResolvedInlineFrame("com.oracle.svm.core.JavaMainWrapper","invokeMain",181),
        ResolvedInlineFrame("com.oracle.svm.core.JavaMainWrapper","runCore0",237))
    @Test fun launcherInlineStackIdentifiesAnEntryWithoutAStandaloneMethod() {
        assertEquals("example.Entry", NativeInlineMain.owner(listOf(stack("example.Entry"), stack("example.Entry"))))
    }
    @Test fun ordinaryCallsAndAmbiguousOwnersAreRejected() {
        assertNull(NativeInlineMain.owner(listOf(stack("example.Entry").take(1))))
        assertNull(NativeInlineMain.owner(listOf(stack("example.Entry"),stack("example.Another"))))
    }
    @Test fun directStaticHandleBridgeStillIdentifiesTheLaunchedClass() {
        for (name in listOf("invokeStatic","invokeStaticInit")) {
            val frames=stack("example.Entry").toMutableList()
            frames.add(1,ResolvedInlineFrame("java.lang.invoke.LambdaForm\$DMH/generated",name,-1))
            assertEquals("example.Entry",NativeInlineMain.owner(listOf(frames)))
        }
    }
    @Test fun arbitraryOrVirtualBridgesDoNotProveAStaticEntry() {
        for ((owner,name) in listOf("example.Bridge" to "invokeStatic", "java.lang.invoke.LambdaForm\$DMH/generated" to "invokeVirtual")) {
            val frames=stack("example.Entry").toMutableList();frames.add(1,ResolvedInlineFrame(owner,name,-1))
            assertNull(NativeInlineMain.owner(listOf(frames)))
        }
    }
}
