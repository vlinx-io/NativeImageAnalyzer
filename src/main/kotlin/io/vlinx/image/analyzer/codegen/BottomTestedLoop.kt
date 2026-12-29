package io.vlinx.image.analyzer.codegen

/** Emit a bottom test without moving continuing-edge work across that test. */
internal object BottomTestedLoop {
    fun emit(level: Int, condition: String, exitCondition: String, hasContinuation: Boolean,
        line: (Int, String) -> Unit, body: () -> Unit, guard: () -> Unit, continuation: () -> Unit) {
        line(level, if (hasContinuation) "while (true) {" else "do {")
        body()
        guard()
        if (hasContinuation) line(level + 1, "if ($exitCondition) break;")
        continuation()
        line(level, if (hasContinuation) "}" else "} while ($condition);")
    }
}
