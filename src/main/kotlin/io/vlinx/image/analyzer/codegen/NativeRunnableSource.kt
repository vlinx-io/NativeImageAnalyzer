package io.vlinx.image.analyzer.codegen

/** The caller has proved a receiver-free Runnable.run and supplies its actual
 * analyzed body. Full classes avoid javac's synthetic lambda method names. */
internal object NativeRunnableSource {
    fun constructor(variable: String, body: String, anonymous: Boolean): String = if (anonymous) {
        "Thread $variable = new Thread(new Runnable() {\n    @Override\n    public void run() {\n" +
            body.lines().joinToString("\n") { "        $it" } + "\n    }\n});"
    } else {
        "Thread $variable = new Thread(() -> {\n" + body.lines().joinToString("\n") { "    $it" } + "\n});"
    }
}
