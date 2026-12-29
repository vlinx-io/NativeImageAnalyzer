package io.vlinx.image.analyzer.util

import com.google.common.graph.Graph
import io.vlinx.processutils.ProcessUtils
import java.lang.StringBuilder
import java.nio.file.Files
import java.nio.file.Paths


/**
 * @author vlinx <vlinx@vlinx.io>
 * @create 2022-12-30
 * @version 1.0.0
 */

object GraphUtils {

    fun generateDot(g: Graph<Any>): String {
        val builder = StringBuilder()
        builder.append("strict digraph G{\n")

        g.nodes().forEach { builder.append("\t$it;\n") }
        g.edges().forEach { builder.append("\t${it.toString().removePrefix("<").removeSuffix(">")};\n") }

        builder.append("}")

        return builder.toString()
    }

    fun exportDot(g: Graph<Any>, path: String) {
        val dot = generateDot(g)
        Files.createDirectories(Paths.get(path).parent)
        Files.writeString(Paths.get(path), dot)
        val command = "dot -Tsvg $path"
        val outputBuilder = StringBuilder()
        ProcessUtils.run(command, false, outputBuilder)
        Files.writeString(Paths.get(path.removeSuffix(".dot") + ".svg"), outputBuilder.toString())
    }



}