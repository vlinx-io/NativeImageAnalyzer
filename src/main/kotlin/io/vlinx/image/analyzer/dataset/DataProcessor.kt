package io.vlinx.image.analyzer.dataset

import java.nio.charset.StandardCharsets
import java.nio.file.Files
import java.nio.file.Paths
import java.nio.file.StandardOpenOption


/**
 * @author:  vlinx (vlinx@vlinx.io)
 * @date:    2024/7/27
 */

object DataProcessor {

    fun aggregateAsm(outputPath: String) {
        val count = MethodRepo.getMethodsCount()
        val pageSize = 1000
        val pages = (count / pageSize).toInt() + 1

        for (i in 0 until pages) {
            aggregateAsmPage(i, pageSize, outputPath)
        }

    }

    private fun aggregateAsmPage(page: Int, pageSize: Int, outputPath: String) {
        val methods = MethodRepo.getMethodsPage(page, pageSize)
        val sb = StringBuilder()
        methods.forEach {
            sb.append(it.asm)
            sb.append("\n")
        }

        if (!Files.exists(Paths.get(outputPath))) Files.createFile(Paths.get(outputPath))

        Files.writeString(Paths.get(outputPath), sb.toString(), StandardCharsets.UTF_8, StandardOpenOption.APPEND)
    }


}