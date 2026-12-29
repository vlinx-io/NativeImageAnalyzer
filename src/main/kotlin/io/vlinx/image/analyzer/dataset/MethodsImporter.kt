package io.vlinx.image.analyzer.dataset

import io.vlinx.image.analyzer.dataset.MethodsImporter.App
import io.vlinx.image.analyzer.binfile.Aarch64BinaryFile
import io.vlinx.image.analyzer.binfile.Amd64BinaryFile
import io.vlinx.image.analyzer.binfile.BinaryFile
import io.vlinx.image.analyzer.model.Method
import io.vlinx.image.analyzer.util.NumberUtils
import io.vlinx.logging.Logger
import org.apache.commons.codec.digest.DigestUtils
import picocli.CommandLine
import picocli.CommandLine.Command
import picocli.CommandLine.Option
import java.nio.file.Files
import java.nio.file.Paths
import java.util.concurrent.Executors
import java.util.concurrent.TimeUnit
import kotlin.io.path.absolutePathString
import kotlin.io.path.isDirectory


/**
 * @author:  vlinx (vlinx@vlinx.io)
 * @date:    2024/7/26
 */


@Suppress("NAME_SHADOWING")
class MethodsImporter {

    object App {
        const val NAME = "NativeImageImporter"
        const val VERSION = "0.0.1"
    }

    fun importBatch(baseFolder: String, os: String, arch: String, javaVersion: String, graalVersion: String) {
        val executor = Executors.newFixedThreadPool(6)

        val folder = Paths.get(baseFolder)

        val files = Files.list(folder).toList()
        for (file in files) {
            if (!file.isDirectory()) {
                continue
            }

            val runnable = Runnable {
                try {
                    import(file.absolutePathString(), os, arch, javaVersion, graalVersion)
                } catch (t: Throwable) {
                    Logger.ERROR("Error importing methods from ${file.absolutePathString()}: ${t.message} ${t.javaClass}")
                }

            }

            executor.submit(runnable)
        }

        executor.shutdown()
        executor.awaitTermination(Long.MAX_VALUE, TimeUnit.DAYS)
    }

    fun import(folderPath: String, os: String, arch: String, javaVersion: String, graalVersion: String) {

        var appPath = "$folderPath/app"
        if (os.startsWith("win")) {
            appPath += ".exe"
        }

        Logger.INFO("Importing methods from $appPath")
        val methodsListPath = "$folderPath/methods.lst"
        val lines = Files.readAllLines(Paths.get(methodsListPath))

        val binaryFile = if (arch == "a64") {
            Aarch64BinaryFile(appPath)
        } else {
            Amd64BinaryFile(appPath)
        }

        val javaMainAddr = binaryFile.getJavaMainAddr()
        val size = lines.size

        for ((index, value) in lines.withIndex()) {
            Logger.DEBUG("Process method ${index + 1}/$size")
            try {
                processMethod(value, javaMainAddr, binaryFile, os, arch, javaVersion, graalVersion)
            } catch (t: Throwable) {
                Logger.ERROR("Error processing method: ${t.message}")
            }
        }

        Logger.INFO("Importing methods from $appPath done")
    }

    fun importInThread(folderPath: String, os: String, arch: String, javaVersion: String, graalVersion: String) {
        val executor = Executors.newFixedThreadPool(1)

        var appPath = "$folderPath/app"
        if (os.startsWith("win")) {
            appPath += ".exe"
        }

        Logger.INFO("Importing methods from $appPath")
        val methodsListPath = "$folderPath/methods.lst"
        val lines = Files.readAllLines(Paths.get(methodsListPath))

        val binaryFile = if (arch == "a64") {
            Aarch64BinaryFile(appPath)
        } else {
            Amd64BinaryFile(appPath)
        }

        val javaMainAddr = binaryFile.getJavaMainAddr()
        val size = lines.size

        for ((index, value) in lines.withIndex()) {
            try {
//                val runnable = Runnable {
                try {
                    Logger.INFO("Process method ${index + 1}/$size")
                    processMethod(value, javaMainAddr, binaryFile, os, arch, javaVersion, graalVersion)
                } catch (t: Throwable) {
                    Logger.ERROR("Error processing method: ${t.message}")
                }
//                }
//                executor.submit(runnable)
            } catch (t: Throwable) {
                Logger.ERROR("Error processing method: ${t.message}")
            }
        }

//        executor.shutdown()
//        executor.awaitTermination(Long.MAX_VALUE, TimeUnit.DAYS)
    }

    private fun processMethod(
        value: String,
        javaMainAddr: Long,
        binaryFile: BinaryFile,
        os: String,
        arch: String,
        javaVersion: String,
        graalVersion: String
    ) {
        val value = value.trim()
        if (value.isBlank()) {
            return
        }

        if (value.trim().isBlank()) {
            return
        }

        val items = value.split(":")
        val methodAddr = NumberUtils.toInt(items[0].trim()) + javaMainAddr
        val methodName = items[1].trim()

        val method = binaryFile.getMethod(methodAddr, false, false, 0)
        if (method == null) {
            Logger.ERROR("Method not found: $methodName")
            return
        }
        val asm = method.getASM(false).trim()
        saveMethod(methodName, asm, os, arch, javaVersion, graalVersion)
    }

    private fun saveMethod(
        name: String,
        asm: String,
        os: String,
        arch: String,
        javaVersion: String,
        graalVersion: String
    ) {

        val recordValue = "$name||$os||$arch||$asm"
        val hash = DigestUtils.sha256Hex(recordValue)

        val method = Method()
        method.name = name
        method.asm = asm
        method.asmLines = asm.split("\n").size
        method.os = os
        method.arch = arch
        method.javaVersion = javaVersion
        method.graalVersion = graalVersion
        method.recordHash = hash
        MethodRepo.saveMethod(method)

    }

    fun calcAsmLines() {
        val methods = MethodRepo.getMethods()

        for ((idx, method) in methods.withIndex()) {
            Logger.DEBUG("Process ${idx + 1}/${methods.size}")
            val lines = method.asm.split("\n")
            method.asmLines = lines.size
            MethodRepo.saveMethod(method)
        }
    }
}

@Command(name = App.NAME, mixinStandardHelpOptions = true, version = [App.VERSION])
class AppArgs {
    @Option(names = ["-d", "--dir"], required = true, description = ["The dir with native image"])
    var dir = ""

    @Option(names = ["-os"], required = true, description = ["os, win, linux, mac"])
    var os = ""

    @Option(names = ["-arch"], required = true, description = ["arch, x64 or a64"])
    var arch = ""

    @Option(names = ["-batch"], description = ["Batch import"])
    var batch = false

    @Option(names = ["-j", "--javaVersion"], required = true, description = ["The Java version"])
    var javaVersion = ""

    @Option(names = ["-g", "--graalVersion"], required = true, description = ["The Graal version"])
    var graalVersion = ""

    @Option(names = ["-h", "--help"], usageHelp = true, description = ["display this help message"])
    var help = false

    @Option(names = ["-v", "--version"], versionHelp = true, description = ["Display version info"])
    var version = false
}

fun main(args: Array<String>) {
    val appArgs = AppArgs()
    try {
        CommandLine(appArgs).parseArgs(*args)
    } catch (t: Throwable) {
        printUsage()
        return
    }

    if (appArgs.help) {
        printUsage()
        return
    }

    if (appArgs.version) {
        printVersion()
        return
    }

    printVersion()

    val folder = appArgs.dir
    val os = appArgs.os
    val arch = appArgs.arch
    val javaVersion = appArgs.javaVersion
    val graalVersion = appArgs.graalVersion

    if (appArgs.batch) {
        val importer = MethodsImporter()
        importer.importBatch(folder, os, arch, javaVersion, graalVersion)
    } else {
        val importer = MethodsImporter()
        importer.importInThread(folder, os, arch, javaVersion, graalVersion)
    }
}

private fun printVersion() {
    println("${App.NAME} ${App.VERSION}")
}

private fun printUsage() {
    val usage = CommandLine(AppArgs()).usageMessage
    println(usage)
}


