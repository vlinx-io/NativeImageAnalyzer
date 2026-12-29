package io.vlinx.image.analyzer.comm

import io.vlinx.communicate.net.NetMessage
import io.vlinx.configutils.JSONUtils
import io.vlinx.image.analyzer.App
import io.vlinx.image.analyzer.constants.Constants
import io.vlinx.image.analyzer.binfile.Method
import io.vlinx.image.analyzer.binfile.Platforms
import io.vlinx.image.analyzer.util.HttpUtils
import io.vlinx.logging.Logger
import io.vlinx.utils.SystemInfo
import org.apache.commons.lang3.SystemUtils
import kotlin.system.exitProcess

object Client {

    val backendUrl = "http://localhost:16003"

    fun lookupMethodName(method: Method, clazz: String = "", static: Boolean = false): Map<String, Any?>? {
        if (method.endAddr < method.startAddr) {
            throw Exception(
                "Invalid method with range [0x${method.startAddr.toString(16)}, 0x${
                    method.endAddr.toString(
                        16
                    )
                }]"
            )
        }

        // TODO 修改PLATFORM判断方式
        val platform = Platforms.AMD64
//        val platform = if (method.analyzer is Amd64CodeAnalyzer) {
//            Platforms.AMD64
//        } else {
//            throw Exception("Unknown platform: ${SystemUtils.OS_ARCH}")
//        }


        val os = when (method.binaryFile.binType) {
            Constants.BinType.PE -> {
                "windows"
            }

            Constants.BinType.ELF -> {
                "linux"
            }

            Constants.BinType.MACHO -> {
                "darwin"
            }

            else -> {
                throw Exception("Unknown OS: ${SystemUtils.OS_NAME}")
            }
        }


        var lookupUrl = "$backendUrl/lookup"

        val asm = method.getAsmForLookup()

        val msg = NetMessage("lookup")
        msg.setData("asm", asm)
        msg.setData("os", os)
        msg.setData("platform", platform)
        msg.setData("clazz", clazz)
        if (clazz.isNotBlank()) {
            lookupUrl += "/clazz"
        }
        if (static) {
            lookupUrl = lookupUrl.removeSuffix("/clazz") + "/static"
        }

        val str = HttpUtils.post(lookupUrl, JSONUtils.toJson(msg))
        val response = JSONUtils.fromJson(str, NetMessage::class.java)
        if (response.command != "lookup-success") {
            throw Exception(response.description)
        }
        return response.getData("result") as Map<String, Any?>?
    }

    fun checkUpdate() {
        val checkUpdateUrl = "$backendUrl/check-update"

        val request = NetMessage("check-update")
        request.setData("version", App.VERSION)
        request.setData("os", SystemInfo.getOSName() + " " + SystemInfo.getOSVersion() + " " + SystemInfo.getOSArch())

        val str = HttpUtils.post(checkUpdateUrl, JSONUtils.toJson(request))
        val response = JSONUtils.fromJson(str, NetMessage::class.java)

        when (response.command) {
            "notice" -> {
                Logger.INFO(response.getData("notice").toString())
            }

            "notice-exit" -> {
                Logger.INFO(response.getData("notice").toString())
                exitProcess(532)
            }
        }
    }
}