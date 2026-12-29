package io.vlinx.image.analyzer.util

import capstone.Capstone
import io.vlinx.image.analyzer.binfile.Platforms


/**
 * @author vlinx <vlinx@vlinx.io>
 * @create 2022-10-25
 * @version 1.0.0
 */

object AsmUtils {

    fun disasm(code: ByteArray, platform: String): String {
        val capstone = if (platform == Platforms.aarch64) {
            Capstone(Capstone.CS_ARCH_ARM64, Capstone.CS_MODE_ARM)
        } else {
            Capstone(Capstone.CS_ARCH_X86, Capstone.CS_MODE_64)
        }
        val instructions = capstone.disasm(code, 0)
        val builder = StringBuilder()
        instructions.forEach {
            if (platform == Platforms.aarch64) {
                // ARM64: bl 是调用指令
                if (it.mnemonic == "bl") {
                    builder.append("bl\n")
                } else {
                    builder.append("${it.mnemonic} ${it.opStr}\n")
                }
            } else {
                if (it.mnemonic.startsWith("call")) {
                    builder.append("call\n")
                } else if (it.mnemonic.startsWith("movabs")) {
                    val arr = it.opStr.split(',')
                    builder.append("movabs ${arr[0]}, 0xdeaddeaddeaddead\n")
                } else {
                    builder.append("${it.mnemonic} ${it.opStr}\n")
                }
            }
        }

        return builder.toString()
    }
}