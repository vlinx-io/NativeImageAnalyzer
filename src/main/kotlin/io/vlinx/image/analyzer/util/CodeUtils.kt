package io.vlinx.image.analyzer.util


/**
 * @author:  vlinx (vlinx@vlinx.io)
 * @date:    2024/4/12
 */

object CodeUtils {

    fun replaceData(text: String): String {
        val regex = Regex("data\\.([0-9a-fA-F]+)")
        return regex.replace(text) { matchResult ->
            "vlx_data[0x${matchResult.groupValues[1]}]"
        }
    }

}