package io.vlinx.image.analyzer.util

import org.apache.commons.lang3.exception.ExceptionUtils


/**
 * @author vlinx <vlinx@vlinx.io>
 * @create 2022-10-29
 * @version 1.0.0
 */

object ExceptionUtils {

    fun getExceptionInfo(t: Throwable, _lines: Int = 5): String {
        var st = ExceptionUtils.getStackTrace(t)
        st = st.replace("\r", "")
        var arr = st.split("\n")

        val builder = StringBuilder()
        var i = 0
        var lines = _lines
        if (lines == 0) {
            lines = Int.MAX_VALUE
        }

        while (i < arr.size && i < lines) {
            builder.append(arr[i] + "\n")
            i++
        }

        return builder.toString().removeSuffix("\n")
    }


}