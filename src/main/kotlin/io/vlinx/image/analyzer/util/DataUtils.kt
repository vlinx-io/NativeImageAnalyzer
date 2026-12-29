package io.vlinx.image.analyzer.util

/**
 * @author vlinx <vlinx@vlinx.io>
 * @create 2022-12-31
 * @version 1.0.0
 */

object DataUtils {

    fun diff(first: Set<Any>, second: Set<Any>): Set<Any> {
        val diff = HashSet<Any>()

        if (first.size > second.size) {
            diff.addAll(first)
            diff.removeAll(second)
        } else {
            diff.addAll(second)
            diff.removeAll(first)
        }

        return diff
    }

}