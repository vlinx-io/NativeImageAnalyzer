package io.vlinx.image.analyzer.comm


/**
 * @author vlinx <vlinx@vlinx.io>
 * @create 2022-10-29
 * @version 1.0.0
 */

object Caches {
    val methodNames: HashMap<Long, Map<String, Any?>> = HashMap()

    /**
     * 缓存已分析的callee参数列表（按目标地址）
     * key: 目标方法地址, value: 按调用约定排序的参数寄存器列表
     */
    val calleeParams: HashMap<Long, List<String>> = HashMap()

    /**
     * 正在分析中的方法地址集合，用于防止递归分析
     */
    val analyzingMethods: HashSet<Long> = HashSet()
}