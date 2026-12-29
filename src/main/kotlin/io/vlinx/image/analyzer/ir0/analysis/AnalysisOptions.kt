package io.vlinx.image.analyzer.ir0.analysis

import java.io.Serializable


/**
 * @author vlinx <vlinx@vlinx.io>
 * @create 2022-08-24
 * @version 1.0.0
 */

class AnalysisOptions : Serializable {

    var parseMethodInvoke = true
    var lookupMethodName = true
    var cfgFilePath = ""
    var processIfAndWhile = true

}