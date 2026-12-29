package io.vlinx.image.analyzer.util;


import io.vlinx.image.analyzer.exception.AnalyzerException;
import io.vlinx.utils.StringUtil;

import java.io.File;
import java.io.UnsupportedEncodingException;
import java.net.URLDecoder;

public class ResourceUtils {

    public static final String RESOURCES_PREFIX = "resources";

    public static String getResourcePath(String relativePath) throws Exception {

        if (StringUtil.isEmpty(relativePath)) {
            throw new AnalyzerException("Invalid relativePath");
        }


        // 1. 在jar文件所在目录的父目录查找资源
        String path = new File(getBasePath()).getParentFile().getAbsolutePath() + File.separator + relativePath;
        if (new File(path).exists()) {
            return new File(path).getAbsolutePath();
        }

        // 添加resources前缀后再寻找
        path = new File(getBasePath()).getParentFile().getAbsolutePath() + File.separator + RESOURCES_PREFIX + File.separator + relativePath;
        if (new File(path).exists()) {
            return new File(path).getAbsolutePath();
        }

        // 2. 在jar文件所在目录查找resources
        path = getBasePath() + File.separator + relativePath;
        if (new File(path).exists()) {
            return new File(path).getAbsolutePath();
        }

        // 添加resources前缀后再寻找
        path = getBasePath() + File.separator + RESOURCES_PREFIX + File.separator + relativePath;
        if (new File(path).exists()) {
            return new File(path).getAbsolutePath();
        }

        // 3.在当前执行程序的目录查找resources
        path = relativePath;
        if (new File(path).exists()) {
            return new File(path).getAbsolutePath();
        }

        // 添加resources前缀后再寻找
        path = RESOURCES_PREFIX + File.separator + relativePath;
        if (new File(path).exists()) {
            return new File(path).getAbsolutePath();
        }


        throw new AnalyzerException("can't find: " + relativePath);
    }

    // jar包所在路径
    public static String getBasePath() throws UnsupportedEncodingException {

        String path = ResourceUtils.class.getProtectionDomain().getCodeSource().getLocation().getPath();
        path = URLDecoder.decode(path, "UTF-8");
        File file = new File(path);

        if (file.isDirectory()) {
            return file.getAbsolutePath();
        } else {
            return file.getParentFile().getAbsolutePath();
        }
    }

}
