package io.vlinx.image.analyzer.radare2;

import io.vlinx.image.analyzer.exception.AnalyzerException;
import io.vlinx.image.analyzer.util.ResourceUtils;
import org.apache.commons.lang3.SystemUtils;

import java.io.*;
import java.net.*;
import java.util.ArrayList;

// java7

public class R2Pipe {
    private boolean viaHttp;
    private String file;
    Process process;
    InputStream stdout;
    OutputStream stdin;
    private String r2path = "radare2";

    public R2Pipe(String file) throws Exception {
        this.r2path = getR2path();
        spawnProcess(file);
    }

    public R2Pipe(String file, String r2path, boolean viaHTTP) throws Exception {
        this.r2path = r2path;
        this.viaHttp = viaHttp;
        spawnProcess(file);
    }

    private void spawnProcess(String file) throws Exception {
        final String cmd = r2path + " -q0 " + file;
        process = Runtime.getRuntime().exec(cmd);
        stdin = process.getOutputStream();
        stdout = process.getInputStream();
        byte[] b = new byte[1];
        // read until \0 is found
        while (stdout.read(b) == 1) {
            if (b[0] == '\0') {
                break;
            }
        }
    }

    public R2Pipe(String file, boolean viaHttp) throws Exception {
        this.file = file;
        if (viaHttp) {
            this.viaHttp = viaHttp;
        } else {
            spawnProcess(file);
        }
    }

    public String cmd(String command) throws Exception {
        if (this.viaHttp) {
            return httpCmd(command);
        }
        stdin.write((command + "\n").getBytes());
        stdin.flush();
        StringBuffer sb = new StringBuffer();
        byte[] b = new byte[1];
        while (stdout.read(b) == 1) {
            if (b[0] == 0) {
                break;
            }
            sb.append((char) b[0]);
        }
        return sb.toString();
    }

    public String httpCmd(String str) {
        String output = "";
        try {
            // TODO: do proper URL encoding here
            str = str.replaceAll(" ", "%20");
            URL uri = new URL(this.file + "" + str);
            URLConnection yc = uri.openConnection();
            BufferedReader in = new BufferedReader(
                    new InputStreamReader(
                            yc.getInputStream()));
            String inputLine;
            while ((inputLine = in.readLine()) != null) {
                output += inputLine + "\n";
            }
            in.close();
        } catch (Exception e) {
            System.err.println(e);
        }
        return output;
    }

    public void quit() throws Exception {
        if (!viaHttp) {
            cmd("q");
        }
    }

    public String getR2path() throws Exception {
        var r2Folder = "r2";

        if (SystemUtils.IS_OS_WINDOWS) {
            r2Folder += "-win";
        } else if (SystemUtils.IS_OS_LINUX) {
            r2Folder += "-linux";
        } else if (SystemUtils.IS_OS_MAC) {
            r2Folder += "-mac";
            if (SystemUtils.OS_ARCH.equals("x86_64")) {
                r2Folder += "-amd64";
            } else {
                r2Folder += "-arm64";
            }
        }

        var candidates = new ArrayList<String>();
        candidates.add(r2Folder + "/bin/r2");
        if (SystemUtils.IS_OS_MAC) {
            if (r2Folder.endsWith("-amd64")) {
                candidates.add("r2-mac-arm64/bin/r2");
            } else {
                candidates.add("r2-mac-amd64/bin/r2");
            }
        }

        for (var candidate : candidates) {
            try {
                var resolved = ResourceUtils.getResourcePath(candidate);
                if (SystemUtils.IS_OS_WINDOWS) {
                    resolved += ".bat";
                }
                return resolved;
            } catch (AnalyzerException ignored) {
                // Try the next bundled candidate, then PATH.
            }
        }

        var pathExecutable = findExecutableOnPath(SystemUtils.IS_OS_WINDOWS ? "r2.bat" : "r2");
        if (pathExecutable != null) {
            return pathExecutable;
        }

        throw new AnalyzerException("can't find any radare2 executable for " + candidates + " or PATH");

    }

    private String findExecutableOnPath(String executableName) {
        var path = System.getenv("PATH");
        if (path == null || path.isBlank()) {
            return null;
        }

        var pathEntries = path.split(File.pathSeparator);
        for (var entry : pathEntries) {
            if (entry == null || entry.isBlank()) {
                continue;
            }
            var executable = new File(entry, executableName);
            if (executable.isFile() && executable.canExecute()) {
                return executable.getAbsolutePath();
            }
        }

        return null;
    }
}
