package io.vlinx.image.analyzer.model;

import javax.persistence.*;
import java.time.LocalDateTime;


@Entity
@Table(name = "method")
public class Method {
    @Id
    @GeneratedValue(strategy = GenerationType.IDENTITY)
    private int id;

    @Column(nullable = false, columnDefinition = "TEXT")
    private String name = "";

    @Column(nullable = false, columnDefinition = "TEXT")
    private String asm = "";

    private String os = "";
    private String arch = "";

    private String javaVersion = "";
    private String graalVersion = "";

    private LocalDateTime created = LocalDateTime.now();
    private LocalDateTime updated = LocalDateTime.now();

    @Column(nullable = false, unique = true)
    private String recordHash = "";

    private int asmLines = 0;


    public int getId() {
        return id;
    }

    public void setId(int id) {
        this.id = id;
    }

    public String getName() {
        return name;
    }

    public void setName(String name) {
        this.name = name;
    }

    public String getAsm() {
        return asm;
    }

    public void setAsm(String asm) {
        this.asm = asm;
    }

    public String getOs() {
        return os;
    }

    public void setOs(String os) {
        this.os = os;
    }

    public String getArch() {
        return arch;
    }

    public void setArch(String arch) {
        this.arch = arch;
    }

    public String getJavaVersion() {
        return javaVersion;
    }

    public void setJavaVersion(String javaVersion) {
        this.javaVersion = javaVersion;
    }

    public String getGraalVersion() {
        return graalVersion;
    }

    public void setGraalVersion(String graalVersion) {
        this.graalVersion = graalVersion;
    }

    public LocalDateTime getCreated() {
        return created;
    }

    public void setCreated(LocalDateTime created) {
        this.created = created;
    }

    public LocalDateTime getUpdated() {
        return updated;
    }

    public void setUpdated(LocalDateTime updated) {
        this.updated = updated;
    }

    public String getRecordHash() {
        return recordHash;
    }

    public void setRecordHash(String recordHash) {
        this.recordHash = recordHash;
    }

    public int getAsmLines() {
        return asmLines;
    }

    public void setAsmLines(int asmLinesCount) {
        this.asmLines = asmLinesCount;
    }
}
