# NativeImageAnalyzer

<p>
  <a href="https://github.com/vlinx-io/VelaTerm">
    <picture>
      <source media="(prefers-color-scheme: dark)" srcset="https://raw.githubusercontent.com/vlinx-io/VelaTerm/main/docs/assets/badges/built-with-velaterm-dark.svg">
      <source media="(prefers-color-scheme: light)" srcset="https://raw.githubusercontent.com/vlinx-io/VelaTerm/main/docs/assets/badges/built-with-velaterm-light.svg">
      <img alt="Built with VelaTerm" src="https://raw.githubusercontent.com/vlinx-io/VelaTerm/main/docs/assets/badges/built-with-velaterm-dark.svg" width="196" height="44">
    </picture>
  </a>
</p>

**NativeImageAnalyzer** is a decompiler and project reconstruction tool for **GraalVM Native Image** binaries. It analyzes ahead-of-time compiled SubstrateVM executables and restores structured, compilable Java source code—and, for Spring Boot applications, ready-to-build Maven projects that run directly on a standard JVM in Spring AOT mode.

The analyzer is designed around two core principles:

- **Evidence-driven**: Every recovered class, signature, field layout, reflection binding, and dependency coordinate is proved from binary metadata (`ImageCodeInfo`, `.svm_heap`, `DynamicHub`s, machine code) and verified against JDK/JAR bytecode.
- **Fail-closed**: Unmodeled patterns fall back cleanly with explicit diagnostics instead of guessing or fabricating business logic.

---

## Supported Targets

| Dimension | Supported Targets | Notes |
| --- | --- | --- |
| **OS & Binary Format** | **Linux `x86_64` (ELF)**, **Windows `x86_64` (PE32+)**, **macOS `arm64` (Mach-O)** | Full `CorePipeline` SSA decompilation across all three platforms (`TargetAbi` + x86_64 / AArch64 semantics) |
| **GraalVM** | **Oracle GraalVM 21** & **Oracle GraalVM 25** | Serial GC with Compressed References; supports both GraalVM 21 and GraalVM 25 `ImageCodeInfo` / `DynamicHubCompanion` layouts |
| **Applications** | **Standalone Java 21 / 25** & **Spring Boot 3.x** | Verified across MVC, JPA/Hibernate, Thymeleaf, WebFlux/Netty, Spring Security 6, AOP, `@Transactional`, Java `record`, and Spring AOT bean definitions |

---

## Key Capabilities

- **Cross-Platform SubstrateVM Binary Analysis**: Parses ELF, PE32+ (including `ImageBase + RVA` vtable normalization), and Mach-O (including chained fixups and `__svm_heap` / `__TEXT`), reconstructing method tables, inline frame stacks, exception handler tables, and heap objects.
- **SSA Core Decompilation Pipeline**: Lifts x86_64 and AArch64 machine code into SSA form, recovers control flow, virtual/interface dispatch, lambdas, records, reflection metadata, inlined JDK/library operations, and emits clean Java source.
- **Automatic Bytecode-Verified Dependency Discovery (`--auto-classpath`)**: Scans local Maven/Gradle repositories (and optionally Maven Central via `--maven-remote`) and cross-verifies candidate JARs against binary method signatures and layouts—never guessing dependency versions.
- **One-Command Maven Project Export (`--emit-project`)**: Generates a complete Maven project (`pom.xml`, `src/main/java`, `src/main/resources`, `run-aot.sh`, and `run-aot.bat`) with recovered image resources and locked verified dependencies.

---

## Prerequisites

- **JDK 21 or JDK 25** (set `NIA_PLATFORM_JDK` when analyzing a binary built with a different major JDK version than your default `JAVA_HOME`)
- **Maven 3.8+** (optional, for compiling exported Maven projects)

---

## Build & Test

Build the standalone fat JAR:

```bash
./gradlew :shadowJar --no-daemon
```

The executable JAR is written to:

```text
build/libs/native-image-analyzer-0.0.3-preview-all.jar
```

Run the unit test suite:

```bash
./gradlew test --no-daemon
```

---

## Quick Start

### 1. Restore a Spring Boot Native Image into a Runnable Maven Project

```bash
java -jar build/libs/native-image-analyzer-0.0.3-preview-all.jar \
  /path/to/spring-boot-native-binary \
  --spring-boot \
  --auto-classpath \
  --no-lookup \
  -o /path/to/raw-output \
  --emit-project=/path/to/restored-project
```

> Add `--maven-remote` if some application dependencies are not yet cached in your local `~/.m2/repository` (downloaded JARs are still strictly bytecode-verified).

Compile and run the exported project on a standard JVM:

```bash
cd /path/to/restored-project
mvn -o compile

# Linux / macOS
./run-aot.sh --server.port=8080

# Windows
run-aot.bat --server.port=8080
```

### 2. Batch Decompile a Standalone Java Native Image

```bash
java -jar build/libs/native-image-analyzer-0.0.3-preview-all.jar \
  /path/to/native-binary \
  --analyze-all \
  --no-lookup \
  -o /path/to/decompiled-src
```

### 3. Inspect a Single Method or Dump Metadata

```bash
# Decompile the entry main method
java -jar build/libs/native-image-analyzer-0.0.3-preview-all.jar /path/to/native-binary --no-lookup

# Decompile a specific method address with assembly
java -jar build/libs/native-image-analyzer-0.0.3-preview-all.jar /path/to/native-binary -a 0x100004000 --asm --no-lookup

# Dump all extracted SubstrateVM metadata (classes, methods, addresses)
java -jar build/libs/native-image-analyzer-0.0.3-preview-all.jar /path/to/native-binary --dump-metadata --no-lookup
```

---

## Documentation

- [User Guide](docs/USER_GUIDE.md) — full CLI reference, output layout, environment variables, and FAQ
- [NativeImage Reverse Engineering](articles/NativeImage%20reverse%20engineering.md) — background article on GraalVM Native Image internals ([Medium](https://medium.com/@vlinx/nativeimage-reverse-engineering-ba235db950ff))
