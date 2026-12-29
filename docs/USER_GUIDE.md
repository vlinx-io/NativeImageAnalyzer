# NativeImageAnalyzer User Guide

NativeImageAnalyzer decompiles **GraalVM Native Image** binaries back into structured, compilable Java source code and—for Spring Boot applications—ready-to-build Maven projects that execute directly on a standard JVM in Spring AOT mode.

The analyzer strictly follows an **evidence-driven** (binary metadata + JDK/JAR bytecode proof only) and **fail-closed** design: it never fabricates business logic or guesses dependency versions. Every third-party JAR included in an exported project is cross-verified against binary class and method signatures.

---

## 1. Supported Targets and Requirements

### 1.1 Supported Native Image Binaries

| Dimension | Support Status | Notes |
| --- | --- | --- |
| **OS & Binary Format** | **Linux `x86_64` (ELF)**, **Windows `x86_64` (PE32+)**, **macOS `arm64` (Mach-O)** | Full `CorePipeline` SSA decompilation, ABI modeling (`LINUX_AMD64`, `WINDOWS_AMD64`, `DARWIN_AARCH64`), and Maven project export (`run-aot.sh` + `run-aot.bat`) |
| **CPU Architecture** | **`x86_64` (`amd64`)** & **`arm64` (`aarch64`)** | Dedicated x86_64 and AArch64 instruction semantics, calling conventions, and stack/register analyses |
| **GraalVM Version** | **Oracle GraalVM 21** & **Oracle GraalVM 25** | Default **Serial GC + Compressed References** configuration; supports both GraalVM 21 and GraalVM 25 `ImageCodeInfo` (`methodTable`, `DynamicHubCompanion`, `x86-64-v3`, and AArch64 Mach-O chained fixups). G1 GC and uncompressed references are not currently verified |
| **Java / Spring Boot** | **Java 21 / 25 + Spring Boot 3.x** (verified on 3.4 / 3.5) | Covers MVC, JPA/Hibernate, Thymeleaf, WebFlux/Netty, Spring Security 6, AOP, `@Transactional`, Actuator, Java `record`, and `ProblemDetail` |

### 1.2 Host Environment

- **JDK 21 / 25**: Set `NIA_PLATFORM_JDK` to a JDK matching the target binary's major Java version if it differs from your active `JAVA_HOME` (the tool also auto-discovers JDK installations under standard Linux, macOS, and Windows paths). Use JDK 25 when compiling or running projects exported from GraalVM 25 binaries.
- **Maven 3.8+**: Required to compile exported Maven projects.
- **Dependency Cache**: `--auto-classpath` scans local `~/.m2/repository` and Gradle caches automatically. Add `--maven-remote` to fetch missing candidate BOMs/POMs/JARs from Maven Central (downloaded artifacts still undergo strict bytecode verification).

---

## 2. Building the Analyzer

Build the executable fat JAR from the repository root:

```bash
./gradlew :shadowJar --no-daemon
```

Artifact path:

```text
build/libs/native-image-analyzer-0.0.3-preview-all.jar
```

Run the unit test suite:

```bash
./gradlew test --no-daemon
```

---

## 3. Quick Start

### 3.1 One-Command Spring Boot Restoration (Recommended)

Provide only the native binary—no manual classpath setup required:

```bash
java -jar build/libs/native-image-analyzer-0.0.3-preview-all.jar \
  /path/to/your-spring-boot-native-binary \
  --spring-boot \
  --auto-classpath \
  --no-lookup \
  -o /path/to/raw-out \
  --emit-project=/path/to/restored-project
```

> **Tip**: If some application dependencies are not cached locally in `~/.m2/repository`, add `--maven-remote` (optionally with `--maven-cache-dir=/path/to/cache`) to allow fetching and bytecode-verifying candidate artifacts from Maven Central.

### 3.2 Compiling and Running the Exported Maven Project

```bash
cd /path/to/restored-project

# Offline compilation check using only verified dependencies
mvn -o compile

# Launch the restored application in Spring AOT mode on a standard JVM
./run-aot.sh --server.port=8080        # Linux / macOS
run-aot.bat --server.port=8080         # Windows
```

Both `run-aot.sh` and `run-aot.bat` forward all command-line arguments directly to the Spring Boot application (such as `--server.port=...` or `--spring.profiles.active=...`).

### 3.3 Other Common Workflows

1. **Decompile `main` or a single method by address**:
   ```bash
   # Decompile the entry main method
   java -jar build/libs/native-image-analyzer-0.0.3-preview-all.jar /path/to/binary --no-lookup

   # Decompile a specific method address with raw disassembly
   java -jar build/libs/native-image-analyzer-0.0.3-preview-all.jar /path/to/binary -a 0x892c60 --asm --no-lookup
   ```

2. **Batch decompile specific classes or packages**:
   ```bash
   java -jar build/libs/native-image-analyzer-0.0.3-preview-all.jar /path/to/binary \
     --analyze-class=com.example.service.OrderService \
     --analyze-class='com.example.web.**' \
     --auto-classpath --no-lookup -o /path/to/out
   ```

3. **Batch decompile all user methods in a standalone Java binary**:
   ```bash
   java -jar build/libs/native-image-analyzer-0.0.3-preview-all.jar /path/to/binary \
     --analyze-all --no-lookup -o /path/to/out
   ```

4. **Infer dependency coordinates and versions without decompiling**:
   ```bash
   java -jar build/libs/native-image-analyzer-0.0.3-preview-all.jar /path/to/binary \
     --infer-dependencies --no-lookup
   ```

5. **Provide runtime dependency JARs manually** (instead of `--auto-classpath`):
   ```bash
   java -jar build/libs/native-image-analyzer-0.0.3-preview-all.jar /path/to/binary \
     --spring-boot --runtime-classpath=/path/a.jar:/path/b.jar \
     --no-lookup -o /path/to/out --emit-project=/path/to/project
   ```

6. **Dump all extracted SubstrateVM metadata (classes, methods, addresses)**:
   ```bash
   java -jar build/libs/native-image-analyzer-0.0.3-preview-all.jar /path/to/binary \
     --dump-metadata --no-lookup
   ```

---

## 4. Output Layout

### 4.1 Raw Output Directory (`-o` / `--output-dir`)

```text
raw-out/
├── com/example/.../*.java          # Recovered application classes, records, annotations, lambdas, Spring AOT classes
├── org/springframework/.../*.java  # Application-side Spring AOT bootstrap classes
├── resources/
│   ├── manifest.json               # Inventory of all resources extracted from the image heap
│   └── ...                         # Extracted resource payloads (application.yml/properties, templates, etc.)
└── runtime-dependencies.json       # Bytecode-verified dependency JAR paths, coordinates, SHA-256 hashes, and proofs
```

### 4.2 Exported Maven Project (`--emit-project`)

```text
restored-project/
├── pom.xml                         # Standard Maven POM locking exact bytecode-verified versions (with wildcard exclusions)
├── run-aot.sh                      # POSIX launcher script (compiles and launches with -Dspring.aot.enabled=true)
├── run-aot.bat                     # Windows launcher script (compiles and launches with -Dspring.aot.enabled=true)
├── src/
│   └── main/
│       ├── java/                   # Recovered .java sources organized by package
│       └── resources/              # Recovered application resources
└── target/                         # Generated after running mvn compile or the launcher script
```

**Why does the exported project launch with `-Dspring.aot.enabled=true`?**
During native-image compilation, Spring AOT pre-generates static bean wiring classes (`*__BeanDefinitions`, `*__Autowiring`, etc.) and embeds them into the executable. Launching the restored project in AOT mode replays the exact bean registration, configuration binding, security filter chain, transactional proxy, and HTTP routing behavior of the original binary.

---

## 5. CLI Reference

| Option | Description |
| --- | --- |
| `<filePath>` | Path to the target GraalVM Native Image executable (required) |
| `--spring-boot` | Detect and batch-decompile candidate application packages and Spring AOT classes (enables `CorePipeline`) |
| `--auto-classpath` | Discover and bytecode-verify runtime JARs from local Maven/Gradle caches (mutually exclusive with `--runtime-classpath`) |
| `--emit-project=<dir>` | Export a ready-to-build Maven project (`pom.xml`, `src/main/java`, `src/main/resources`, `run-aot.sh`, `run-aot.bat`); requires batch mode and `-o` |
| `-o, --output-dir=<dir>` | Output directory for batch analysis results |
| `--analyze-all` | Batch-decompile all user methods in the binary |
| `--analyze-class=<spec>` | Analyze a class or package pattern (e.g., `com.example.Foo`, `com.example.**`); repeatable |
| `-a, --address=<hex>` | Analyze a single method at the given virtual address (e.g., `0x1234`) |
| `--runtime-classpath=<cp>` | Manually supply runtime dependency JARs separated by the platform path separator |
| `--maven-repo=<dir>` | Additional local Maven/Gradle repository root for `--auto-classpath` / `--infer-dependencies` (repeatable) |
| `--maven-remote` | Allow downloading missing candidate BOMs/POMs/JARs from Maven Central into `--maven-cache-dir` (still strictly bytecode-verified) |
| `--maven-cache-dir=<dir>` | Local cache directory for `--maven-remote` (default: `~/.nia/maven-cache`) |
| `--infer-dependencies` | Infer dependency metadata from the binary alone, separating proved coordinates from package-only candidates |
| `--no-lookup` | Disable remote method name lookup (recommended for offline analysis) |
| `--include-internal` | Include JDK/SVM internal classes in batch mode |
| `--dump-metadata` | Print all extracted SubstrateVM metadata (class names, method names, address mappings) |
| `--asm` / `--ir0` / `--ir1` / `--ir2` / `--all` | Debug flags to inspect disassembly or intermediate representations |
| `--brief` / `-d, --debug` | Concise output / verbose debug logging |
| `-h, --help` / `-V, --version` | Display help or version information |

---

## 6. Environment Variables

| Variable | Default | Description |
| --- | --- | --- |
| `NIA_PLATFORM_JDK` | Auto-detected matching JDK | Path to the JDK used to read platform class bytecode (useful when analyzing GraalVM 25 images on a host whose default JDK is 21) |
| `NIA_CORE_TRACE` | `0` | Set to `1` to print full stack traces when a method falls back in fail-closed mode |
| `NIA_CORE_EMIT` | Auto-enabled by `--spring-boot` / `--auto-classpath` / `--runtime-classpath` / `--emit-project` | Set to `0` to disable `CorePipeline` (mutually exclusive with the flags above) |

---

## 7. Verified End-to-End Scope and Known Boundaries

### 7.1 Verified Applications

- **Spring MVC + JPA + Thymeleaf (Spring PetClinic)** on Linux `x86_64`: 868/868 methods decompiled with 0 fallbacks, offline `mvn -o compile` passing, 24/24 E2E HTTP checks matching native behavior.
- **Reactive WebFlux + Netty** (`RouterFunction`, `Mono`/`Flux`, Java 21 `record`, `@Valid`, `ProblemDetail`): 460/460 methods decompiled with 0 fallbacks, 63/63 verified JARs, 11/11 E2E checks passing.
- **Spring Security 6 + AOP + Hibernate/JPA + `@Transactional`**: 870/870 methods decompiled with 0 fallbacks, 66/66 verified JARs, 16/16 E2E checks passing.
- **Cross-Platform Targets**: Verified end-to-end on **macOS `arm64` Mach-O** (GraalVM 21 & 25 standalone apps, Spring Boot CLI 83/83, and Spring Boot Web/Tomcat 270/270 with live HTTP equivalence) and **Windows `x86_64` PE32+** (`TargetAbi.WINDOWS_AMD64`, PE32+ `ImageBase + RVA` vtable normalization, and `run-aot.bat` export).

### 7.2 Known Boundaries

- Unmodeled deep-inlining patterns in untested ecosystems (e.g., gRPC, Kafka, GraphQL, Kotlin coroutines, R2DBC) fail closed with `core-fallback <method>: <reason>` rather than emitting guessed code.
- GraalVM 17, G1 GC, and uncompressed-reference images are outside the currently verified matrix.

---

## 8. FAQ

**Q: Why does `--emit-project` say it requires `-o/--output-dir`?**
`--emit-project` must be paired with batch mode (`--spring-boot` or `--analyze-all`) and an output directory `-o <dir>` where raw sources, extracted resources, and the dependency manifest are written.

**Q: What if `--auto-classpath` reports unresolved dependencies?**
Ensure the relevant JARs exist in `~/.m2/repository`, pass additional local repositories with `--maven-repo=/path/to/repo`, or add `--maven-remote` to fetch and bytecode-verify missing artifacts from Maven Central.

**Q: Why do exported `pom.xml` dependencies include wildcard `<exclusions>`?**
Wildcard exclusions lock the dependency graph strictly to the exact bytecode-verified JARs proved against the binary, preventing transitive version drift.

**Q: How do I diagnose a `core-fallback` on a specific method?**
Re-run with `NIA_CORE_TRACE=1` and `--analyze-class=<ClassName>` to inspect the exact fail-closed diagnostic and stack trace.
