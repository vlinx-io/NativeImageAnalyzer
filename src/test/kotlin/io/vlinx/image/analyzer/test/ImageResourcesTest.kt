package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.core.ImageResources as R
import java.nio.file.Files
import org.junit.jupiter.api.Test
import org.junit.jupiter.api.io.TempDir
import java.nio.file.Path
import kotlin.test.*

class ImageResourcesTest {
    @TempDir lateinit var temp: Path
    @Test fun preservesDuplicateProviderOrderAndModuleIdentity() {
        val result = R.Result(100, listOf(
            R.Record(200, null, "META-INF/services/example", "file", true, listOf("one".toByteArray(), "two".toByteArray())),
            R.Record(300, 400, "META-INF/services/example", "file", false, listOf("module".toByteArray()))))
        assertEquals(3, R.write(result, temp.resolve("out")))
        assertEquals("one", Files.readString(temp.resolve("out/unnamed/0/META-INF/services/example")))
        assertEquals("two", Files.readString(temp.resolve("out/unnamed/1/META-INF/services/example")))
        assertEquals("module", Files.readString(temp.resolve("out/modules/400/0/META-INF/services/example")))
        val manifest = Files.readString(temp.resolve("out/manifest.json"))
        assertTrue(manifest.contains("sha256")); assertTrue(manifest.contains("moduleObject"))
    }
    @Test fun unsafeNamesCannotEscapeAndDirectoryListingsAreNotFiles() {
        val unsafe = listOf("", "/absolute", "../escape", "a/../escape", "a//b", "a/./b", "a\\b", "C:/b", "a\u0000b")
        assertTrue(unsafe.all { !R.safeName(it) })
        assertTrue(R.safeName("目录/config.properties"))
        val rows = unsafe.mapIndexed { i, name -> R.Record(i.toLong(), null, name, "file", false, listOf(byteArrayOf(0, 1, -1))) } +
            R.Record(20, null, "sub", "directory", false, listOf("x\ny".toByteArray()))
        assertEquals(rows.size, R.write(R.Result(1, rows), temp.resolve("out")))
        assertFalse(Files.exists(temp.resolve("escape")))
        assertFalse(Files.exists(temp.resolve("out/unnamed/0/sub")))
        for (i in rows.indices) assertContentEquals(rows[i].data.single(), Files.readAllBytes(temp.resolve("out/stored-data/$i/0.bin")))
    }
    @Test fun negativeAndExceptionRecordsDoNotInventEmptyFiles() {
        val rows = listOf("negative-or-missing-metadata", "resource-exception").mapIndexed { i, kind ->
            R.Record(i.toLong(), null, "missing$i", kind, null, emptyList()) }
        assertEquals(0, R.write(R.Result(1, rows), temp.resolve("out")))
        assertFalse(Files.exists(temp.resolve("out/unnamed")))
        assertTrue(Files.readString(temp.resolve("out/manifest.json")).contains("resource-exception"))
    }
    @Test fun refusesExistingFilesAndSymlinkAncestors() {
        val row = R.Result(1, listOf(R.Record(2, null, "a", "file", false, listOf(byteArrayOf(7)))))
        R.write(row, temp.resolve("out"))
        assertFails { R.write(row, temp.resolve("out")) }
        assertContentEquals(byteArrayOf(7), Files.readAllBytes(temp.resolve("out/unnamed/0/a")))
        Files.createDirectory(temp.resolve("outside"))
        Files.createSymbolicLink(temp.resolve("link"), temp.resolve("outside"))
        assertFails { R.write(row, temp.resolve("link/nested")) }
        assertFalse(Files.exists(temp.resolve("outside/nested")))
    }
    @Test fun filePrefixConflictsPreserveBothPayloadsWithoutInventingAClasspath() {
        val records = listOf("a", "a/b").mapIndexed { i, name ->
            R.Record(i.toLong(), null, name, "file", false, listOf(name.toByteArray())) }
        assertEquals(2, R.write(R.Result(1, records), temp.resolve("out")))
        assertFalse(Files.exists(temp.resolve("out/unnamed")))
        assertEquals("a", Files.readString(temp.resolve("out/stored-data/0/0.bin")))
        assertEquals("a/b", Files.readString(temp.resolve("out/stored-data/1/0.bin")))
    }
}
