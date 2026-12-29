package io.vlinx.image.analyzer.util

import okhttp3.MediaType
import okhttp3.MediaType.Companion.toMediaType
import okhttp3.OkHttpClient
import okhttp3.Request
import okhttp3.RequestBody.Companion.toRequestBody
import java.util.concurrent.TimeUnit


/**
 * @author vlinx <vlinx@vlinx.io>
 * @create 2022-09-29
 * @version 1.0.0
 */

object HttpUtils {
    private val JSON: MediaType = "application/json; charset=utf-8".toMediaType()

    var client: OkHttpClient =
        OkHttpClient.Builder().connectTimeout(120, TimeUnit.SECONDS).readTimeout(120, TimeUnit.SECONDS).build()


    fun get(url: String): String {
        val request = Request.Builder().url(url).build()
        val response = client.newCall(request).execute()
        response.body ?: return ""
        val content = response.body?.string()
        return content.toString()
    }

    fun post(url: String, payload: String): String {
        val request = Request.Builder()
            .url(url)
            .post(payload.toRequestBody(JSON))
            .build()

        client.newCall(request).execute().use { response ->
            if (!response.isSuccessful) throw Exception("Unexpected code $response")
            return response.body!!.string()
        }
    }
}

