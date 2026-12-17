# 基准与资源回归

`yue-bench`（`cargo run --release -p yue-cli --bin yue-bench`）是零第三方依赖的稳定基准，输出 JSON，每项给出中位数毫秒与语义校验和。CI 的 `bench` 任务运行它、用 `scripts/check_bench.py` 检查 7 项指标齐全且不超过 2000 ms 的宽松上限，并上传 `bench.json` 制品。

| 指标 | 覆盖路径 |
| --- | --- |
| `graph_block_256x64` | 多相 FIR 图执行器 64×256 块热路径 |
| `fir_resample_48k` | 147/160 多相 FIR 重采样 48,000 样本 |
| `fft_convolve_4096x512` | FFT 卷积累加 |
| `mix8_4096` | 8 路 `mix_into` |
| `sha256_4mib` | 流式 SHA-256 4 MiB |
| `rle_200k` | RLE 编码+解码 200,000 样本 |
| `voice_active_ids_4096` | 4096 条语音启动后的 `active_ids_into` |

本机一次参考结果（Linux 云主机，release）：graph `0.302 ms`、FIR `6.623 ms`、FFT `0.805 ms`、mix `0.049 ms`、SHA-256 `15.993 ms`、RLE `0.201 ms`、voice `10.489 ms`。计时受机器负载影响，仅用于发现数量级退化，不作为硬性性能承诺。
