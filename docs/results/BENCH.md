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

## 回调节拍基准（`yue-callback-bench`）

`yue-cli --bin yue-callback-bench`（`cargo run --release -p yue-cli --bin yue-callback-bench`）把 `yue-graph` 执行器当作 **48 kHz 音频回调**逐块调用：5 轮独立 `Executor::prepare_with_resampling(..., PolyphaseFir)`，每轮 7,500 次 `process_block(64, ...)`（64 帧 = 1.333 ms 块周期，合 10 秒音频），共 37,500 次回调；记录每次调用的 `Instant` 耗时，输出 JSON。加 `--zoh` 参数时把同一张图的边模式换成 `ZeroOrderHold` 并输出 `"mode": "zero_order_hold"`（默认为 `"polyphase_fir"`），其余字段不变：

| 字段 | 含义 |
| --- | --- |
| `mode` | `polyphase_fir`（默认）或 `zero_order_hold`（`--zoh`） |
| `master_rate` / `block` / `callbacks` | 48,000 Hz、64 帧、37,500 次回调 |
| `deadline_us` | 每块截止期 `block / master_rate`（约 1333.333 µs） |
| `compute_ms` | 37,500 次回调耗时总和 |
| `p50_us` / `p90_us` / `p99_us` / `max_us` | 每次回调耗时的最近邻秩百分位与最大值（含 `Instant::now` 计时开销） |
| `deadline_misses` | 耗时超过 `deadline_us` 的回调次数 |
| `sink` | 输出样本语义校验和（防止优化掉计算） |

被测图包含 7 个节点：两个源（48 kHz 与 44.1 kHz，后者经 147/160 多相 FIR 边重采样到主速率）、`OnePole`、`Gain`、`Biquad`、3 抽头 `Fir` 与一个 4 路 `Mix`（主节点）。

本机一次参考结果（Linux 云主机，release，`rustc 1.101.0`）：`PolyphaseFir` 模式 `p50 ≈ 7.8 µs`、`p90 ≈ 9.7 µs`、`p99 ≈ 14.8 µs`、`max ≈ 50 µs`、`deadline_misses = 0`、`compute_ms ≈ 310 ms`（约 0.62% 的 50 秒音频时间）；同一张图 `--zoh` 模式 `p50 ≈ 3.3 µs`、`p90 ≈ 3.3 µs`、`p99 ≈ 5.5 µs`、`max ≈ 62 µs`、`deadline_misses = 0`、`compute_ms ≈ 127 ms`。两种模式都远低于 1.333 ms 块截止期；计时受机器负载影响，仅用于发现数量级退化，不作为硬性实时性能承诺。

**边界**：这是软件节拍基准——连续调用 `process_block` 并与块周期比较，不接真实音频设备，不设实时线程优先级，不含声卡/驱动/操作系统唤醒延迟，也不统计堆分配次数（`unsafe` 被仓库硬规则禁止；零堆分配由接口契约与实现约束，见 `docs/specs/GRAPH.md`）。CI 的 `bench` 任务运行它并用 `scripts/check_callback_bench.py` 检查字段完整性、百分位单调性与宽松上限，同时上传 `callback-bench.json` 制品。

## 严格连续证书生成耗时

`cert.rs` 的证书生成做了三轮不改变语义的调整：自相关与能量改用 `i128`、`PreparedPower`
缓存每相位长除/递推结果、`mul_i64` 与 `sweep` 避免逐项临时 `BigInt`；随后把误差界的
`2π` 上界从 `7` 收紧为 `710/113`（`π < 355/113`）、误差网格从 `1e-6` 细化到 `1e-9`，
并把 `ripple`/`slope`/`q` 的减半搜索改为对向下封闭可行域的最大可行值二分搜索，使证书界更紧；
`min_verified_half_len` 加入按请求容差最小整数阈值的相位级剪枝。本机（Linux 云主机，单线程）参考：

| 命令（`yue design ...`） | debug | release |
| --- | --- | --- |
| `--up 1 --down 2 --pass 0.18 --ripple 0.001 --complex 0.02 --stop 0.35 --stop-gain 0.001 --grid 65 --min-half-len` | ~0.056 s | ~0.019 s |
| `--up 147 --down 160 --pass 0.3 --ripple 0.001 --complex 0.02 --stop 0.4 --stop-gain 0.01 --half-len 32 --require-verified` | ~2.15 s | ~0.39 s |
| `--up 48000 --down 44100 --pass 0.4 --ripple 0.001 --complex 0.02 --stop 0.45 --stop-gain 0.001 --require-verified` | ~17.4 s | ~2.41 s |
| `--up 48000 --down 44100 --pass 0.4 --ripple 0.001 --complex 0.02 --stop 0.45 --stop-gain 0.001 --min-half-len` | ~2.39 s | ~0.47 s |
| `--up 1 --down 2 --pass 0.4999 --ripple 100 --complex 100 --grid 8 --min-half-len`（无解） | ~0.011 s | ~0.007 s |

1/2 标准规格（含阻带）的最小可行 `half_len` 从 23（47 抽头）降到 22（45 抽头），证书界从
`ripple≤1/1631 complex≤9931/1e6 derivative≤1/127 amp≤1/5384` 收紧到
`ripple≤1/2013 complex≤9593881/5e8 derivative≤1/59 amp≤1/7181`。优化前同一台机器上
147/160 `half_len=32` 用例 debug 约 7.2 s、48000/44100 严格设计 debug 约 98 s；后两项为严格模式
遍历标准档位的失败路径（仍完成各档候选证书生成）。计时受机器负载影响，仅用于发现数量级退化，
不作为硬性性能承诺；多相严格证书生成仍为离线设计期开销，不进入音频热路径。

后续四阶通带余弦覆盖界与 `up=1` 对称行复误差界（`cert.rs::pass_cover`、`certify_with_mode`）
进一步把该 1/2 基准规格的最小可证 `half_len` 降到 18（37 抽头），并使紧容差 1/2 标准规格
`pass=0.18/ripple=0.00034/complex=0.00034/stop=0.35/stop-gain=0.00034` 输出 `status=verified`
（`ripple/complex≤1/5157 derivative≤1/179`，阻带 `amp≤1/13101`）；同一测试命令的耗时仍随表长与
搜索阶段变化，上表为前一轮单机参考值，不是固定性能承诺。
