# 乐（yue）

[![CI](https://github.com/bfxh/yue/actions/workflows/ci.yml/badge.svg)](https://github.com/bfxh/yue/actions/workflows/ci.yml)
[![Proofs](https://github.com/bfxh/yue/actions/workflows/proofs.yml/badge.svg)](https://github.com/bfxh/yue/actions/workflows/proofs.yml)
[![License](https://img.shields.io/badge/license-Apache--2.0%20OR%20MIT-blue.svg)](#许可)

音频**后端底座**：内容寻址的音频库 + 确定性混音图 + 多进制数据面。

不是模型，不是前端，不是 DAW，不托管素材本体。

---

## 这是什么

`yue` 只做四件事：

1. **内容面**：音频素材按内容哈希寻址，清单只记 `hash + 字节数 + 名字`；本地 CAS 与远端对象存储只搬校验过的字节，素材本体永远不进仓库。
2. **执行面**：混音图编译成固定拓扑，节点按 id 升序累加，Q1.30 定点、`i64` 中间累加、出口饱和；热路径的设计约束是零分配、不用 `dyn`、不用 `unsafe`（`mix`/`mix_slice` 返回 `Vec`，属离线接口；`mix_into`/`mix_slice_into` 为零堆分配接口；`yue-graph` 的 M2 执行器已通过 `mix_into` 求和）。
3. **数据面**：定点采样、PCM/μ-law、WAV 容器、RLE 编码、5 个三进制位塞进 1 字节与 12×8×32×5 参数帧（14 bit）的混合进制打包。
4. **可诊断**：整条链（事件 → 动作 → 素材库 → 总线）每一跳都带三值状态；静音必须给出第一处非 `Active` 的跳和原因码，而不是“没声音，重启试试”。

配套 **Lean 4 形式化证明**：对“离散、可判定”的部分给出机器检查的定理；对连续声学、感知音质、硬件时序明确**不证明**，只写清假设边界。

## 为什么不用现成的 C++ 中间件

现有中间件（FMOD/Wwise 一类）强在编辑器与内容工作流，但它们的底座通常带着这些结构性问题：

| 问题 | 后果 | yue 的对应设计 |
| --- | --- | --- |
| 对象图 + 虚函数 + RTTI | 实时路径不可预测，缓存不友好 | 拓扑在编译期固定，热路径是数组下标与纯函数 |
| 隐式分配、隐式锁 | 偶发卡顿，难复现 | 混音等热路径提供零分配接口（如 `mix_into`）；并发靠消息边界，不共享可变状态 |
| 浮点累加顺序不固定 | 同一工程不同机器渲染结果不同 | Q1.30 整数、按 id 升序、`i64` 累加，逐样本可复现 |
| 素材以路径/名字为身份 | 改名/移动/重复素材导致引用失效 | 内容哈希是唯一身份，清单可去重、可校验 |
| 编码器/状态机无形式边界 | 边界条件靠 QA 撞 | 状态机穷举；码流、时间边界有 Lean 定理，字节层另有随机化往返测试 |
| “没声音”不可诊断 | 只能猜 | 三值诊断 + 原因码 + 第一处故障跳 |

不追求“功能更多”，追求**每一层都能被验证、被对拍、被解释**。

## 仓库结构

17 个 crate，零第三方运行时依赖（`Cargo.lock` 里只有本仓库成员）：

| crate | 职责 | 关键不变量 |
| --- | --- | --- |
| `yue-core` | Q1.30 定点、饱和、三值状态、原因码、证据、混合进制参数帧 | `Q31` 范围 `[-ONE, ONE]`，`ONE = 2^30`；参数帧合法码位 `< 15360` |
| `yue-pcm` | i16 ↔ f32、量化、抖动、μ-law | 量化误差有界，μ-law 往返误差有界；`quantize`/`dither` 对 NaN/Inf 输入输出有限且落在 `[-1, 1]`（NaN 归零、Inf 饱和） |
| `yue-time` | 分数速度、小节/拍/样本换算 | `bar_of_sample(sample_at(b)) == b`（ceil 语义）；`i64::MIN` 约分与零采样率/零速度/极端 `i128` 溢出边界不 panic（明确 panic、饱和或返回 `None`）；`samples_per_beat` 商超出 `u64` 返回 `None` 而非截断 |
| `yue-filt` | Biquad、单极点、RBJ 低通 | 稳定三角形 `|a2| < 1 && |a1| < 1 + a2`；`impulse_response(n)` 对超大 `n` 用 `try_reserve_exact`，分配失败返回空向量而不 panic |
| `yue-fft` | DFT、基 2 FFT、卷积 | `ifft(fft(x)) == x`（浮点容差内）；`fft`/`ifft` 分配失败返回 `FftError::AllocationFailed`，`next_pow_two` 用 `checked_next_power_of_two`，卷积长度溢出或分配失败返回空向量不 panic |
| `yue-resample` | 有理速率多相 FIR 重采样（Q31 定点、窗函数 sinc、流式零堆分配） | 每相位系数和恰为 `ONE`；分块与整块逐样本一致；`plan_default`/`default_work_samples` 可无分配预检比例/系数表并返回图侧记账所需样本数；相位/中心调度有 Lean 模型 |
| `yue-codec` | 16-bit PCM WAV、RLE、固定帧长编码接口与 PCM16 参考帧容器（`YFR1`，CRC32/序号）、有损后端适配层（`LossyBackend`/`YLA1`）、`lossy_wire` 字节层纯函数、`external-backend` 工厂骨架与 IMA ADPCM 4-bit 整数后端 | `decode_rle(encode_rle(x)) == x`；RLE 每段游程 ≤65535，零游程/残尾/头部 count 超上限拒绝（分配前先校验并 try_reserve），展开样本超过 `MAX_RLE_SAMPLES = 16_777_216` 返回 `TooLarge`（防 65535 倍解压放大）；`decode_wav` 提供纯字节 WAV 解析（上限、chunk 边界、`fmt ` 校验与样本分配同 `read_wav`），`write_wav` 校验声道/采样率并检查 RIFF/u32 长度与 `byte_rate` 溢出（`Unsupported`/`TooLarge`），先写同目录临时文件再 rename（失败尽量清理临时文件、不破坏原目标），输出缓冲与 `read_wav`/`decode_wav` 样本缓冲均用 `try_reserve_exact`（失败 `OutOfMemory`）；`read_wav` 在 `open` 前先用元数据拒绝目录/设备/FIFO（避免 FIFO 阻塞），只接受普通文件且上限 `MAX_WAV_BYTES = 256 MiB`（元数据超限或读取增长返回 `TooLarge`，零采样率拒绝为 `Unsupported`，分配失败 `OutOfMemory`），chunk 边界用 checked 加法；帧往返/补偿遇错不推进序号；IMA 码流与独立参考逐字节对拍；外部后端不链接第三方 |
| `yue-graph` | 图编译、拓扑序、延迟传播、PDC、多速率块执行器（ZOH / 可选多相 FIR 边重采样 / 1..=257 抽头 Q31 `Fir` 滤波节点 / Q1.30 转置直接 II 型饱和 `Biquad` 节点 / Q1.30 `[0, ONE]` 平滑系数 `OnePole` 单极点低通节点 / 双输入 Q31 `Mul` 乘法节点 / `i64` 步长压摆率限制 `Slew` 节点 / Q1.30 `[0, ONE]` 反馈系数 `DcBlock` 隔直高通节点 / Q1.30 `[0, ONE]` 限幅值 `Clamp` 硬限幅节点 / 单输入 Q1.30 全波整流 `Abs` 节点 / Q1.30 `[-ONE, ONE]` 偏置 `Bias` 直流偏置节点 / 零输入 Q1.30 内部常量源 `Const` 节点 / 双输入 Q1.30 `Min`/`Max` 取小/取大选择节点 / 单输入 Q1.30 `Square` 平方整形节点） | 无环；扇入 ≤64；PDC 补齐与分块望远镜有整数模型；FIR 前瞻计入 PDC；`Fir` 节点固有中心延迟 `(L-1)/2` 计入 PDC 且不双倍延迟，`graphFirPush`/`graphFirRun` 有整数流式模型（点积 `i128` 界、`i32`/`[-ONE, ONE]` 输出界、分块拼接）；`Biquad` 系数在 `[-2·ONE, 2·ONE]`、零固有延迟、状态与输出每步削波，`biquadPush`/`biquadRun` 有整数流式模型（累加器 `i64`/`i128` 界、饱和输出/状态界、恒等/增益/静音语义与分块拼接）；`OnePole` 系数在 `[0, ONE]`、零固有延迟、输出与状态每步削波，`onePolePush`/`onePoleRun` 有整数流式模型（凸组合累加器 `ONE²` 界、饱和输出/状态界、`k=ONE` 恒等、`k=0` 保持、不动点、静音与分块拼接）；`Mul` 为恰好两路输入、零固有延迟，`mulStep`/`mulRun` 有整数配对模型（乘积 `ONE²` 界、加 `HALF` 仍在 `i64` 范围、输出 `[-ONE, ONE]`/`i32` 界、交换律、乘 `ONE` 恒等、乘 `0` 归零、两边取负不变、边界值、等长配对输出有界/个数保持与分块拼接）；`Slew` 为单输入、零固有延迟、`step` 在 `[0, 2·ONE]`，`slewStep`/`slewRun` 有整数流式模型（未削波分支值界、输出 `[-ONE, ONE]`/`i32` 界、`step = 0` 保持、`step ≥ 2·ONE` 恒等、不动点、零输入静音、单步变化量界、输出介于两端、分块拼接与步长流语义）；`DcBlock` 为单输入、零固有延迟、`r` 在 `[0, ONE]`，`dcStep`/`dcRun` 有整数流式模型（累加器界 `3·ONE²`、加 `HALF` 的 `i64` 安全、输出 `[-ONE, ONE]`/`i32` 界、零初态首样本直通、`r = ONE` 且 `y1 = x1` 时恒等、`r = 0` 饱和一阶差分、输出个数保持、任意输出有界、合法初态下最终状态有界、分块拼接与常值流稳态）；`Clamp` 为单输入、零固有延迟、无状态、`limit` 在 `[0, ONE]`，`clampLimit`/`clampRun` 有整数模型（输出恒在 `[-limit, limit]`、`limit = ONE` 退化为 `clip` 且值域内恒等、`limit = 0` 恒静音、直通/上限/下限语义、幂等、对称、单调、非负/非正保持、输出个数保持、任意输出有界、分块拼接与常值流常值化）；`Abs` 为单输入、零固有延迟、无状态，`absVal`/`absRun` 有整数模型（输出恒非负、值域内输出 `[0, ONE]`/`i32` 界、`absLe (absVal x) ONE ↔ absLe x ONE`、非负输入直通、对称、幂等、非负区间单调、输出个数保持、任意输出有界、分块拼接、幂等、对称输入流输出相同、零输入流保持、非负输入流恒等与常值流常值化）；`Bias` 为单输入、零固有延迟、无状态、`bias` 在 `[-ONE, ONE]`，`biasAdd`/`biasRun` 有整数模型（输出恒在 `[-ONE, ONE]`/`i32` 界、`bias = 0` 值域内恒等、零输入输出偏置、和不越界时等于 `x + bias`、上下满幅饱和、偏置与样本可交换、对样本与偏置单调不降、`bias = ONE` 对非负输入饱和、`bias = -ONE` 对非正输入饱和、输出个数保持、任意输出有界、分块拼接、零输入流输出全 `b` 与常值流常值化）；`Const` 为零输入、零固有延迟、无状态、`value` 在 `[-ONE, ONE]`、不占 `sources` 槽位，`constRun` 有整数模型（长度保持、所有输出等于 `c`、`|c| ≤ ONE` 时 `[-ONE, ONE]`/`i32` 界、空流/单步/重复列表、非空、分块拼接、`0`/`ONE`/`-ONE` 特例、映射与单样本）；`Min`/`Max` 为恰好两路输入、零固有延迟、无状态，`minVal`/`maxVal`/`minRun`/`maxRun` 有整数模型（两输入界、交换/幂等/结合律、吸收律、与 `ONE`/`-ONE` 化简、等长配对输出个数保持/有界与分块拼接）；`Square` 为单输入、零固有延迟、无状态，`squareStep`/`squareRun` 有整数模型（输出非负且在 `[0, ONE]`/`i32` 界、关于 0 对称、`0`/`±ONE`/`HALF` 精确结果、值域内平方加偏移 `i64` 安全、输出个数保持、任意输出有界且非负、分块拼接、输入流取负不变与全零流保持）；执行器热路径零堆分配；`max_base_block ≤ 65536` 且节点缓冲、延迟线、`Fir` 抽头/历史、FIR 暂存与每条 FIR 边的重采样器系数表/历史合计 ≤ `MAX_WORK_SAMPLES`（`16_777_216`），超限返回 `InvalidBlockSize`/`ResourceLimit` |
| `yue-mix` | 总线求和、饱和、分段一致 | 结果与输入顺序无关；分段拼接与整段一致；`mix`/`mix_slice` 与 `try_mix`/`try_mix_slice` 校验路数 ≤64、id 唯一、增益/样本范围，输出长度 ≤ `MAX_MIX_SAMPLES = 16_777_216`，分配失败不 panic（`try_*` 返回 `MixError`） |
| `yue-voice` | 语音池、虚拟化、抢占、零分配活跃 id 查询（`active_ids_into`） | 只抢严格更低优先级；活动数不超过上限；保留的非活跃语音超过 `MAX_RETAINED_VOICES = 4096` 时淘汰最旧 Stopped/Virtual，避免内存无界增长；`next_id` 到 `u32::MAX` 后回绕并跳过已用 id；容量/抢占/id 不变量有 Lean 模型 |
| `yue-event` | 四状态三命令状态机 | 只有 `Start` 能进入 `Playing`；`Stop` 永不起播 |
| `yue-bank` | SHA-256（流式/一次性）、HMAC-SHA256、清单签名、清单、本地 CAS、远端对象存储（`ObjectBackend` 抽象 + 校验推拉 + 纯 HTTP/1.1 后端）、内容身份 | 相同内容只有一个身份；对象读回必校验哈希，损坏不覆盖；本地 CAS 拒绝符号链接/非普通对象文件（`NotRegularFile`）及符号链接的 `objects`/分片/`tmp` 目录（`NotDirectory`）；`verify_object`/`verify_manifest`/`verify_all` 与 `put` 去重校验按 64 KiB 分块流式重算 SHA-256（不按对象大小分配），`get` 分配失败返回 `Io(OutOfMemory)`；清单可往返；签名绑定 key id 与规范清单文本；`Manifest::try_to_text`/`ManifestSignature::try_to_text` 拒绝控制字符、空白、超长行与注入，`to_text` 对非法对象返回空串，签名/验证拒绝非法清单；远端损坏字节不写入本地；HTTP 状态行严格 3 位数字、`Content-Length` 仅 ASCII 数字，状态行/头部拒绝控制及 bidi/格式字符（防终端转义注入）；零超时返回 `Config` 不 panic；响应体用 `try_reserve_exact` 分配失败返回 `Io(OutOfMemory)`；清单解析限制单行 ≤4096 字节、Cue ≤100,000 并拒绝控制字符名 |
| `yue-doctor` | 链路诊断与解释 | 返回第一处非 `Active` 跳，不吞原因 |
| `yue-phys` | 与 PHYS-AUDIO 的 C0/C1 离线桥：manifest/JSONL 严格解析、参考脉冲渲染、64 字节 ABI 笔试解码、WAV 延迟对齐与误差/SNR 对拍（`docs/specs/PHYS.md`） | 非法字段/帧越界/校验和不符/非单位法线拒绝；事件单行 ≤ `MAX_EVENT_LINE_BYTES = 64 KiB`、总数 ≤ `MAX_EVENTS = 1_000_000`；参考渲染分配用 `try_reserve_exact`（失败 `OutOfMemory`）；参考渲染 48 kHz 单声道确定性；ABI 纯安全 Rust 解码；手写 JSON `\uXXXX` 仅接受四个 ASCII 十六进制数字 |
| `yue-abi` | C1 64 字节脉冲 ABI 的安全 C 导出（`staticlib`，头文件 `interop/phys-c1/yue_phys_abi.h`） | 输出结构体 `repr(C)` 恒为 64 字节、偏移静态断言；除两个导出函数上的 `no_mangle` 属性外无 `unsafe`，稳定负数错误码；C 冒烟程序逐字段校验 |
| `yue-cli` | `hash` / `info` / `render` / `doctor` / `store` / `remote` / `sign` / `verify-signature` / `phys`；附带 `yue-bench` 基准 | 真实进程端到端测试；`render` 拒绝 0 采样率、非有限/负时长与超过 10,000,000 帧的请求；`hash` 流式分块哈希，其余本地输入读取只接受普通文件并限制 256 MiB（拒绝 FIFO/设备/超大文件） |
| `yue-conformance` | 随机化与 golden 一致性测试（只承载 `tests/`） | 固定种子、可复现 |

`proofs/` 是独立的 Lean 4 工程（`lake build`），与 Rust 实现共享同一套语义定义，不共享代码。

## 快速开始

```bash
# 需要 Rust 1.101+（仓库带 rust-toolchain.toml）
cargo test --workspace
cargo clippy --workspace --all-targets -- -D warnings
cargo fmt --all --check

# 命令行
cargo run -p yue-cli -- render /tmp/tone.wav --rate 48000 --freq 440 --secs 1.0 --amp 0.5
cargo run -p yue-cli -- resample /tmp/tone.wav /tmp/tone-24k.wav --rate 24000
# 默认的 48k→44.1k / 44.1k→48k / 48k→24k 配置会额外打印 certified: 频带误差界
# 任意比例：按通带纹波/复误差与降采样阻带指标自动挑质量档位（数值审计；已证配置会标出证书）
cargo run -p yue-cli -- design --up 1 --down 2 --pass 0.18 --ripple 0.00034 --complex 0.00034 --stop 0.35 --stop-gain 0.00034
# 加 --require-verified 则只接受覆盖完整请求频带且满足容差的精确连续证书；--explain-verified 输出逐档位诊断
cargo run -p yue-cli -- design --up 1 --down 2 --pass 0.18 --ripple 0.001 --complex 0.02 --stop 0.35 --stop-gain 0.001 --require-verified --explain-verified
# --half-len N 可对任意自定义抽头数做同一套完整请求严格证书检查（不搜索标准四档）
cargo run -p yue-cli -- design --up 1 --down 2 --pass 0.18 --ripple 0.001 --complex 0.02 --stop 0.35 --stop-gain 0.001 --half-len 32 --require-verified
# --suggest-verified 输出各候选证书可证明的最紧容差（可直接填回 --ripple/--complex/--stop-gain）
cargo run -p yue-cli -- design --up 1 --down 2 --pass 0.18 --ripple 1e-9 --complex 1e-9 --stop 0.35 --stop-gain 1e-9 --suggest-verified
# --min-half-len 在 1..=128 中逐个验证并返回最小可行自定义抽头数
cargo run -p yue-cli -- design --up 1 --down 2 --pass 0.18 --ripple 0.001 --complex 0.02 --stop 0.35 --stop-gain 0.001 --grid 65 --min-half-len
cargo run -p yue-cli -- info /tmp/tone.wav
cargo run -p yue-cli -- hash /tmp/tone.wav
cargo run -p yue-cli -- doctor

# 本地 CAS（运行时数据，不在仓库里）
cargo run -p yue-cli -- store put /tmp/yue-cas sample.bin
cargo run -p yue-cli -- store get /tmp/yue-cas <64位哈希> /tmp/restored.bin
cargo run -p yue-cli -- store check /tmp/yue-cas
cargo run -p yue-cli -- store verify /tmp/yue-cas bank.manifest

# 清单签名（HMAC-SHA256，密钥从文件读取）
cargo run -p yue-cli -- sign bank.manifest release-2026 key.bin bank.sig
cargo run -p yue-cli -- verify-signature bank.manifest bank.sig key.bin

# 远端对象存储（纯 HTTP/1.1；YUE_REMOTE_TOKEN 可选）
cargo run -p yue-cli -- remote push /tmp/yue-cas http://127.0.0.1:8080/bucket bank.manifest
cargo run -p yue-cli -- remote check http://127.0.0.1:8080/bucket bank.manifest
cargo run -p yue-cli -- remote pull /tmp/yue-cas-b http://127.0.0.1:8080/bucket bank.manifest

# PHYS-AUDIO 离线桥：渲染 C0 事件并对拍 WAV
cargo run -p yue-cli -- phys render manifest.json events.jsonl out.wav
cargo run -p yue-cli -- phys compare ref.wav cand.wav --delay-ref 0 --delay-cand 0

# 形式化证明（需要 elan）
cd proofs && lake build
```

`doctor` 的输出形如：

```
silent at bank:ui: unknown (BankNotLoaded)
first non-active hop: bank:ui (Unknown(BankNotLoaded))
```

## 形式化证明

`proofs/` 当前 52 个模块、1101 个定理，全部 `lake build` 通过，无 `sorry`、无自定义 `axiom`：

- `Yue.Basic`：`absLe` 抽象、两路/三路求和的界、削波边界与幂等。
- `Yue.Fixed`：Q1.30 饱和加的满幅边界（`satAdd_eq_one_of_ge`/`satAdd_eq_neg_one_of_le`/`satAdd_max_max`/`satAdd_min_min`/`satAdd_min_max`）、值域内零元与削波恒等、非结合性见证（`(ONE+ONE)+(-ONE)=0 ≠ ONE=ONE+(ONE+(-ONE))`），以及 `gainQ` 增益模型的值域、零增益与单位增益（不覆盖 `i32`/`i64` 溢出、`f32` 转换或 Rust 精化）。
- `Yue.Mix`：饱和加法交换律、任意长度总线累加器的输出恒在 `[-ONE, ONE]`。
- `Yue.Acc`：实际 `mix` 的 `i64` 累加器安全模型、出口输出界与 `mix_into` 纯函数校验/写入模型与 `tryMixModel` 长度上限（37 条）——`gainQ` 在合法输入范围内等于未削波商（对应算术右移），单路增益项落在 `[-ONE, ONE]`，任意 64 路贡献之和的绝对值不超过 `64 * ONE = 2^36` 且严格落在 `i64` 两端范围内；出口一次 `clip` 后输出恒在 `[-ONE, ONE]`；校验模型路数上限优先、逐条按 `id → gain → samples` 短路，错误时不产生输出，成功时输出长度不变且逐槽等于对应出口样本（不覆盖 Rust `Vec`/切片/`usize`/`u32`、`i64` 溢出精化或浮点转换）。
- `Yue.State`：只有 `Start` 能进入 `Playing`，`Stop` 永不起播，`Tick` 只把 `Stopping` 送到 `Stopped`。
- `Yue.Doctor`：全 `Active` 的非空链诊断为 `audible`；链首 `Inactive` 精确停在链首。
- `Yue.Pack`：`3^5 = 243 ≤ 256`，5-trit 字节无损展开；参数帧 `12×8×32×5 = 15360 ≤ 2^14`，合法字段编码可逆且码位解出的字段有界。
- `Yue.Time`：小节边界样本号模型的单调与严格递增、`barOfSample (sampleAtBar b) = b`、量化上下界，以及任意 `(bar, beat, tick)` 的 `sampleAtTick` 精确上取整模型（单调、ceil 上下界、`u64` 截顶与旧 `i128` 中间溢出见证），并进一步证明任意 `beat`/`tick` 下 `barOfSample (sampleAtTick ...)` 只能落在 `{bar, bar+1}`，严格小于下一小节边界时为 `bar`、恰等于下一小节边界时为 `bar+1`（共 26 条）。
- `Yue.Rle`：`spanEq` 的剩余不增长与还原恒等式、列表级 `expand (runs xs) = xs` 往返；游程按任意上限拆分（`splitRun`/`splitRuns`）保持展开、每段非空且不超过上限，`65535` 特例仍还原原序列；`YRL1` 字节层模型（4 字节魔数 + 4 字节 count 小端 + 每条 4 字节游程记录）证明单条记录恒为 4 字节、记录串长度为 `4 * 条数`、合法记录列表编码再解码逐项还原，以及完整 `decodeYrl1 (yrl1Bytes rs) = some rs`；另含 `decodeRecordsE`/`decodeYrl1E` 与 `Yrl1Error`（`badMagic`/`badLength`）错误变体模型，按 Rust 校验顺序证明短输入/坏魔数、1–3 字节残尾、零游程、`count` 超过“记录数 × 65535”、`count` 与展开总数不一致均拒绝，合法输入返回 `ok`（共 33 条；不覆盖 Rust `i16` 位模式、`usize`/`u32` 截断、`Vec`/切片实现、`try_reserve` 失败或逐位精化；规范见 `docs/specs/RLE.md`）。
- `Yue.Bank`：本地 CAS 键值模型——缺失键写入后可查回、已存在键不被覆盖、其他键不受影响、写入幂等、单次写入最多增加一个条目、无重复键不变量保持。
- `Yue.Remote`：远端拉取的键值模型——写入不破坏其它键的绑定、拉取不覆盖本地已有对象、远端有且清单包含时拉取后本地必存在该键（不覆盖则保留旧值，否则写入远端值）。
- `Yue.Frame`：固定帧长分包的列表级往返——按容量切块后拼接还原原列表；32 位帧序号在未到最大值时严格加一、到最大值后回绕到 0（不覆盖 `YFR1` 字节头与 CRC32）。
- `Yue.Adpcm`：IMA ADPCM 的 nibble 打包/拆包往返（偶数还原、奇数末尾补 0）与步长索引始终钳在 `[0, 88]` 的上下界。
- `Yue.AdpcmState`：IMA ADPCM 数值安全模型（21 条）——89 项步长表正且有界、`imaDelta ≤ 4 * step`、预测器加减后按 `i16` 饱和、步长索引保持在 `[0, 88]`，以及编解码任意 nibble 序列后预测器/索引满足不变量（不覆盖 Rust 逐位实现或音频 SNR）。
- `Yue.Wire`：`YLA1` 小端/大端字节表往返（16/32 位特例、长度恒为 `n`、拼接权重与反转恒等式）、字段串按宽度切分与串联编解码精化（`takeFieldLE`/`takeFieldBE`/`encodeFields`/`decodeFields`）；字节级长度精化（`takeN_length_of_le`/`dropN_length`/`takeField*_none_iff`/`takeField*_some_of_le`/`takeField*_some_length`、`decodeFieldsLE_isSome_iff`/`decodeFieldsBE_isSome_iff`：解码成功当且仅当输入长度恰等于宽度和，截断与尾随字节均拒绝，成功时输出值个数等于字段个数）；`YLA1` 前缀字段宽度和 22、头部总长 26、前缀/含 CRC32 的累计偏移 `[0,4,5,6,7,8,12,14,18,22]` 与 `[0,4,5,6,7,8,12,14,18,22,26]`，以及 `parseYla1Header` 长度预检与字段还原（输入至少 26 字节才可能成功；合法字段串后接任意负载时可逐字段还原前 26 字节）；C1 64 字节 ABI 模型（`abiV1Widths` 宽度和 64、`fieldOffsets` 累计偏移 `[0,4,8,16,28,40,44,48,52,64]`、`abiV1_decode_encode` 字段级还原、`abiV1_encode_length`、`leBytesAux_eq_zero_iff` 保留零判定）；`YLA1` 校验顺序与错误变体模型（`parseWireHeader` 长度预检、`validateHeader` 按 magic → version → format → reserved → config 短路、`checkPacketLen` 溢出/截断/尾随、`checkCrc`、`validatePacket` 与 `parseAndValidate` 串联；`parseWireHeader` 的固定偏移字段抽取（`wireHeaderOfBytes_fields_at_offsets` 与 `fieldOffsets`/宽度表对齐）及 `parseAndValidate` 从原始字节起的截断→magic→version→format→reserved→config→长度→CRC 严格优先级（`parseAndValidate_*_of_bytes`），共 96 条定理；不覆盖 `u8` 数组实现、`f32` 位模式、CRC32 多项式数值、Rust 无副作用精化或外部后端工厂）。
- `Yue.FrameWire`：`YFR1` PCM16 帧容器的字节级校验模型（26 头字节 + 载荷）；复用 `Yue.Wire` 的 `fromLE`/`takeN`/`dropN`，证明头部长度 → 魔数 → 版本 → 格式 → 保留字节 → 配置匹配 → 载荷长度 → 总长度截断/尾随 → 抽象 CRC → 序号匹配的短路优先级与成功前置条件（共 26 条；CRC32 以抽象函数表示，不建模多项式、检错性质、`Vec`/切片或 trait 实现）。
- `Yue.LossyDecode`：`YLA1` 有损解码的字节级错误优先级与成功前置条件模型（共 41 条）——`imaPayloadBytes s = ceil(s/2)` 的零值/正值/奇偶/容量上下界；容器层错误原样包装为 `wire`，按截断头 → 魔数 → 版本 → 格式 → 保留 → 配置 → 长度截断/尾随 → 抽象 CRC 严格短路；容器通过后先查序号（`OutOfOrder` 优先于载荷长度错），再查 IMA 载荷长度（`WrongPayloadSize`）；成功拆出解析结果、序号匹配、载荷匹配与总长关系，并证明成功蕴含长度/魔数/版本/格式/保留/配置/CRC 等前置条件（CRC 可由 `Yue.Crc32` 实例化；不建模预测器/饱和或 Rust `Vec`/切片/trait 逐位精化）。
- `Yue.Crc32`：显式 IEEE 802.3 CRC32 整数递推（反射多项式 `0xEDB88320`、初值/输出异或 `0xFFFFFFFF`、逐位/逐字节更新、前缀+载荷 `crc32Parts`），证明空串、`"123456789" → 0xCBF43926`、32 位状态界、状态可组合、按字节异或线性，以及任意非空字节表中任意单比特翻转必被检出，并给出 `crc32Parts head payload = crc32 (head ++ payload)` 桥接帧容器抽象 `crc`（共 29 条；不建模 Rust `u8` 实现或密码学完整性）。
- `Yue.FrameState`：在 `nextIndex` 回绕模型上建立 YFR1/YLA1 解码、`conceal` 与适配层编码状态机——失败不改输出缓冲/待写字节与期待序号，成功追加样本/帧字节且序号严格 `+1`（`u32::MAX` 后回绕 0），`conceal` 追加静音并推进序号，所有步骤保持序号在 32 位范围内（共 25 条；不建模 Rust `Vec`/切片或后端内部状态）。
- `Yue.FrameConfig`：对应 `FrameConfig::validate` 的整数边界模型——采样率 `1..=192000`、声道 `1..=2`、每声道样本 `1..=5760`，证明合法配置总样本 ≤ 11520、PCM16 载荷 ≤ 23040 `< 2^32`，以及 0/越界组合全部拒绝（共 15 条；不建模 `opus_class` 换算或 Rust 精化）。
- `Yue.AbiDecode`：C1 64 字节 `decode_abi_impulse_v1` 字节级错误优先级模型（长度 → 版本 → flags → frame → 保留区 → position/normal/energy 有限性 → energy 范围 → normal 单位长度）；复用 `Yue.Wire` 的 `fromLE`/`takeN`/`dropN`/`abiV1Bytes`，证明保留区全零判定、各层次错误短路优先、全条件通过时逐字段成功，以及成功结果必然满足长度/版本/flags/frame/保留区/全部浮点抽象谓词（共 23 条；浮点有限性、能量范围与法线单位长度为抽象布尔谓词，不建模 `f32` 位模式、`1e-6` 容差或 Rust 逐位精化）。
- `Yue.Voice`：在容量/抢占/虚拟化/状态机/`active_ids_into` 模型之上补保留上限淘汰（`dropFirstRetained` 不改变活跃计数且删一条保留项）、Rust 实际淘汰顺序（`dropFirstState`/`dropOldestRetained` 先 `Stopped` 后 `Virtual`，活跃数不变且保留数减一）与 id 扫描（返回未占用 id、空闲命中、占用前进）抽象模型（共 92 条；仍不建模 Rust `u32` 回绕与 `Vec` 实现）。
- `Yue.Phys`：`collectEvents` 行长度与条数上限模型（成功输出条数等于输入行数且每行 ≤ 65,536；行数超过 `MAX_EVENTS = 1,000,000` 必拒绝，共 5 条）。
- `Yue.Auth`：常数时间标签比较的整数模型——失配累加器为 0 当且仅当两个序列逐项相等；`verifyTag` 返回 `true` 当且仅当标签与期望相等（不覆盖 SHA-256/HMAC 安全性与执行时间）。
- `Yue.Graph`：多速率块划分 `ceil` 望远镜恒等式与单调性；PDC 补齐——任意到达时刻列表补到最大值后恰好对齐。
- `Yue.GraphTopo`：图拓扑与延迟传播模型（23 条）——`inputMax` 极值可取得、`arrival_eq`、路径权重 `PathLat ≤ arrival` 且最长路径可取到、`padFor` 对齐、`range_is_topo`/`TopoOrder`、`ReachNontrivial` 严格增下标与无环、`sinkList`/`totalLatency` 可取得（不覆盖 Rust 执行器内存状态精化）。
- `Yue.GraphFir`：`Op::Fir` 节点的整数流式滤波模型（16 条）——点积在合法 257 抽头 Q31 输入下不溢出 `i128`、加四舍五入偏移不溢出、输出落在 `[-ONE, ONE]`/`i32` 范围、历史长度与输出个数保持、任意输出有界、单抽头 `[ONE]` 恒等、直流不动点与逐块拼接（`graphFirRun_append`）；不覆盖 Rust 环形缓冲下标实现或抽头频响。
- `Yue.GraphBiquad`：`Op::Biquad` 节点的整数流式模型（27 条）——系数在 `[-2·ONE, 2·ONE]`、状态与样本在 `[-ONE, ONE]` 时三处 Q60 累加器绝对值分别不超过 `3/5/4·ONE^2`，加 `HALF` 后仍在 `i64`/`i128` 范围；输出与每步状态因削波恒在 `[-ONE, ONE]`/`i32` 范围（对任意系数与初态成立）；处理任意输入流后输出个数等于输入个数、输出全部有界、合法初态下最终状态有界；单位系数 `(ONE,0,0,0,0)` 从零状态恒等直通，仅 `b0` 非零时首样本等价于 Q1.30 增益，任意系数下零输入保持静音，逐块处理可拼接（`biquadRun_append`）；不覆盖系数极点稳定性/频响、Rust 逐位精化或图级 PDC 传播（后者见 `Yue.Graph`/`Yue.GraphTopo`）。
- `Yue.Resample`：多相重采样相位 `(n*down) mod up` 与整数中心 `(n*down)/up` 的分解、周期、单调性，总输出数 `ceil(len*up/down)` 的零值/单调/`down=1` 特例，以及 `ceil` 次可加性与 `outCount_latency_gap`（FIR 边延迟取整的输出充足性）。
- `Yue.CertSuggest`：证书建议容差的二进向上取整模型（20 条）——`upDiv` 向上整除、`dyadicCeil` 在 `1/2^exp` 网格上的覆盖与最小性、零/整数/单调性、`1/3→2/4` 等具体计算，以及纹波/复误差/阻带建议的覆盖与最小性；固定网格上的舍入本身不建模 IEEE-754 位模式（后者见 `Yue.F64Upper`）。
- `Yue.F64Upper`：非负有限 binary64 位模式与 `Rational::upper_f64` 决策模型（26 条）——把 11 位指数域/52 位尾数域打包为 `to_bits()` 低位 63 位，`scaled` 精确解码次正规/正规数到 `2^1074` 缩放整数（0、最小次正规、1/2、1、0.5 示例），证明 `nextUp` 打包位模式恰加一、合法位模式打包单射、`nextUp` 严格增大缩放值且保持有限性，`Covers` 交叉相乘精确比较对数值单调，`upperStep` 在“近似值或其后继覆盖、严格前驱全不覆盖”前提下输出覆盖且为所有合法 binary64 位模式中的最小覆盖者（`upperStep_minimal` / `upperStep_is_least_cover`）。
- `Yue.F64Round`：`Rational::value` 的 binary64 RNE 除法模型（45 条）——`floorK`/`normNumerator` 把 `u32` 分子分母商归一化到 `[2^52,2^53)` 的 53 位有效数，`roundSig` 按最近舍入、平局取偶得到 `rneDivBits`；证明它满足 `IsNearest`/`IsTieEven`/`IsRNE`，且 `rneDivBits` 或其 `nextUp` 必覆盖精确商、严格更小的合法位模式全不覆盖，再由 `upperStep_minimal` 得出 `upperStep num den (rneDivBits num den)` 是覆盖 `num/den` 的最小合法 binary64 位模式；模型是 IEEE-754 RNE 规格，不执行真实硬件除法指令，`f64::to_bits` 与 `le_f64` 的 Rust 逐位实现仍是接口前提。
- `Yue.F64Cmp`：`Rational::cmp_nonneg_f64` 的整数位级精化模型（6 条）——`leadingZeros128`/`checkedMul128` 建模前导零与 `u128::checked_mul`，`cmpNonnegF64` 逐分支覆盖零值快路径、次正规数、正常数正指数与负指数分支（含 `CheckedMul` 溢出、移位过大与前导零不足快捷方向），证明在 `u32` 范围分子分母与合法非负有限位模式下它等于精确交叉相乘比较 `compare (num * 2^1074) (b.scaled * den)`；不建模 `f64::to_bits()` 位提取、真实硬件指令或 `phases_can_meet_spec` 的完整整数实现。
- `Yue.CertCover`：严格连续证书的频带量化与规格覆盖整数模型（23 条）——`gridCeil` 向上、`gridFloor` 向下量化到 `1/4096` 网格的上下界与最小/最大性、半采样率端点界、单调性、与 Rust 示例一致的 `369/4096`/`738/4096`/`1433/4096` 计算，以及 `ratLe` 精确交叉相乘比较、`CertBoundsModel.covers` 五项检查分解与弱化传递；不建模浮点转网格位模式、整表证书谓词或 Rust 逐位精化。
- `Yue.CertQuantize`：`quantize_pass`/`quantize_pass_ceil`/`quantize_stop_floor`/`quantize_stop` 的精确有理数模型（21 条）——`validBand` 定义 `0 < num/den ≤ 1/2`；显式建模 `passCeilLoop`/`stopFloorLoop` 修正循环并证明在 `gridCeil`/`gridFloor` 上不动；四个函数在合法输入下的 `some`/`none` 精确刻画（`[1, 2047]` 检查）、`18/100 → 737`/`738` 与 `35/100 → 1433`/`1434` 具体值、`1/2 → 2048` 被全部拒绝；向下/向上量化的覆盖方向 `n/4096 ≤ num/den` 与 `num/den ≤ n/4096`；不建模 `f64` 位模式、`floor`/`ceil` 舍入、`is_finite` 或 Rust 源码逐位抽取。
- `Yue.CertPrune`：相位级证书剪枝阈值与单调性模型（15 条）——`RatioLe` 交叉相乘、`RippleOK`/`StopOK` 阈值界及其向上封闭性、`LeastOK` 最小自然数阈值、`DownClosed3` 证书谓词单调性，以及剪枝谓词在最小阈值上为假则排除任何更大证书参数、证书参数在最小阈值上必过剪枝的定理；新增 `SymmetricRow` 与 `least_ripple_max`、`no_slope_prune_false_blocks`、`symmetric_phase_prune_sound`、`symmetric_row_phase_prune_sound`，把 `up=1` 对称行“复误差并入纹波阈值取最大值、无需斜率必要条件”的剪枝判据形式化为无斜率相位谓词的可证剪枝；研究工程 `Fir.Prune`（13 条）已把 `powerOK`/`passOKG`/`stopOKG` 的具体单调性、阈下封闭与布尔分解逐条实例化（`powerOK_den_mono`、`passOKG_mono`、`stopOKG_mono`、`passOKG_eq_tests` 等）。
- `Yue.CertSearch`：阈值二分搜索的整数模型（10 条）——`searchMinAux`/`searchMin` 复刻 `required_ripple_den`/`required_stop_den` 的 `lo=1`、`mid=lo+(hi-lo)/2` 循环；`searchMinAux_spec`/`searchMin_leastOK` 在 `ok` 向上单调、`lo` 以下全假且 `ok hi` 为真的前提下证明返回值是 `LeastOK` 最小值；`rippleOKB`/`stopOKB` 布尔谓词、单调性、零值拒绝与 `searchMin_ripple_leastOK`/`searchMin_stop_leastOK` 把搜索实例化到 `RippleOK`/`StopOK`；斜率误差界分子与 `minimum_slope` 下界由 `Yue.CertSlope` 建模，本模块不建模 `f64` 容差转精确有理数或 `None`（`hi` 失败）分支。
- `Yue.CertSlope`：斜率误差界分子与 `minimum_slope`/`required_slope` 的整数模型（17 条）——`ceilDiv` 的整除刻画与单调性；`errorBoundNum` 精确刻画并在正 `pass_n` 下证明返回 `some` 当且仅当 `slope ≥ from_err`；`from_pi` 的严格不等式刻画与 `from_pi ≤ from_err`、`minimumSlope` 化简；`errorBoundNum` 对 `slope` 反单调；`slopeOKB` 在 `minimum_slope` 以下为假、向上单调，`requiredSlopeModel_leastOK`/`requiredSlopeRustModel_leastOK` 证明 `required_slope` 的二分返回 `SlopeOK` 最小阈值；不建模 `f64` 容差转有理数、`u64`/`u128` 溢出、`pass_n = 0` 或 Rust 源码逐位抽取。
- `Yue.CertPhase`：`phases_can_meet_spec` 的 `PreparedPower::ok` 相位谓词与全相循环整数模型（10 条）——`PreparedPower` 四字段与 `powerOK`/`powerOKB` 精确对应 Rust 判定，`intAbs_nonneg` 与 `powerOK_mono_den` 证明分母向下封闭；`PassPhase` 的纹波/导数与阻带检查 `ripplePhaseOK`/`slopePhaseOK`/`stopPhaseOK` 及可选分支 `phaseCheckAt`/`phaseCheckB`，`List.range up` 全相循环 `phasesLoopB` 与 `∀ p < up` 命题版 `phasesLoopAt` 等价；`phasesLoopAt_downclosed` 给出三参数 `DownClosed3`，`phasesLoopAt_prune_sound` 接到 `CertPrune.phase_prune_of_ripple_stop_thresholds` 得到最小阈值失败即排除所有可行证书；不建模 `BigInt` 逐肢运算、`prepare_*` 自相关/`backward`/`sweep` 数值、`pass_cover`/`stop_cover` 具体公式、行和求和实现或前置控制流（量化与阈值搜索由 `CertQuantize`/`CertSearch`/`CertSlope` 建模）。
- `Yue.ResampleFir`：多相 FIR 数值界与调度模型（21 条）——点积绝对值界（长度 × `ONE.natAbs` × `2^31`）、257 抽头上界、累加与四舍五入偏移不溢出 `i128`、削波输出落在 `[-ONE, ONE]` 与 `i32` 范围、归一化相位对常值输入恒等，以及 `readyCount` 与 `centerAvailable` 等价、`readyCount` 单调与 flush 后达到 `outCount`、分块输出可加且不破坏状态（不覆盖浮点窗系数频响或 Rust 环形缓冲逐位精化）。
- `Yue.Voice`：语音池容量上限、严格更低优先级抢占与 `(priority, id)` 最小 victim、虚拟化时无低优先级可抢占、被抢占者变为停止、`stop`/`revive` 状态机语义（停止后不可复活、仅虚拟语音可复活、池满或非虚拟目标不复活、复活保持优先级与帧位置）、id 唯一且旧 id 严格小于 `next_id`，`start`/`stop`/`revive` 同时保持容量、id 唯一与 id 新鲜三个不变量，以及 `active_ids_into` 的纯函数写入模型（容量不足返回 `activeCount` 错误；容量足够时写入数等于活跃数、只改写前缀为按存储顺序的活跃 id、长度与尾部不变）（不覆盖 `Vec`/整数溢出、`next_id` 32 位回绕、原地可变切片写入与 Rust 实现精化）。

另有 [FIR 解析界研究工程](research/resample-error-bound/)（固定 Mathlib，独立于主证明与 CI）。它覆盖窗与频带、有限谱混叠、中心补偿、定宽点积及环形输出模型，并提供任意设计的通用整数连续频带证书（`Fir.Certificate`）；研究工程共 351 条公开定理，新增 `Fir.Prune` 的证书谓词具体实例化、四阶通带余弦覆盖界 `cos_lower_le_quarter_tight`、`up=1` 对称行实响应复误差界与无斜率纹波复误差界 `symmetric_complex_bound_of_ripple`、任意 `u>0`（含 `u>1` 非对称多相行）的相位分离紧复误差界 `row_pass_complex_tight` / `certificate_pass_rows_tight`，`Fir.RatioCover` 对 Rust `best_ratio_above` / `pass_cover` / `stop_cover` 精确整数公式的覆盖证明 `bestRatioAbove_sound` / `passPickRatio_cover` / `stopPickRatio_cover` 与整表聚合 `certificate_pass_rows_ratio` / `certificate_stop_rows_ratio`，`Fir.RatioQuantize` 对 `quantize_pass_ceil` / `quantize_stop_floor` 的有理网格模型与端到端频带证书 `certificate_pass_rows_at_rated_band` / `certificate_stop_rows_at_rated_band`，`Fir.RatioSlope` 对 `error_bound_num` / `minimum_slope` 的整数模型与实数误差关系 `errorBoundNum_sound` / `certificate_pass_rows_at_rated_band_error_bound` / `certificate_pass_rows_at_rated_band_minimum_slope`，以及 `Fir.RatioSearch` 对 `required_slope` 的带燃料二分搜索模型、`slopeOKB` 单调性与最小阈值 `requiredSlopeRustModel_leastOK` / `certificate_pass_rows_at_rated_band_required_slope`；`Fir.RatioThreshold` 对 `required_ripple_den` / `required_stop_den` 的阈值二分模型、`RippleOK` / `StopOK` 单调性与最小阈值 `requiredRippleRustModel_leastOK` / `requiredStopRustModel_leastOK`，并接到整表通带/阻带端到端证书 `certificate_pass_rows_at_rated_band_required_ripple` / `certificate_stop_rows_at_rated_band_required_stop`；`Fir.RatioMaximize` 对 `maximize_feasible` 的指数探针与二分收紧模型 `upLoopAux_spec` / `downLoopAux_spec` / `binLoopAux_spec`，并证明 `maximizeFeasible_some_spec` 返回可行域最大参数、`maximizeFeasible_none_iff` 刻画无解分支；`Fir.RatioSlope` 新增 `minimumSlope_le_four`、`Fir.RatioThreshold` 新增 `minimumSlope_le_maxGainDenNat`，补齐 `minimum_slope` 的全局上界；`Fir.RatioPreparedPower` 精确建模 `PreparedPower::prepare` / `PreparedPower::ok` 与 `prepare_pass_phase` / `prepare_stop_phase` 的系数级整数谓词，证明 `preparePower_ok_eq_powerOK`、`preparePassPhase_passOKG`、`prepareStopPhase_stopOKG`，并给出不含 `hok` 假设的整表通带/阻带证书 `certificate_pass_rows_at_rated_band_prepared` / `certificate_stop_rows_at_rated_band_prepared`；`Fir.RatioCertify` 建模 `certify_with_mode` 的 `maximizeFeasible` 与 `errorBoundNum` 高层控制流 `certifyWithModeCore_spec`，证明失败分支的完整析取刻画 `certifyWithModeCore_none_iff`，并组装无 `hok` 的整表连续证书 `certifyWithModeCore_certificate`；`Fir.RatioEstimate` 建模 `estimate_band` 理想实数网格与 `initial_ripple` / `initial_slope` 的 clamp 初值估计 `estimateBand` / `initialRippleEstimate` / `initialSlopeEstimate` 及其区间界；`Fir.RatioRows` 把 `PreparedPower` 谓词具体实例化为逐行 `passRippleRowsOK` / `passSlopeRowsOK` / `stopQRowsOK`，证明正数域向下封闭、抽取每相 prepared 检查与 DC/长度不变量，并给出 `certifyWithModeRows_spec`、真正从系数行出发且无需 `hok`/单独 prepared/行假设的 `certifyWithModeRows_certificate`，以及返回 `none` 的四段析取失败刻画 `certifyWithModeRows_none_iff`；`Fir.RatioDriver` 将 `estimate_band` 初值估计、`minimumSlope`、三个 `maximize_feasible` 搜索与具体行谓词组合为 `certifyWithModeRowsEstimate`，证明其成功输出整表通带 `WithinPass` 与阻带幅度界证书 `certifyWithModeRowsEstimate_certificate`，证明量化频带输入下失败分支的精确刻画 `certifyWithModeRowsEstimate_none_iff`；`Fir.F64Cmp` 在自包含 `F64Bits` 上建模 `Rational::cmp_nonneg_f64` / `le_f64` 的整数位级算法并证明与精确交叉相乘 `num·2¹⁰⁷⁴ ≤ scaled(b)·den` 等价 `cmpNonnegF64_eq_exact` / `leF64_eq_true_iff`；`Fir.RatioFloatThreshold` 把位模式容差直接接入 `required_ripple_den` / `required_stop_den` / `required_slope` 的搜索谓词与最小阈值模型 `requiredRippleDenF64Model_leastOK` / `requiredStopDenF64Model_leastOK` / `requiredSlopeF64Model_leastOK`，并给出三条端到端整表证书。`Fir.RatioPrune` 对 Rust `phases_can_meet_spec` 的 `half_len` 剪枝建立整数谓词模型 `phasesCanMeetSpecModel` 与可行证书刻画 `PruneFeasible`，证明任何满足请求容差的可行证书都会通过剪枝 `phasesCanMeetSpecModel_true_of_feasible`，以及剪枝返回 `false` 即排除所有可行证书的逆否定理 `phasesCanMeetSpecModel_false_imp_not_feasible`。`Fir.RatioPruneBridge` 证明顶层 `certifyWithModeRowsEstimate` 成功且输出阈值满足请求 binary64 容差时必为 `PruneFeasible`（`pruneFeasible_of_rowsEstimate_some`），并直接推出该设计不会被剪枝拒绝（`phasesCanMeetSpecModel_true_of_rowsEstimate_some`）；同时把剪枝模型与 `PruneFeasible` 的阻带 `stop_b` 修正为 Rust `stop_cover` 的 `r-d` 约定。`Resampler::continuous_certificate` 与 `yue design` 的 `verified`/`audited` 区分见 [重采样规范](docs/specs/RESAMPLE.md)。

以上主工程证明覆盖的是**整数抽象模型**，不是浮点实现本身。哪些证了、哪些没证、假设是什么，逐条写在 [`docs/proofs/THEOREMS.md`](docs/proofs/THEOREMS.md)。简版边界：

- 证了：定点范围、削波、求和界、Q31 饱和加的满幅/零元/交换律/非结合性见证与增益单位元/零元/值域（`Yue.Fixed`）、实际 `mix` 单路增益项、64 路 `i64` 累加器不溢出、出口输出界与 `mix_into` 纯函数校验/写入模型（`Yue.Acc`）、状态机不变量、诊断首故障、三进制打包可逆、参数帧组合可逆、小节边界时间互逆、RLE 列表级往返与 `65535` 拆分展开一致、`YRL1` 魔数/count/4 字节记录字节层往返与坏魔数/残尾/零游程/count 超上限或不一致拒绝（含错误变体模型）、本地 CAS 的键值语义（不覆盖、幂等、无重复键）、远端拉取的键值存在性与不覆盖、标签比较返回值语义、PDC 补齐与多速率块划分望远镜恒等式、`Fir` 节点点积/输出界/历史长度与分块拼接（`Yue.GraphFir`）、`Biquad` 节点累加器 `i64`/`i128` 界/饱和输出与状态界/恒等/增益/静音语义/分块拼接（`Yue.GraphBiquad`）、重采样相位/中心调度、总输出数代数与 `ceil` 延迟取整代数、固定帧长分包往返与 32 位序号回绕、`YFR1` 头部布局/配置/长度/CRC 短路优先级与序号匹配（`Yue.FrameWire`，CRC 为抽象函数）、`YLA1` 小端/大端字节表往返、字段串编解码精化与头部字段宽度算术、字段流精确长度判定（成功当且仅当字节数等于宽度和，截断/尾随拒绝）、`YLA1` 头部字段偏移与 26 字节长度预检、`YLA1` 字段/长度/CRC 校验短路顺序与错误变体、`YLA1` 解码容器错误 → 序号 → IMA 载荷长度优先级与成功前置条件（`Yue.LossyDecode`）、任意 `beat`/`tick` 时间上取整/ceil 边界/溢出见证（`Yue.Time`）、显式 IEEE CRC32 递推/标准向量/线性与单比特检出（`Yue.Crc32`）、YFR1/YLA1/conceal/编码状态机无副作用与 `u32::MAX` 回绕（`Yue.FrameState`）、`FrameConfig::validate` 边界与载荷上界（`Yue.FrameConfig`）、C1 64 字节 ABI 字段宽度/累计偏移/字段级编解码、保留零判定与 `decode_abi_impulse_v1` 错误短路优先级/成功前置条件（`Yue.Wire`、`Yue.AbiDecode`）、语音池容量/抢占/虚拟化/`stop`/`revive` 状态机/id 不变量与 `active_ids_into` 纯函数前缀/尾部/错误语义（`Yue.Voice`）。
- 没证：f32 与 Q31 的逐位精化（含 `from_f32`/`NaN`/`i16` 映射与 Rust `i32`/`i64` 溢出路径）、Rust `sample_at` 的 `Wide256`/二分与任意 `beat`/`tick` 互逆精化、RLE 的 Rust `i16` 位模式/`usize`/`u32` 截断、`Vec`/切片实现、`try_reserve` 分配失败（`OutOfMemory`）与逐位精化（整数模型上的字节层往返、校验顺序/错误变体与 65535 拆分已由 `Yue.Rle` 覆盖）、本地 CAS 的文件系统原子性/并发、远端 HTTP 报文解析/超时/响应上限/令牌校验或服务端行为、SHA-256/HMAC 的密码学安全性、清单签名的常数时间执行与密钥管理、图执行器内存状态与逐位精化（拓扑排序存在性、无环可达、最长路径与总延迟已由 `Yue.GraphTopo` 建模，`Biquad` 节点累加器界/饱和输出与状态界/恒等与分块拼接已由 `Yue.GraphBiquad` 建模）、`Biquad` 系数极点稳定性判据/频响、Rust 小端字节数组读写/`Vec` 追加与 trait 实现精化、丢包补偿音质与真实 Opus 位流；有损适配容器的 Rust 实现精化（校验顺序、错误变体、CRC32 递推/检错、状态机无副作用与解码序号/IMA 载荷长度优先级已有整数模型）、IMA ADPCM 的量化失真/信噪比界与 Rust `i16` 位级精化（数值界与饱和已由 `Yue.AdpcmState` 建模）、外部后端工厂、零阶保持重采样的频响/失真界、严格连续证书的频带量化方向与精确规格覆盖由 `Yue.CertCover` 建模，`quantize_pass`/`quantize_pass_ceil`/`quantize_stop_floor`/`quantize_stop` 的精确有理数量化与修正循环由 `Yue.CertQuantize` 建模（`f64` 位模式、`floor`/`ceil` 舍入与数值溢出仍未建模），建议容差链路的固定二进网格向上取整与 binary64 位解码/`next_up`/最小覆盖选择由 `Yue.CertSuggest`/`Yue.F64Upper` 建模，`u32` 范围的 IEEE-754 RNE 除法由 `Yue.F64Round` 建模，`cmp_nonneg_f64` 的整数比较算法由 `Yue.F64Cmp` 建模（真实硬件除法指令、`to_bits`/`le_f64` 与 `cmp_nonneg_f64` 的 Rust 源码逐位精化仍为接口前提，零对次正规数的比较误判已修复并补宿主位级边界测试），相位剪枝阈值与单调性及 `up=1` 对称行合并阈值剪枝由 `Yue.CertPrune` 建模，斜率误差界分子、`minimum_slope` 下界与 `required_slope` 整数二分由 `Yue.CertSlope` 建模（研究工程 `Fir.Prune` 已实例化到具体证书谓词；相位谓词与全相循环已由 `Yue.CertPhase` 建模，但 `BigInt` 逐肢实现、`prepare_*` 自相关/`backward`/`sweep` 数值、`pass_cover`/`stop_cover` 具体有理公式、行和与前置控制流仍未形式化，`f64` 容差转精确有理数与数值溢出仍未建模），研究工程 `Fir.Certificate` 另给出四阶通带覆盖界与 `up=1` 对称行复误差界，多相 FIR 研究模型到 Rust 流式实现的源码级逐位精化仍未完成（点积/位宽/削波界与调度分块模型已由 `Yue.ResampleFir` 覆盖）、混音 `Vec`/切片/`usize`/`u32`、排序分配、原地别名与 Rust 逐位精化（`Yue.Acc` 已覆盖整数列表模型上的累加界、输出界与校验/写入语义）、语音池 `Vec`/整数溢出、`next_id` 32 位回绕、原地可变切片/别名与 Rust 精化（`Yue.Voice` 已覆盖容量/抢占/虚拟化/`stop`/`revive` 离散模型与 `active_ids_into` 纯函数写入语义）、PHYS-AUDIO 离线桥的 JSON 解析/浮点 `f32` 位模式与 `1e-6` 法线容差/参考渲染/WAV 对拍判据与 Rust ABI 解码器逐位精化（ABI 整数布局与错误优先级已由 `Yue.Wire`/`Yue.AbiDecode` 覆盖）、连续声波/房间声学、感知音质、真实硬件时序、FFT 浮点误差界。

## 与“物理音频”项目的兼容

`yue` 不实现物理建模。它把物理侧的输出当作**事件流**：一条 `Impulse` 携带时刻、位置、法线、能量、材质 id，`yue` 负责把它变成可混音的样本并保留来源。

接口契约、版本化 C ABI 草案、golden impulse 测试向量、以及向对方仓库提 PR 的步骤，见 [`docs/integration/PHYS-AUDIO.md`](docs/integration/PHYS-AUDIO.md)；`yue-phys` 的解析/渲染/对拍/ABI 解码细节见 [`docs/specs/PHYS.md`](docs/specs/PHYS.md)；提交给 PHYS-AUDIO 的独立 C0 提案与校验脚本见 [`docs/interop/yue-c0.md`](docs/interop/yue-c0.md) 与 [`docs/interop/README.md`](docs/interop/README.md)（C0 issue 已提至 [`bfxh/BSHSQ#325`](https://github.com/bfxh/BSHSQ/issues/325)，PR [`bfxh/BSHSQ#326`](https://github.com/bfxh/BSHSQ/pull/326) 已合入 `main`（squash `acafcc3`），同一组 golden 已在 BSHSQ checkout 中校验通过；BSHSQ `7ca6734` 已补 C0 参考渲染入口，4 个合法 golden 的联合 WAV 逐字节一致、`bad_normal` 双方拒绝；64 字节 C ABI 已由 `yue-abi` 导出安全 C ABI 并通过 C 冒烟程序，`scripts/check_bshsq_abi.sh` 已与 BSHSQ `7ca6734` 的 `vxl-phys-acoustics` 静态库实际联合链接：C 程序调用 `yue_phys_decode_impulse_v1` 解码，再交给 BSHSQ `render_c0_impulses` 渲染，单条/延迟/双事件/静音 PCM16 样例一致）。当前 `yue` 侧已实现 **C0 解析校验**、**C1 离线参考桥 + golden 自测 + ABI 整数布局模型**与 **C ABI 导出**；C2 实时回调不做。

## 状态与路线

当前是 **M1 内容库（本地 CAS + 清单签名 + 远端对象存储）+ M2 图执行器（含多相 FIR 边重采样接入）+ M3 帧编码接口层（PCM16 参考帧容器 + 有损后端适配层与 IMA ADPCM 后端 + 外部工厂骨架）+ M4 PHYS-AUDIO C1 离线桥（`yue` 侧）**。

- [x] 17 个 crate，429 个 `#[test]`（全仓 430 passed；25 个集成/一致性测试文件与 29 个 CLI 端到端用例；`--all-features` 编译 `external-backend` 测试）
- [x] 除 `yue-abi` 仅放行 C 导出 `no_mangle` 属性（`deny(unsafe_code)`，无 unsafe 块/函数）外，全仓 `forbid(unsafe_code)`；`missing_docs`、workspace 统一 lint
- [x] Lean 4 证明工程可编译，1101 个定理（新增 `F64Cmp` `cmp_nonneg_f64` 整数位级精化模型（6 条）、`F64Round` RNE 除法与 `upper_f64` 最小覆盖端到端模型（45 条）、`CertPrune` 相位剪枝阈值模型与对称行合并阈值剪枝（15 条）、`CertSearch` 阈值二分搜索整数模型（10 条）、`CertSlope` 斜率误差界分子与 `minimum_slope`/`required_slope` 整数模型（17 条）、`CertPhase` 相位谓词与全相循环模型（10 条）、`F64Upper` binary64 位模式与 `upper_f64` 最小覆盖模型（26 条）、`CertSuggest` 证书建议容差二进向上取整模型（20 条）、`CertCover` 严格连续证书频带量化与规格覆盖模型（23 条）、`CertQuantize` 四个 `quantize_*` 函数的精确有理数模型与修正循环（21 条）、`Square` 平方模型 `Yue.GraphSquare`、`Min`/`Max` 选择模型 `Yue.GraphMinMax`、`Const` 常量源模型 `Yue.GraphConst`、`Bias` 节点整数模型 `Yue.GraphBias`、`Abs` 节点整数模型 `Yue.GraphAbs`、`Clamp` 节点整数模型 `Yue.GraphClamp`、`DcBlock` 节点整数流式模型 `Yue.GraphDcBlock`、`Slew` 节点整数流式模型 `Yue.GraphSlew`、`Mul` 节点整数配对模型 `Yue.GraphMul`、`OnePole` 节点整数流式模型 `Yue.GraphOnePole`、`Biquad` 节点整数流式模型 `Yue.GraphBiquad`、`Fir` 节点整数流式模型 `Yue.GraphFir`、IMA 数值安全 `Yue.AdpcmState`、图拓扑/最长延迟 `Yue.GraphTopo`、多相 FIR 数值界与调度 `Yue.ResampleFir`、显式 IEEE CRC32 模型 `Yue.Crc32`、帧解码/编码/conceal 状态机无副作用 `Yue.FrameState`、`FrameConfig::validate` 边界 `Yue.FrameConfig`、任意 `beat`/`tick` 时间模型 `Yue.Time`，以及 YLA1 有损解码错误优先级 `Yue.LossyDecode`、YFR1 帧容器校验 `Yue.FrameWire`、C1 ABI 解码优先级 `Yue.AbiDecode`、HTTP 响应头 `Yue.Http`、C ABI 错误码 `Yue.Abi`、Voice 淘汰顺序/id 回绕、mix 长度上限、PHYS 行/事件上限模型）
- [x] `yue-bank` 本地 CAS：内容寻址对象布局、原子写入、读回校验、清单核对、`yue store` 命令
- [x] `yue-bank` 清单签名：流式 SHA-256、HMAC-SHA256（RFC 4231 向量）、分离式 `ManifestSignature` 与 `yue sign` / `verify-signature` 命令（规范见 `docs/specs/AUTH.md`）
- [x] `yue-bank` 远端对象存储：`ObjectBackend` 传输抽象、`RemoteStore` 带 SHA-256 校验的推拉/清单同步、纯 std HTTP/1.1 `HttpRemote`（Bearer 令牌、超时与响应体上限、损坏字节拒绝落盘）与 `yue remote push|pull|check` 命令（规范见 `docs/specs/REMOTE.md`）
- [x] M2 语音池：`yue-voice` 新增 `active_ids_into` 零分配活跃 id 查询（容量不足不改缓冲）；`Yue.Voice` 92 条定理覆盖容量上限、严格更低优先级抢占、`(priority, id)` 最小 victim、虚拟化、`stop`/`revive` 状态机、id 不变量、`active_ids_into` 前缀/尾部/错误语义、保留上限淘汰顺序（先 `Stopped` 后 `Virtual`）及 id 回绕抽象模型；规范见 `docs/specs/VOICE.md`
- [x] M2 基础：`yue-graph` 多速率 + PDC 图执行器（`Source`/`Gain`/`Mix`/`Fir`/`Biquad`，默认边重采样为多相 FIR（`ZeroOrderHold` 显式可选），`process_block` 零堆分配，扇入 ≤64 编译期校验，`Fir` 节点为 1..=257 抽头 Q31 因果卷积、固有延迟 `(L-1)/2` 计入 PDC；规范见 `docs/specs/GRAPH.md`）
- [x] M2 双二阶节点：`yue-graph` 新增 `Op::Biquad` 与 `ExecNode::biquad`，Q1.30 转置直接 II 型（`a0` 归一化为 `ONE`），系数用 `i64` 存放并限制在 `[-BIQUAD_COEF_MAX, BIQUAD_COEF_MAX] = [-2·ONE, 2·ONE]`（越界返回 `BiquadCoefOutOfRange`，缺系数/非双二阶携带系数返回 `InvalidBiquad`）；每步三处 `i128` 累加后四舍五入右移 30 并削波到 `[-ONE, ONE]`，两个状态同样削波，因此任意合法系数（含不稳定极点）下状态与输出都不会溢出；零固有延迟，声明的 `latency` 照常用节点延迟线实现；热路径零堆分配。规范见 `docs/specs/GRAPH.md`
- [x] M2 重采样器：`yue-resample` 多相 FIR 有理速率重采样（Q31、每相位归一化、确定性窗函数 sinc、流式 `process_into`/`flush_into` 零堆分配、错误预检不改状态；规范见 `docs/specs/RESAMPLE.md`）
- [x] M2 FIR 接入：`ResampleMode::PolyphaseFir` 经 `compile_exec_with_resampling` / `Executor::prepare_with_resampling` 接入异速率边，前瞻延迟计入 PDC，源块增量驱动流式重采样器，热路径零分配（自 2027-01-01 起为默认边模式，`ZeroOrderHold` 显式兼容保留）
- [x] CI：格式、clippy、测试、文档、证明、仓库治理、C ABI 冒烟、Release 基准冒烟/制品、cargo-fuzz 构建/带语料短时运行与 nightly ASan 冒烟
- [x] 性能基准：`yue-bench` 零依赖基准覆盖图执行器热路径、FIR 重采样、FFT 卷积、混音、SHA-256、RLE、语音池，CI 输出 JSON 制品并检查宽松回归上限（见 `docs/results/BENCH.md`）
- [x] M2 回调节拍基准：新增 `yue-cli --bin yue-callback-bench`，把 `yue-graph` 执行器当作 48 kHz、64 帧（≈1.333 ms 块周期）音频回调，共 5 轮 × 7,500 次 `process_block`（37,500 次）统计每块耗时 P50/P90/P99/最大值与截止期错失数；被测图含 48 kHz/44.1 kHz 两路源（后者经 147/160 多相 FIR 边）、`OnePole`/`Gain`/`Biquad`/`Fir` 与 4 路 `Mix`，本机参考 p50 ≈ 7.8 µs、p99 ≈ 15.2 µs、错失 0（软件节拍，非真实音频设备/实时内核测量，也不是证明）；`scripts/check_callback_bench.py` 校验 JSON 字段/百分位单调/宽松上限并随 CI 制品上传。规范与边界见 `docs/results/BENCH.md` 与 `docs/results/NEGATIVE.md`
- [x] M2 单极点节点：`yue-graph` 新增 `Op::OnePole(i32)` 与 `ExecNode::onepole`，Q1.30 平滑系数 `k` 必须在 `[0, ONE]`（越界返回 `OnePoleCoefOutOfRange`），差分方程 `y[n] = sat((k*x[n] + (ONE - k)*y[n-1] + HALF) >> 30)`，每步输出削波到 `[-ONE, ONE]`；`k = ONE` 为恒等直通、`k = 0` 保持上一输出（零初态保持静音），零固有延迟（`with_latency` 照常用节点延迟线实现），热路径零堆分配、每节点 1 个 `i32` 状态。新增 4 个 `yue-graph` 单测（校验/错误变体、恒等/保持/脉冲响应、16 组随机系数对拍与有界性、跨空块分块/延迟线/多相 FIR 边后接 OnePole）、`yue-conformance` 30 组含 `OnePole` 的随机混合多速率 DAG（ZOH/PolyphaseFir）分块一致性测试，并扩展 graph fuzz、确定性 graph 冒烟与 `onepole_smooth` 语料种子（10 组共 60 个）。新增 Lean `proofs/Yue/GraphOnePole.lean` 24 条定理（`onePoleStep`/`onePolePush`/`onePoleRun` 的凸组合累加器 `ONE²` 界、加 `HALF` 的 `i64` 安全、削波输出/状态 `i32` 与 `[-ONE, ONE]` 界、`k = ONE` 恒等、`k = 0` 保持、`x = y` 不动点、零输入静音、常值流不动点与分块拼接，主证明工程共 33 个模块、681 条定理）；同步 `docs/specs/GRAPH.md`、`docs/proofs/THEOREMS.md`、`docs/results/NEGATIVE.md`、`proofs/README.md` 与 `README.md`。
- [x] M2 FIR 默认边模式评估：新增 `crates/yue-conformance/tests/graph_edge_resample_eval.rs` 4 个测试量化 ZOH 与 `PolyphaseFir` 的差异（2× 上采样镜像 ZOH −16.0 dB vs FIR −93.8 dB；2× 下采样带外音折返 ZOH 0.0 dB vs FIR 压到测量噪声底；`1/1→2/1`/`2/1→1/1`/`147/160→1/1`/`1/1→147/160` 的 `total_latency_base`：ZOH 0、FIR 16/16/18/33；同速率图两种模式逐样本一致），`yue-callback-bench` 新增 `--zoh` 模式（同图 p50 7.8 µs vs 3.3 µs、p99 14.8 µs vs 5.5 µs、均 0 错失）。数据与建议见 `docs/results/RESAMPLE-EDGE-EVAL.md`，`docs/governance/adr/0003-edge-resample-default-mode.md` 状态 `proposed`（建议下一次 minor 把默认边模式切到 `PolyphaseFir`，本次未改默认行为）
- [x] M2 乘法（VCA）节点：`yue-graph` 新增 `Op::Mul` 与 `ExecNode::mul`，双输入 Q31 乘法 `y[n] = sat((a[n]*b[n] + HALF) >> 30)`（`HALF = 2^29`，`i128` 乘积，加 `HALF` 后右移 30 并削波到 `[-ONE, ONE]`），输入必须恰好 2 路（否则返回 `BadArity`），零固有延迟（`with_latency` 照常用节点延迟线实现）、无每节点状态、热路径零堆分配；交换两输入结果不变、乘 `ONE` 在值域内恒等、乘 `0` 归零。新增 4 个 `yue-graph` 单测（arity 校验、边界值与接线对称、16 组随机输入对独立参考实现逐样本对拍且输出有界、跨空块分块/延迟线/两路异速率输入含多相 FIR 边后接 `Mul`）、`yue-conformance` 30 组含 `Mul` 节点的随机混合多速率 DAG（ZOH/PolyphaseFir）分块一致性测试，并扩展 graph fuzz、确定性 graph 冒烟与 `mul_vca` 语料种子（10 组共 61 个）。新增 Lean `proofs/Yue/GraphMul.lean` 25 条定理（乘积 `ONE²` 界、加 `HALF` 的 `i64` 安全、输出 `[-ONE, ONE]` 与 `i32` 界、交换律、乘 `ONE` 恒等、乘 `0` 归零、两边取负不变、边界值精确结果、等长配对输出个数保持与有界、`mulRun_append` 分块拼接、`mulRun_comm` 与全 `ONE`/全 `0` 流化简，主证明工程共 34 个模块、706 条定理）；同步 `docs/specs/GRAPH.md`、`docs/proofs/THEOREMS.md`、`docs/results/NEGATIVE.md`、`proofs/README.md` 与 `README.md`。
- [x] M2 压摆率限制（Slew）节点：`yue-graph` 新增 `Op::Slew(i64)` 与 `ExecNode::slew`，`step` 为每样本最大变化量（Q1.30 差值，必须在 `[0, MAX_SLEW_STEP]`，`MAX_SLEW_STEP = 2·ONE = 2^31`，越界返回 `SlewStepOutOfRange`），非单输入返回 `BadArity`；设上一输出为 `y`、输入为 `x`，`x - y > step` 时 `y' = y + step`、`x - y < -step` 时 `y' = y - step`、否则 `y' = x`，结果削波到 `[-ONE, ONE]`（值域内且 `step ≥ 0` 时分支值介于 `y` 与 `x` 之间，削波不改变值；差值用 `i64` 避免 `2·ONE` 溢出 `i32`）；`step = 0` 保持上一输出（零初态静音）、`step = 2·ONE` 在值域内恒等直通、`x = y` 是不动点；零固有延迟（`with_latency` 照常用节点延迟线实现）、每节点 1 个 `i32` 状态、热路径零堆分配。新增 4 个 `yue-graph` 单测（arity 与步长范围校验、`step = 0` 保持/`MAX_SLEW_STEP` 恒等/`ONE/4` 四步斜坡、16 组随机步长与输入对独立参考实现逐样本对拍且输出有界并核对每步变化量 ≤ `step`、跨空块分块/延迟线/多相 FIR 边后接 `Slew`）、`yue-conformance` 30 组含 `Slew` 节点的随机混合多速率 DAG（ZOH/PolyphaseFir）分块一致性测试，并扩展 graph fuzz、确定性 graph 冒烟与 `slew_declick` 语料种子（10 组共 62 个）。新增 Lean `proofs/Yue/GraphSlew.lean` 23 条定理（未削波分支值在 `[-ONE, ONE]`、输出 `[-ONE, ONE]` 与 `i32` 界、`step = 0` 保持、`step ≥ 2·ONE` 恒等、`x = y` 不动点、零输入静音、单步变化量受 `step` 限制、输出介于旧状态与输入之间，以及 `slewRun` 输出个数保持、任意输出有界、初态有界下最终状态有界、`slewRun_append` 分块拼接、`step = 0` 常值流、`step ≥ 2·ONE` 恒等流、零输入流与常值流不动点，主证明工程共 35 个模块、729 条定理）；同步 `docs/specs/GRAPH.md`、`docs/proofs/THEOREMS.md`、`docs/results/NEGATIVE.md`、`proofs/README.md` 与 `README.md`。
- [x] M2 隔直高通（DcBlock）节点：`yue-graph` 新增 `Op::DcBlock(i32)` 与 `ExecNode::dcblock`，`r` 为 Q1.30 反馈系数，必须在 `[0, ONE]`（越界返回 `DcBlockCoefOutOfRange`），非单输入返回 `BadArity`；差分方程为 `y[n] = sat(((x[n] - x[n-1]) * ONE + r * y[n-1] + HALF) >> 30)`（`HALF = 2^29`，初值 `x[-1] = y[-1] = 0`），每步输出削波到 `[-ONE, ONE]` 并作为新的 `y` 状态、当前输入记为新的 `x1` 状态；`(x - x1) * ONE` 界 `2·ONE²`、加 `r * y1`（界 `ONE²`）后总界 `3·ONE²`，加 `HALF` 后远小于 `i64` 上界（`i128` 中间量）；`r = ONE` 且 `y1 = x1` 时在值域内恒等直通、`r = 0` 是饱和一阶差分（常值输入首样本直通后归零）、零初态首样本直通为 `clip(x)`；零固有延迟（`with_latency` 照常用节点延迟线实现）、每节点 2 个 `i32` 状态 `(x1, y1)`、热路径零堆分配。新增 4 个 `yue-graph` 单测（arity 与系数范围校验、`r = ONE` 恒等/`r = 0` 差分与常值归零/`r = ONE/2` 常值指数衰减、16 组随机系数与输入对独立参考实现逐样本对拍且输出有界、跨空块分块/延迟线/多相 FIR 边后接 `DcBlock`）、`yue-conformance` 30 组含 `DcBlock` 节点的随机混合多速率 DAG（ZOH/PolyphaseFir）分块一致性测试，并扩展 graph fuzz、确定性 graph 冒烟与 `dcblock_remove` 语料种子（10 组共 63 个）。新增 Lean `proofs/Yue/GraphDcBlock.lean` 26 条定理（累加器界 `3·ONE²`、加 `HALF` 仍在 `i64` 范围、输出 `[-ONE, ONE]` 与 `i32` 界、零初态首样本直通、`r = ONE` 且 `y1 = x1` 时恒等并给出零初态整条流恒等、`r = 0` 饱和一阶差分、零输入静音、输出个数保持、任意输出有界、合法初态下最终状态两个分量有界、`dcRun_append` 分块拼接，以及 `r = 0` 常值输入首样本直通后归零并进入稳态 `(c, 0)`，主证明工程共 36 个模块、755 条定理）；同步 `docs/specs/GRAPH.md`、`docs/proofs/THEOREMS.md`、`docs/results/NEGATIVE.md`、`proofs/README.md` 与 `README.md`。
- [x] M2 硬限幅（Clamp）节点：`yue-graph` 新增 `Op::Clamp(i32)` 与 `ExecNode::clamp`，`limit` 为 Q1.30 限幅值，必须在 `[0, ONE]`（越界返回 `ClampLimitOutOfRange`），非单输入返回 `BadArity`；每个节点样本计算 `y[n] = clamp(x[n], -limit, limit)`（`x > limit` 取 `limit`，`x < -limit` 取 `-limit`，否则直通）。`0 ≤ limit` 时输出对任意输入恒在 `[-limit, limit]`，`limit = ONE` 在值域内恒等直通（对任意输入等于 `clip(x)`），`limit = 0` 恒为静音；幂等、关于 0 对称、关于输入单调不降；零固有延迟（`with_latency` 照常用节点延迟线实现）、无每节点状态、热路径零堆分配。新增 4 个 `yue-graph` 单测（arity 与限幅值范围校验、`limit = ONE` 恒等/`limit = 0` 静音/`limit = ONE/2` 削波边界与内部直通/对称与幂等、16 组随机限幅值与输入对独立参考实现逐样本对拍且输出在 `[-limit, limit]`、跨空块分块/延迟线/多相 FIR 边后接 `Clamp`）、`yue-conformance` 30 组含 `Clamp` 节点的随机混合多速率 DAG（ZOH/PolyphaseFir）分块一致性测试，并扩展 graph fuzz、确定性 graph 冒烟与 `clamp_limit` 语料种子（10 组共 64 个）。新增 Lean `proofs/Yue/GraphClamp.lean` 26 条定理（输出恒在 `[-limit, limit]`、`limit ≤ ONE` 时 `[-ONE, ONE]`/`i32` 界、`|x| ≤ limit` 直通、`limit ≤ x → limit`、`x ≤ -limit → -limit`、零输入保持、`limit = 0` 恒静音、`limit = ONE` 退化为 `clip` 且值域内恒等、幂等、对称、单调、非负/非正保持，以及 `clampRun` 输出个数保持、任意输出有界、`clampRun_append` 分块拼接、幂等、`limit = ONE` 恒等、`limit = 0` 全零、零输入保持与全 ≥ `limit`/全 ≤ `-limit` 流常值化，主证明工程共 37 个模块、781 条定理）；同步 `docs/specs/GRAPH.md`、`docs/proofs/THEOREMS.md`、`docs/results/NEGATIVE.md`、`proofs/README.md` 与 `README.md`。
- [x] M2 全波整流（Abs）节点：`yue-graph` 新增 `Op::Abs` 与 `ExecNode::abs`，单输入全波整流，非单输入返回 `BadArity`；每个节点样本计算 `y[n] = |x[n]|`（`x < 0` 取 `-x`，否则直通）。输入在 `[-ONE, ONE]` 时输出恒非负且在 `[0, ONE]` 内（`-x` 不会在 `i32` 上溢出），关于 0 对称、幂等、非负输入直通；零固有延迟（`with_latency` 照常用节点延迟线实现）、无每节点状态、热路径零堆分配。新增 4 个 `yue-graph` 单测（单输入 arity 校验、探针值与对称/幂等/非负语义、16 组随机输入对独立参考实现逐样本对拍且输出在 `[0, ONE]`、跨空块分块/延迟线/多相 FIR 边后接 `Abs`）、`yue-conformance` 30 组含 `Abs` 节点的随机混合多速率 DAG（ZOH/PolyphaseFir）分块一致性测试，并扩展 graph fuzz、确定性 graph 冒烟与 `abs_rectify` 语料种子（10 组共 65 个）。新增 Lean `proofs/Yue/GraphAbs.lean` 23 条定理（输出非负、值域内输出 `[0, ONE]`/`i32` 界、零输入保持、非负/非正语义、对称、幂等、`x ≤ |x|` 与 `-x ≤ |x|`、非负区间单调，以及 `absRun` 输出个数保持、输出全非负、任意输出有界、`absRun_append` 分块拼接、幂等、对称输入流输出相同、零输入流保持、非负输入流恒等与常值流常值化，主证明工程共 38 个模块、804 条定理）；同步 `docs/specs/GRAPH.md`、`docs/proofs/THEOREMS.md`、`docs/results/NEGATIVE.md`、`proofs/README.md` 与 `README.md`。
- [x] M2 直流偏置（Bias）节点：`yue-graph` 新增 `Op::Bias(i32)` 与 `ExecNode::bias`，`bias` 为 Q1.30 偏置值，必须在 `[-ONE, ONE]`（越界返回 `BiasOutOfRange`），非单输入返回 `BadArity`；每个节点样本计算 `y[n] = sat(x[n] + bias)`（和落在 `[-2·ONE, 2·ONE]`，用 `i64` 计算后削波到 `[-ONE, ONE]`）。`bias = 0` 在值域内恒等、零输入输出 `bias`、`bias = ONE` 把非负输入推满幅、`bias = -ONE` 把非正输入推负满幅、两个满幅端点有精确结果；偏置与样本可交换、对样本与偏置分别单调不降；零固有延迟（`with_latency` 照常用节点延迟线实现）、无每节点状态、热路径零堆分配。新增 4 个 `yue-graph` 单测（单输入 arity 与偏置值范围校验、`bias = 0` 恒等/`bias = ONE/4` 平移/`bias = ±ONE` 饱和/单调与同时取负对称、16 组随机偏置与输入对独立参考实现逐样本对拍且输出在 `[-ONE, ONE]`、跨空块分块/延迟线/多相 FIR 边后接 `Bias`）、`yue-conformance` 30 组含 `Bias` 节点的随机混合多速率 DAG（ZOH/PolyphaseFir）分块一致性测试，并扩展 graph fuzz、确定性 graph 冒烟与 `bias_offset` 语料种子（10 组共 66 个）。新增 Lean `proofs/Yue/GraphBias.lean` 25 条定理（输出恒在 `[-ONE, ONE]`/`i32` 界、`bias = 0` 值域内恒等、零输入输出偏置、和不越界时等于 `x + bias`、上下满幅饱和、满幅端点精确结果、偏置与样本可交换、削波与偏置对样本/偏置单调不降、`bias = ONE` 对非负输入饱和、`bias = -ONE` 对非正输入饱和，以及 `biasRun` 输出个数保持、任意输出有界、`biasRun_append` 分块拼接、`bias = 0` 恒等、零输入流输出全 `b` 与常值流常值化，主证明工程共 39 个模块、829 条定理）；同步 `docs/specs/GRAPH.md`、`docs/proofs/THEOREMS.md`、`docs/results/NEGATIVE.md`、`proofs/README.md` 与 `README.md`。
- [x] M2 内部常量源（Const）节点：`yue-graph` 新增 `Op::Const(i32)` 与 `ExecNode::constant`，零输入内部常量源，`value` 为 Q1.30 常量值，必须在 `[-ONE, ONE]`（越界返回 `ConstOutOfRange`），带输入返回 `BadArity`；每个节点样本输出 `value`，不占用外部 `sources` 缓冲槽位（`source_nodes` 只列 `Source` 节点）；零固有延迟（声明的 `latency` 由节点延迟线实现，延迟期间输出 0）、无状态、热路径零堆分配。新增 4 个 `yue-graph` 单测（零输入 arity 与常量值范围校验、无外部 `sources` 时跨空块输出恒定值与作为 `Mix` 输入与外部源饱和相加且源槽位只计 `Source`、16 组随机常量值对拍且输出有界、跨空块分块/`with_latency` 延迟线前导 0/多相 FIR 边后接 `Gain` 整块逐块一致）、`yue-conformance` 30 组含 `Const` 节点（部分图无外部 `Source`）的随机混合多速率 DAG（ZOH/PolyphaseFir）分块一致性测试，并扩展 graph fuzz、确定性 graph 冒烟与 `const_dc` 语料种子（10 组共 67 个）。新增 Lean `proofs/Yue/GraphConst.lean` 14 条定理（`constRun` 输出长度保持、所有输出等于 `c`、`|c| ≤ ONE` 时输出 `[-ONE, ONE]`/`i32` 界、空流/单步展开、等于 `n` 个 `c` 重复列表、非空、逐块拼接 `constRun_append`、`c = 0`/`ONE`/`-ONE` 特例、映射 `f` 得到 `f c` 常值流与长度 1 为 `[c]`，主证明工程共 40 个模块、843 条定理）；同步 `docs/specs/GRAPH.md`、`docs/proofs/THEOREMS.md`、`docs/results/NEGATIVE.md`、`proofs/README.md` 与 `README.md`。
- [x] M2 取小/取大（Min/Max）选择节点：`yue-graph` 新增 `Op::Min`、`Op::Max` 与 `ExecNode::min`/`ExecNode::max`，双输入选择节点，输入必须恰好 2 路（否则 `BadArity`），零固有延迟（`with_latency` 照常用节点延迟线实现）、无每节点状态、热路径零堆分配；每个节点样本计算 `y[n] = min(a[n], b[n])` / `y[n] = max(a[n], b[n])`（两路输入按各自输入边到达并补齐），两路输入在 `[-ONE, ONE]` 时输出也在 `[-ONE, ONE]`；交换两输入结果不变、幂等、结合律、吸收律 `min(a, max(a, b)) = a`/`max(a, min(a, b)) = a`，值域内 `min(x, ONE) = x`、`min(x, -ONE) = -ONE`、`max(x, -ONE) = x`、`max(x, ONE) = ONE`。新增 4 个 `yue-graph` 单测（双输入 arity 校验与 `pad`/延迟校验、探针值与格语义、16 组随机输入对独立参考实现逐样本对拍且输出有界、跨空块分块/`with_latency(2)` 延迟线/两路异速率输入含多相 FIR 边后接 `Min`/`Max`）、`yue-conformance` 30 组含 `Min`/`Max` 节点的随机混合多速率 DAG（ZOH/PolyphaseFir）分块一致性测试，并扩展 graph fuzz、确定性 graph 冒烟与 `min_pair`、`max_pair` 语料种子（10 组共 69 个）。新增 Lean `proofs/Yue/GraphMinMax.lean` 42 条定理（`minVal`/`maxVal`/`minRun`/`maxRun` 的界、交换/幂等/结合律、条件式左右选择、吸收律、与满幅端点化简、等长配对输出个数保持/有界与分块拼接，主证明工程共 41 个模块、885 条定理）；同步 `docs/specs/GRAPH.md`、`docs/proofs/THEOREMS.md`、`docs/results/NEGATIVE.md`、`proofs/README.md` 与 `README.md`。
- [x] M2 平方（Square）整形节点：`yue-graph` 新增 `Op::Square` 与 `ExecNode::square`，单输入 waveshaper，非单输入返回 `BadArity`；每个节点样本计算 `y[n] = sat((x[n] * x[n] + HALF) >> 30)`（`HALF = 2^29`，`i128` 平方后加 `HALF`、右移 30 并削波到 `[-ONE, ONE]`）。输入在 `[-ONE, ONE]` 时输出恒非负且在 `[0, ONE]` 内（`±ONE → ONE`、`0 → 0`、`±HALF → ONE/4`），关于 0 对称、非负区间单调不降；零固有延迟（`with_latency` 照常用节点延迟线实现）、无每节点状态、热路径零堆分配。新增 4 个 `yue-graph` 单测（单输入 arity 校验、探针值与对称/非负/单调语义、16 组随机输入对独立参考实现逐样本对拍且输出在 `[0, ONE]`、跨空块分块/`with_latency(2)` 延迟线/多相 FIR 边后接 `Square`）、`yue-conformance` 30 组含 `Square` 节点的随机混合多速率 DAG（ZOH/PolyphaseFir）分块一致性测试，并扩展 graph fuzz、确定性 graph 冒烟与 `square_shaper` 语料种子（10 组共 70 个）。新增 Lean `proofs/Yue/GraphSquare.lean` 23 条定理（平方非负、平方加偏移非负与 `i64` 安全、输出 `[0, ONE]`/`i32` 界、对称、`0`/`±ONE`/`HALF` 精确结果，以及 `squareRun` 输出个数保持、任意输出有界且非负、分块拼接、输入取负不变与全零流保持，主证明工程共 42 个模块、908 条定理）；同步 `docs/specs/GRAPH.md`、`docs/proofs/THEOREMS.md`、`docs/results/NEGATIVE.md`、`proofs/README.md` 与 `README.md`。
- [x] M2 默认边模式切换（ADR-0003）：`compile_exec` / `Executor::prepare` 默认边重采样切到 `PolyphaseFir`，`ZeroOrderHold` 保留为显式选项；新增 `default_edge_mode_is_polyphase_fir_and_zoh_stays_explicit` 回归测试；同步 `GRAPH.md`/`RESAMPLE.md`/`SCOPE.md`/`NEGATIVE.md`/`RESAMPLE-EDGE-EVAL.md`/`CHANGELOG.md`
- [ ] M2 后续：更多图算子/调度、真实音频设备回调基准（需硬件，软件节拍基准已由 `yue-callback-bench` 覆盖）
- [x] M3 接口层：`yue-codec::frame` 提供 `FrameEncoder`/`FrameDecoder`、Opus 类采样率/帧时长配置（`FrameConfig::opus_class`）与纯 std PCM16 参考帧容器 `YFR1`（26 字节头、32 位序号回绕、CRC32、严格错误预检、静音丢包补偿；规范见 `docs/specs/FRAME.md`）
- [x] M3 适配层：`yue-codec::adapter` 提供 `LossyBackend` 后端 trait、`LossyEncoder`/`LossyDecoder` 适配（`YLA1` 26 字节头、32 位序号、CRC32、错误阶段映射、失败无副作用）与内置 IMA ADPCM 4-bit 整数后端；4 组独立 Python 参考实现生成的 golden 码流逐字节对拍（规范见 `docs/specs/ADAPTER.md`）
- [x] M3 适配层细化：`yue-codec::lossy_wire` 把 `YLA1` 头部拆成公开偏移常量与纯函数（编码/读取/逐字段校验/长度/CRC），补字节级性质测试；`external-backend` feature 提供外部 `LossyBackend` 工厂骨架 `ExternalFormat`/`ExternalBackendFactory`/`open_encoder`/`open_decoder` 与示例 doctest；新增 `opus` 模块的 `OpusConfig` 与 fail-closed `OpusSkeletonFactory`（未链接真实 Opus 时稳定返回 `OPUS_ERR_NOT_LINKED`，仍不引入第三方运行时）
- [x] M4 PHYS-AUDIO C1 离线桥（`yue` 侧）：新增 `yue-phys` crate 与 CLI `phys render`/`phys compare`，实现 C0 manifest/JSONL 严格解析、参考脉冲渲染、64 字节 ABI 笔试解码、WAV 延迟对齐与误差/SNR 对拍；5 组 golden 向量与独立参考实现逐样本对拍；ABI 偏移常量与 4 个字节偏移/拒绝分支性质测试；`Yue.Wire` 96 条定理含字节级长度精化、头部偏移/解析模型、校验顺序/错误变体模型、原始字节级优先级模型与 C1 64 字节布局模型（规范见 `docs/specs/PHYS.md`）
- [x] M4 C0 提交材料与首次提交：`docs/interop/yue-c0.md`、`interop/phys-c0/golden/impulse_*.jsonl`（5 个）与 `interop/phys-c0/validate_c0.py`（仅标准库，`--self-test` 4 通过 + 1 拒绝）；issue 已在 [`bfxh/BSHSQ#325`](https://github.com/bfxh/BSHSQ/issues/325) 创建，PR [`bfxh/BSHSQ#326`](https://github.com/bfxh/BSHSQ/pull/326) 已合入 `main`（squash `acafcc3`），C0 golden 校验已在 BSHSQ checkout（基线 `124ab29`）复跑通过；BSHSQ `7ca6734` 已补 C0 参考渲染入口（`c0::render_c0_impulses` / `scripts/render_c0.py`），4 个合法 golden 的联合 WAV 逐字节一致、`bad_normal` 双方拒绝
- [ ] M3 后续：真实 Opus 位流兼容适配器（已有帧配置约束与 fail-closed 骨架，真实后端仍需外部实现；本仓库不引第三方运行时、不实现 Opus 码流）
- [x] M4 C ABI 导出：新增 `yue-abi` crate、`interop/phys-c1/yue_phys_abi.h` 与 C 冒烟程序，`cargo build -p yue-abi` 生成 `libyue_abi.a` 并与 C 程序链接验证
- [x] M4 BSHSQ 实际链接：`interop/phys-c1/bshsq_joint/{lib.rs,joint_smoke.c,Cargo.toml.in}` 与 `scripts/check_bshsq_abi.sh` 固定 BSHSQ `7ca6734`，把 `libyue_abi.a` 与 BSHSQ `vxl-phys-acoustics` 桥接静态库、C 冒烟程序链接为同一二进制，验证 `yue` 解码结果经 BSHSQ `render_c0_impulses` 渲染的单条/延迟/双事件/静音 PCM16 与 `bad_normal` 错误码
- [ ] M4 后续：与 BSHSQ A1–A10 物理声学模型输出的映射对拍
- [x] 解析器模糊与 sanitizer：`fuzz/` 提供 10 个 cargo-fuzz 目标（RLE/YLA1、清单、PHYS、lossy_wire、WAV、YFR1/YLA1 帧解码、stateful frame_codec 编解码状态机、voice 操作序列、graph 编译/执行、resample 重采样比率），`fuzz/corpus/` 提交 10 组共 70 个种子文件（含纯字节 WAV、有效/坏 CRC/截短帧包、frame_codec 序号回绕/错误路径、voice 抢占/复活、graph 深链/混合/FIR/不稳定 Biquad/单极点平滑/乘法配对/压摆率限制/隔直高通/硬限幅/全波整流/直流偏置/内部常量源/取小取大选择/平方整形、resample 极端相位/百万分母/最大抽头种子），`crates/yue-conformance/tests/parser_fuzz_smoke.rs` 既做零依赖确定性冒烟也回归全部已提交语料并验证有效帧种子到达后端解码；CI 构建 fuzz 目标、以语料短时运行（每目标 15 秒）并跑 nightly ASan

路线图只写“下一步能验证什么”，不写“对标某商业产品”。

## 非目标

- 不做模型：没有推理、没有神经网络、没有生成。
- 不做前端：没有编辑器、没有时间轴 UI、没有 Inspector。
- 不做 DAW：不抢宿主，不做工程文件格式。
- 不托管素材：仓库里没有 `.wav/.flac/.mp3/.ogg/.opus`，只有哈希与测试用的小向量。
- 不抄第三方：零运行时依赖；算法自己实现，出处写在文档里。

## 治理

- 贡献流程：[`CONTRIBUTING.md`](CONTRIBUTING.md)
- 决策与兼容承诺：[`GOVERNANCE.md`](GOVERNANCE.md)
- 安全与威胁模型：[`SECURITY.md`](SECURITY.md)
- 给 AI/自动化代理的仓库规则：[`AGENTS.md`](AGENTS.md)
- 变更记录：[`CHANGELOG.md`](CHANGELOG.md)

## 许可

双许可：Apache-2.0 OR MIT。你可以任选其一。

`yue` 这个名字取自“乐”，但仓库里没有乐器、没有乐谱、没有音频素材——只有让音频**可被验证地流动**的底层代码。
