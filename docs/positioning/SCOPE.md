# 范围（SCOPE）

这份文档定义 `yue` 收什么、不收什么。任何 PR 与定位冲突时，以本文为准；要改范围，先改本文并走 ADR。

## 一句话边界

`yue` 是**音频后端底座**：让采样、滤波、变换、编码、混音、诊断这些离散环节可复现、可证明、可解释。它不是内容生产工具，也不是物理仿真器。

## 收（in scope）

- 定点/整数样本表示、饱和、削波、量化、抖动。
- 分数速度与小节/拍/样本的精确换算。
- 线性滤波器（Biquad、单极点）与稳定性判据。
- DFT/FFT/卷积的离散算法与对拍。
- PCM/WAV/μ-law/RLE 等**容器与无损编码**。
- 固定帧长帧编码**接口**（`FrameEncoder` / `FrameDecoder`）、Opus 类采样率/帧时长配置与未压缩 PCM16 参考帧容器（不实现 Opus 位流或有损压缩）。
- 有损编码后端**适配层**（`LossyBackend`、`YLA1` 容器、`lossy_wire` 字节层纯函数校验）与内置 IMA ADPCM 4-bit 整数后端；`external-backend` feature 只提供外部工厂接入骨架，外部 Opus 适配器可接入接口，但本仓库不包含 Opus 位流实现。
- 混音图编译、拓扑序、延迟传播、PDC。
- 多速率采样域与零分配块执行器；`yue-resample` 多相 FIR 有理速率重采样器，并已通过 `ResampleMode::PolyphaseFir` 接入图执行器异速率边与 PDC（默认 `PolyphaseFir`，`ZeroOrderHold` 保留为显式兼容选项）。
- 总线求和、语音池、虚拟化、抢占。
- 事件状态机与三值诊断、原因码。
- 内容寻址清单、SHA-256、HMAC-SHA256 清单签名、去重率、本地内容寻址存储（Local CAS）、远端对象存储抽象（`ObjectBackend`）与带 SHA-256 校验的推拉/清单同步、纯 std HTTP/1.1 后端（明文，TLS 由外部代理）。
- 与 PHYS-AUDIO 的 C0 数据契约（`manifest.json`/JSONL 事件解析与拒绝）与 C1 `yue` 侧离线参考桥（`yue-phys`：参考脉冲渲染、64 字节 ABI 笔试解码、WAV 对拍、golden 自测与 ABI 整数布局的 Lean 模型）；C0 提案材料位于 `docs/interop/` 与 `interop/phys-c0/`（已通过 issue `bfxh/BSHSQ#325` / PR `bfxh/BSHSQ#326` 合入 BSHSQ `main`）；不包含物理建模或 C2 实时回调。
- 上述所有环节的 Lean 4 定理、随机化一致性测试、CLI 端到端测试。

## 不收（out of scope）

- 神经网络、推理、生成、声码器、TTS/ASR 模型。
- 编辑器、时间轴、Inspector、任何前端 UI。
- DAW 工程文件、宿主插件格式（VST/AU/AAX）本身。
- 物理建模、房间声学、麦克风/扬声器仿真（这些属于 PHYS-AUDIO 项目）。
- 感知音质评分、"好不好听"、主观听感。
- 音频素材本体、采样库、音效包。
- 第三方运行时依赖（含"为了省事"引入的编解码库）。

## 素材与"大对象"政策

仓库是**代码仓**，不是素材仓：

1. 禁止提交任何音频/视频/图片素材（`.wav .flac .mp3 .ogg .opus .aiff .mid .mp4 .png .jpg` 等）。
2. 单个文件硬上限 256 KiB；超过即拒绝。`Cargo.lock`、许可证、文档不受此限，但也不应异常膨胀。
3. 测试需要音频时，**运行时生成**（正弦、脉冲、噪声），不提交二进制。
4. 需要外部素材的测试一律 `#[ignore]` 或走环境变量路径，CI 不依赖网络与素材。
5. 清单只存 `hash`、字节数、逻辑名；字节由外部 CAS/对象存储提供；库可自带本地 CAS 后端，但运行时数据不入仓。

`scripts/check_repo.py` 会在 CI 里强制检查第 1、2、3 条。

## 实时路径政策（"禁止上对象"的落地解释）

本仓库把"禁止上对象"落成三条可检查的规则：

1. **禁止 `unsafe`**：所有 crate `#![forbid(unsafe_code)]`。
2. **实时热路径禁止 trait object**：`yue-core` / `yue-mix` / `yue-graph` / `yue-voice` / `yue-event` / `yue-filt` / `yue-fft` / `yue-resample` 的 `src/` 不出现 `dyn`。
3. **实时热路径禁止动态分配**：`yue-mix` 的 `mix_into`/`mix_slice_into`、`yue-graph` 的 `Executor::process_block` 与 `yue-resample` 的 `Resampler::process_into`/`flush_into`（构造时预分配系数与环形历史）已提供零堆分配接口，只读写调用方缓冲区或预分配状态；`yue-voice` 的 `active_ids_into` 已提供零堆分配查询（容量不足不改缓冲），后续语音池操作、状态机转移的 into/无分配接口同样只读写调用方提供的缓冲区或固定数组。`mix`/`mix_slice` 返回 `Vec`，明确标注为**离线/分段**用途，不得放进音频回调。

第 2、3 条由 `scripts/check_repo.py` 做静态扫描；代码评审兜底。新 API 若必须分配，函数名或文档必须带 `alloc`/`offline` 标记。

## 证明边界

"可现实证明"的部分（有限序列、整数运算、状态机、无损编码）必须给 Lean 定理；"需要大量建模"的部分（连续声波、感知、硬件时序）不假装证明，只在文档里写假设与误差模型。

具体要求：

- 新加的整数/离散不变量，必须同时加 Rust 测试与 Lean 定理（或说明为何不可证）；Q31 饱和加的满幅/零元/交换律/非结合性见证与增益单位元/零元/值域见 `Yue/Fixed.lean` 与 `docs/specs/Q31.md`；实际 `mix` 的增益未削波商、64 路 `i64` 累加器安全界、出口输出界与 `mix_into` 纯函数校验/写入模型见 `Yue/Acc.lean` 与 `docs/specs/MIXING.md`；语音池容量、抢占、虚拟化、`stop`/`revive` 状态机、id 不变量与 `active_ids_into` 前缀/尾部/错误语义见 `Yue/Voice.lean` 与 `docs/specs/VOICE.md`；RLE 列表级往返、65535 游程拆分保持展开、`YRL1` 字节层往返与校验顺序/错误变体模型见 `Yue/Rle.lean` 与 `docs/specs/RLE.md`。
- 证明里禁止 `sorry`、禁止自定义 `axiom`；`native_decide` 只允许用于封闭的有限枚举，并在文档注明。
- 定理必须能在 `cd proofs && lake build` 下通过，CI 强制。

## 兼容性边界

- 对外稳定的是**数据契约**（Q31 布局、清单格式、诊断原因码、C ABI 结构体），不是 Rust API。
- Rust API 在 0.x 内可以变，但必须走 CHANGELOG + 弃用期。
- 与 PHYS-AUDIO 的兼容从 **C0 数据契约**起步；`yue` 侧已实现 C1 离线桥与 golden 自测，C1 升级为双方确认以测试向量与联合对拍结果为准（C0 issue `bfxh/BSHSQ#325` / PR `bfxh/BSHSQ#326` 已合入，C0 golden 已在 BSHSQ checkout 校验通过；BSHSQ `7ca6734` 已补 C0 参考渲染入口，4 个合法 golden 的联合 WAV 逐字节一致、`bad_normal` 双方拒绝；该对拍只覆盖参考脉冲桥，不代表 A1–A10 物理声学模型输出；64 字节 C ABI 已由 `scripts/check_bshsq_abi.sh` 与 BSHSQ `7ca6734` 的 `vxl-phys-acoustics` 桥接静态库实际链接验证）；C2 实时回调不做。

## 拒绝清单（PR 会被直接关）

- 引入第三方运行时 crate（dev-dependency 需单独评审）。
- 提交素材、二进制、生成物、`target/`、`.lake/`。
- 在热路径加 `dyn`、`unsafe`、隐式分配、锁。
- 用浮点累加替代定点求和却不加对拍测试。
- 加"听起来更好"但没有可测量判据的功能。
- 把模型/前端代码塞进本仓库。