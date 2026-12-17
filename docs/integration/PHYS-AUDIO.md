# 与 PHYS-AUDIO 的兼容契约

> 本文是**提案**，不是已签署的协议。这里的 PHYS-AUDIO 对应 `bfxh/BSHSQ` 的物理音频侧（`crates/vxl-phys-acoustics` / A6 离线音频渲染）；对方仓库的接口细节以对方为准，冲突时改我们的适配层，不改对方的物理模型。

## 定位

`yue` 不实现物理建模。物理侧（下称 PHYS-AUDIO）负责：

- 连续时间的激励（碰撞、摩擦、气流、材料响应）；
- 模态参数、冲击响应、房间/麦克风模型；
- 高维、可能非实时的计算。

`yue` 负责：

- 把物理侧输出的**离散事件**变成可混音的 Q31 样本；
- 保住来源（哪条事件、哪个材质、哪一帧）；
- 在总线里按固定顺序累加、饱和、诊断。

边界只有一条：**Impulse 事件**。物理侧不需要知道混音图，`yue` 不需要知道波动方程。

## 兼容级别

| 级别 | 内容 | 状态 |
| --- | --- | --- |
| C0 | 数据契约：JSONL 事件格式 + 字段语义 + golden 向量 | 本文定义；`yue-phys` 已实现解析与拒绝规则并通过自测；已提 issue [`bfxh/BSHSQ#325`](https://github.com/bfxh/BSHSQ/issues/325)，PR [`bfxh/BSHSQ#326`](https://github.com/bfxh/BSHSQ/pull/326) 已合入 `main`（squash `acafcc3`）；C0 golden 校验在 BSHSQ checkout（基线 `124ab29`）复跑通过；C0 数据契约已落地 |
| C1 | 离线桥：同一组事件，双方各渲染一段 WAV，逐样本对拍；64 字节结构体字节解码 | `yue` 侧离线桥、golden、64 字节 ABI 解码的自测与整数布局模型（`Yue.Wire`）已实现（见 `docs/specs/PHYS.md`）；与 BSHSQ 实际仓库的 C1 联合 WAV 对拍待做（BSHSQ 当前输出声学 cue / 离线渲染，尚无 C0 impulse 渲染入口） |
| C2 | 实时回调：共享时钟、逐块回调、固定延迟 | 不做（短期） |

先做 C0。C0 不需要函数调用、不需要链接、不需要 ABI 兼容，最容易达成一致。C1 在 C0 之后启用，且目前只在 `yue` 侧实现，**不声称双方已对齐**。

## C0：Impulse 事件格式

一行一个 JSON 对象，UTF-8，`\n` 分隔：

```json
{"v":1,"frame":0,"position":[0.0,0.0,1.0],"normal":[0.0,0.0,-1.0],"energy":1.0,"material":"reference"}
```

| 字段 | 类型 | 语义 |
| --- | --- | --- |
| `v` | int | 契约版本，当前 `1`；未知版本必须拒绝，不能猜 |
| `frame` | uint64 | 事件发生的样本帧，0 基，采样率由外层声明 |
| `position` | [f32; 3] | 撞击点，米，右手系，+Y 向上 |
| `normal` | [f32; 3] | 表面法线，单位向量，指向**离开表面**的方向；调用方负责归一化 |
| `energy` | f32 | 归一化能量，`0.0..1.0`，`1.0` = 参考脉冲；不是焦耳 |
| `material` | string | 材质逻辑名，命名空间由 PHYS-AUDIO 拥有；`yue` 视为不透明字符串 |

外层头（建议放在同目录的 `manifest.json`）：

```json
{"v":1,"sample_rate":48000,"channels":1,"frame_count":48000,"source":"phys-audio","checksum":"<sha256 of jsonl>"}
```

约束：

1. `frame < frame_count`；越界事件必须拒绝，不能截断后静默播放。
2. `position`/`normal` 的有限性：`NaN`/`Inf` 必须拒绝。
3. `normal` 长度在 `1e-6` 容差内为 1；否则拒绝（或由适配层归一化并记录警告，二选一，首版选拒绝）。
4. 事件按 `frame` 非降序；同一帧多条事件允许，按输入顺序渲染（不额外按 `material` 排序）。
5. 未知字段忽略；未知 `v` 拒绝。

## C1：离线桥与版本化 ABI（`yue` 侧已实现）

`yue-phys` crate 已实现 C0 解析、参考渲染、64 字节 ABI 笔试解码与 WAV 对拍，详细 API、CLI、校验顺序与边界见 [`docs/specs/PHYS.md`](../specs/PHYS.md)。要点：

- `manifest.json` 实际字段为 `v`/`sample_rate`/`channels`/`frame_count`/`source`/`checksum`，可选 `delay_samples`；`channels` 目前只支持 1，`sample_rate <= 192000`，`frame_count <= 10_000_000`。
- `checksum` 是 `events.jsonl` 原始字节的 SHA-256；`parse_bundle` 先校验和再解析事件。
- 参考渲染：每个事件在 `frame` 处贡献一个样本 `Q31::from_f32(energy * 0.25)`（48 kHz 单声道、`energy=1` 时 PCM16 样本 8192），同帧事件 `i64` 累加、出口钳到 `[-ONE, ONE]` 转 `i16`。
- `decode_abi_impulse_v1` 只接受恰好 64 字节的纯安全 Rust 字节切片，不导出 C FFI（全仓 `forbid(unsafe_code)`）。

版本化 C ABI 草案结构体固定 64 字节、`repr(C)`、小端：

```c
typedef struct yue_phys_impulse_v1 {
    uint32_t abi_version;   /* = 1 */
    uint32_t flags;         /* bit0: normal already normalized */
    uint64_t frame;         /* sample index, 0-based */
    float    position[3];   /* meters, right-handed, +Y up */
    float    normal[3];     /* outward unit normal */
    float    energy;        /* 0..1, reference-normalized */
    uint32_t material_id;   /* opaque, owned by PHYS-AUDIO */
    uint32_t reserved0;
    uint8_t  reserved1[12]; /* must be zero */
} yue_phys_impulse_v1;
```

静态断言：`sizeof == 64`、`offsetof(frame) == 8`、`alignof == 8`。任何字段改动都必须升 `abi_version`，不能复用。

投递方向（C1 草案，尚未在本仓库实现 C 回调/FFI）：

```c
typedef int (*yue_phys_emit_fn)(void *user,
                                const yue_phys_impulse_v1 *events,
                                size_t count);
```

- PHYS-AUDIO 在离线渲染时调用 `emit`，`yue` 的适配层把事件转成内部 `Impulse`。
- 返回值：`0` 成功；负数为错误码（`-1` 版本不支持、`-2` 字段非法、`-3` 缓冲区满）。
- 不要求实时；C1 是离线桥。当前 `yue` 侧只实现字节切片解码 `decode_abi_impulse_v1`，不链接 C ABI。

## Golden impulse 测试向量

双方用同一组事件渲染 48 kHz、单声道、1 秒 WAV，逐样本对拍。`yue` 侧 golden 位于 `crates/yue-conformance/tests/golden/phys/<用例>/{manifest.json,events.jsonl}`，`yue-conformance/tests/phys_c1.rs` 已与独立参考实现（`round(energy * 0.25 * 32768)`）逐样本对拍；以下“期望”是 `yue` 侧参考桥的值，尚待 PHYS-AUDIO 实际仓库联合确认：

| 用例 | 事件 | 期望 |
| --- | --- | --- |
| `unit_origin` | `frame=0, pos=(0,0,1), normal=(0,0,-1), energy=1, material="reference"` | 首样本 8192（非零）；无预振铃（`frame<0` 全零） |
| `delayed` | `frame=480, 其余同上` | 前 480 样本全零；第 480 起与 `unit_origin` 平移一致 |
| `double` | 同帧两条 `energy=1` | 该样本 16384，为单条的 2 倍（未饱和） |
| `silent` | `energy=0` | 全零 |
| `bad_normal` | `normal=(0,0,0)` | 拒绝（`NormalNotUnit`），不渲染 |

对拍判据（C1）：

- 逐样本相对误差（分母 `max(|参考样本|, 1.0)`）≤ `1e-4`，或整段 SNR ≥ 80 dB（任一满足即通过）；
- 允许双方各自声明固定延迟 `D`，对拍前按 `D` 对齐；`D` 必须写进 manifest（`delay_samples`）或由调用方传给 `compare_wav`；
- 对齐后只比较较短一方长度，尾部多出的样本记入报告但不判失败。

C0 阶段不要求渲染一致，只要求**双方都能解析同一份 JSONL，并对字段做同样的拒绝**。渲染对拍是 C1 的门；当前 `yue` 侧自测通过，且同一组 golden 已在干净的 BSHSQ checkout（`124ab29`）中通过 `validate_c0.py --self-test`（4 通过 + `bad_normal` 拒绝），C1 WAV 联合对拍仍未完成。

## 与现有物理接口的映射

如果 PHYS-AUDIO 已经输出模态参数（频率、阻尼、幅值）而不是冲击事件，映射如下：

| PHYS-AUDIO 输出 | yue 侧 |
| --- | --- |
| 模态频率 `f` | `yue-filt::Biquad` 的谐振中心（M2） |
| 阻尼 `d` | 极点半径；稳定三角形检查 |
| 幅值 `a` | Q31 增益 |
| 激励时刻 | `frame` |
| 材质 id | `material_id` / `material` 字符串 |

映射表由适配层维护，**不要求物理侧改输出**。如果物理侧只给连续波形，适配层先在离线阶段做冲击检测/分段，再生成事件；这一步的误差记入 C1 对拍预算。

## 向 PHYS-AUDIO 提 PR 的步骤

提交材料已经备好并自测：独立契约文本 [`docs/interop/yue-c0.md`](../interop/yue-c0.md)、5 个 JSONL golden 与最小校验脚本在 `interop/phys-c0/`，去向与 issue/PR 草稿见 [`docs/interop/README.md`](../interop/README.md)。当前进展：**C0 issue 已在 `bfxh/BSHSQ#325` 创建，PR `bfxh/BSHSQ#326` 已合入 `main`（squash `acafcc3`），C0 golden 校验已在 BSHSQ checkout 中复跑通过；C1 WAV 联合对拍尚未完成。** 以下是提交流程：

1. 在对方仓库开 issue：贴 `docs/interop/yue-c0.md` 链接与 `docs/interop/README.md` 里的 issue 草稿，说明只提 **C0**，不改物理代码。（已完成：`bfxh/BSHSQ#325`）
2. PR 内容（已完成并合入：`bfxh/BSHSQ#326`，merge `acafcc3`）：
   - `docs/interop/yue-c0.md`（已写好，独立 C0 文本，不含 yue 内部细节）；
   - `tests/golden/impulse_{unit,delayed,double,silent,bad_normal}.jsonl`（来自 `interop/phys-c0/golden/`，与 `crates/yue-conformance/tests/golden/phys/*/events.jsonl` 逐字节一致）；
   - `scripts/validate_c0.py`（来自 `interop/phys-c0/validate_c0.py`，最小解析脚本，只做“解析 + 校验 + 拒绝非法”，不渲染；`--self-test` 覆盖 5 个 golden）。
3. PR 描述里写清：`yue` 是下游消费者且仓库已有 `crates/yue-phys` 参考桥与 golden 向量；不要求对方引入 Rust 代码。
4. 对方合并后，两方用同一组 golden 运行 `yue phys render` / `yue phys compare` 完成联合对拍并记录报告；联合对拍通过前不把 C1 标为“双方已对齐”。
5. 若对方拒绝 C0 字段（例如坚持用焦耳而不是归一化能量），以对方为准改本文，版本升到 `v=2`，不复用 `v=1`。

## 不承诺的事

- 不承诺实时（C2 不做）。
- 不承诺“物理正确”：`yue` 只保证事件到样本的路径可复现、可诊断。
- 不承诺 `yue` 侧参考脉冲渲染等同于 PHYS-AUDIO 的物理模型输出；参考桥只是双方对拍的确定性基线。
- 不承诺支持多声道：当前 C0/C1 参考桥只支持单声道、采样率 ≤ 192 kHz、帧数 ≤ 10,000,000。
- 不承诺吸收对方的房间声学：房间/麦克风仍在 PHYS-AUDIO 侧。
- 不承诺跨版本二进制兼容：C1 结构体只保证同 `abi_version` 内布局不变。
