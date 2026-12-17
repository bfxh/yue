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
| C1 | 离线桥：同一组事件，双方各渲染一段 WAV，逐样本对拍；64 字节结构体字节解码 | `yue` 侧离线桥、golden、64 字节 ABI 解码的自测与整数布局模型（`Yue.Wire`）已实现（见 `docs/specs/PHYS.md`）；BSHSQ `7ca6734` 已补 `vxl_phys_acoustics::c0::render_c0_impulses` 与 `scripts/render_c0.py` 参考渲染入口；4 个合法 golden 的双方 WAV **逐字节一致**，`phys compare` 均为 `max_abs=0.0 / max_rel=0.000000 / snr_db=inf`，`bad_normal` 双方拒绝 |
| C2 | 实时回调：共享时钟、逐块回调、固定延迟 | 不做（短期） |

先做 C0。C0 不需要函数调用、不需要链接、不需要 ABI 兼容，最容易达成一致。C1 在 C0 之后启用，现已完成 golden 级别的联合 WAV 对拍；64 字节 C ABI 已有 `yue` 侧安全 Rust 字节解码、整数布局模型与 `yue-abi` 导出/头文件/C 冒烟，并已通过 `scripts/check_bshsq_abi.sh` 与 BSHSQ `7ca6734` 的 `vxl-phys-acoustics` 桥接静态库实际链接。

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

## C1：离线桥与版本化 ABI（`yue` 侧已实现，与 BSHSQ 联合对拍通过）

`yue-phys` crate 已实现 C0 解析、参考渲染、64 字节 ABI 笔试解码与 WAV 对拍，详细 API、CLI、校验顺序与边界见 [`docs/specs/PHYS.md`](../specs/PHYS.md)。要点：

- `manifest.json` 实际字段为 `v`/`sample_rate`/`channels`/`frame_count`/`source`/`checksum`，可选 `delay_samples`；`channels` 目前只支持 1，`sample_rate <= 192000`，`frame_count <= 10_000_000`。
- `checksum` 是 `events.jsonl` 原始字节的 SHA-256；`parse_bundle` 先校验和再解析事件。
- 参考渲染：每个事件在 `frame` 处贡献一个样本 `Q31::from_f32(energy * 0.25)`（48 kHz 单声道、`energy=1` 时 PCM16 样本 8192），同帧事件 `i64` 累加、出口钳到 `[-ONE, ONE]` 转 `i16`。
- `decode_abi_impulse_v1` 只接受恰好 64 字节的纯安全 Rust 字节切片；C ABI 由独立 `yue-abi` crate 安全导出（见下）。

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
- 不要求实时；C1 是离线桥。当前 `yue` 侧实现字节切片解码 `decode_abi_impulse_v1`，并由 `yue-abi` 导出 C ABI：`yue_phys_decode_impulse_v1(const uint8_t[64], uint64_t, yue_phys_impulse_v1*) -> int32_t` 与 `yue_phys_abi_version()`；返回 `0` 成功或稳定负数错误码（`-1` 长度、`-2` 版本、`-3` flags、`-4` frame、`-5` 保留区、`-6` 非有限、`-7` energy、`-8` normal）。头文件与静态断言在 `interop/phys-c1/yue_phys_abi.h`，冒烟程序 `interop/phys-c1/abi_smoke.c` 由 `scripts/check_c_abi.sh` 编译链接。

**与 BSHSQ 的实际链接**：`interop/phys-c1/bshsq_joint/{Cargo.toml.in,lib.rs,joint_smoke.c}` 把 BSHSQ `vxl-phys-acoustics::c0::render_c0_impulses` 封装为最小 C 桥接静态库；`scripts/check_bshsq_abi.sh`（可用 `BSHSQ_DIR=<checkout>` 复用本地仓库，否则拉取固定提交 `7ca6734d591cdf0376bc1f5598dee5bd69171e59`）构建 `libyue_abi.a`、桥接静态库并链接 `joint_smoke.c` 为同一可执行文件。C 程序先调用 `yue_phys_decode_impulse_v1` 解码 64 字节脉冲，再把 `frame/energy` 交给 BSHSQ 的 C0 渲染桥：单条 `energy=1` → PCM16 `8192`，延迟帧同理，同帧双事件 → `16384`，`energy=0` → `0`；`normal=(0,0,0)` 时 `yue` 返回 `-8`。本地运行输出 `BSHSQ joint ABI smoke passed`。该脚本验证二进制链接与 Q31 定标一致性，仍不代表 BSHSQ A1–A10 物理声学模型输出。

## Golden impulse 测试向量

双方用同一组事件渲染 48 kHz、单声道、1 秒 WAV，逐样本对拍。`yue` 侧 golden 位于 `crates/yue-conformance/tests/golden/phys/<用例>/{manifest.json,events.jsonl}`，`yue-conformance/tests/phys_c1.rs` 已与独立参考实现（`round(energy * 0.25 * 32768)`）逐样本对拍；BSHSQ `7ca6734` 的参考渲染入口已在同一组 golden 上联合确认，以下“期望”双方一致：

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

C0 阶段只要求**双方都能解析同一份 JSONL，并对字段做同样的拒绝**。渲染对拍是 C1 的门；当前联合对拍已完成：

- BSHSQ 侧（`bfxh/BSHSQ` `main`，提交 `7ca6734d591cdf0376bc1f5598dee5bd69171e59`）新增：
  - Rust API `vxl_phys_acoustics::c0::render_c0_impulses(sample_rate, frame_count, &[C0Impulse]) -> Result<Clip, String>`（Q31 定标与 `yue-phys::render_impulses` 同口径）；
  - `scripts/render_c0.py <manifest.json> <events.jsonl> <out.wav>`（复用 `validate_c0.py` 校验；`--self-test tests/golden` 覆盖 4 个通过 golden 与 `bad_normal` 拒绝）；
  - `crates/vxl-phys-acoustics/tests/c0_impulse.rs` 3 个测试。
- `yue` 侧渲染：`yue phys render`（同一份 `manifest.json` + `events.jsonl`）。
- 联合对拍命令（在 BSHSQ checkout 中执行）：

  ```bash
  python3 scripts/validate_c0.py --self-test tests/golden
  python3 scripts/render_c0.py --self-test tests/golden
  # 对 yue golden 的 4 个合法用例：
  cargo run -p yue-cli -- phys render <manifest.json> <events.jsonl> <yue.wav>
  python3 scripts/render_c0.py <manifest.json> <events.jsonl> <bshsq.wav>
  cmp <yue.wav> <bshsq.wav>
  yue phys compare <yue.wav> <bshsq.wav>
  ```

- 联合对拍结果（每个用例 48,000 帧 / 48 kHz 单声道 / 96,044 字节 WAV）：

  | 用例 | 双方 WAV 关系 | `phys compare` | WAV SHA-256 |
  | --- | --- | --- | --- |
  | `unit_origin` | 逐字节一致（`cmp` 通过） | `ok frames=48000 max_abs=0.0 max_rel=0.000000 snr_db=inf` | `ca41614c1b4e612f5c2cfe3ebb93bc46fe638d346e14a16b95d7e0d47471e9f8` |
  | `delayed` | 逐字节一致 | 同上 | `ecf4afbb1518f2e3ade7b87ee622edd04ce10477e34ce65eda1179deefcf6b92` |
  | `double` | 逐字节一致 | 同上 | `8409f4738ab53e2203ee9699af9565b0a2ea68ff0af3658b4e8350a43507765f` |
  | `silent` | 逐字节一致 | 同上 | `0a8f76d89c709043814cb74f331a4578d17ff61256303bd0019a263d053f86e8` |
  | `bad_normal` | 双方均在渲染前拒绝 | `yue phys render` 退出码 1（`normal is not a unit vector`）；`render_c0.py` 退出码 1（`reject: normal-not-unit:0.0 (line 1)`） | — |

  注：`yue` / BSHSQ 两侧脚本均为确定性参考脉冲渲染；联合对拍验证的是 **C0 事件到 PCM16 WAV 的参考桥一致性**，不是 BSHSQ A1–A10 物理声学传播模型的输出。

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

提交材料已经备好并自测：独立契约文本 [`docs/interop/yue-c0.md`](../interop/yue-c0.md)、5 个 JSONL golden 与最小校验脚本在 `interop/phys-c0/`，去向与 issue/PR 草稿见 [`docs/interop/README.md`](../interop/README.md)。当前进展：**C0 issue 已在 `bfxh/BSHSQ#325` 创建，PR `bfxh/BSHSQ#326` 已合入 `main`（squash `acafcc3`），C0 golden 校验已在 BSHSQ checkout 中复跑通过；C1 参考渲染入口已通过 `bfxh/BSHSQ` `7ca6734` 合入 `main`，4 个合法 golden 的联合 WAV 对拍逐字节一致、`bad_normal` 双方拒绝，C1 golden 级联合对拍已完成。** 以下是提交流程：

1. 在对方仓库开 issue：贴 `docs/interop/yue-c0.md` 链接与 `docs/interop/README.md` 里的 issue 草稿，说明只提 **C0**，不改物理代码。（已完成：`bfxh/BSHSQ#325`）
2. PR 内容（已完成并合入：`bfxh/BSHSQ#326`，merge `acafcc3`）：
   - `docs/interop/yue-c0.md`（已写好，独立 C0 文本，不含 yue 内部细节）；
   - `tests/golden/impulse_{unit,delayed,double,silent,bad_normal}.jsonl`（来自 `interop/phys-c0/golden/`，与 `crates/yue-conformance/tests/golden/phys/*/events.jsonl` 逐字节一致）；
   - `scripts/validate_c0.py`（来自 `interop/phys-c0/validate_c0.py`，最小解析脚本，只做“解析 + 校验 + 拒绝非法”，不渲染；`--self-test` 覆盖 5 个 golden）。
3. PR 描述里写清：`yue` 是下游消费者且仓库已有 `crates/yue-phys` 参考桥与 golden 向量；不要求对方引入 Rust 代码。
4. 对方合并后，两方用同一组 golden 运行 `yue phys render` / `yue phys compare` 完成联合对拍并记录报告；当前已完成（BSHSQ `7ca6734`），后续若改动 C0/C1 字段或渲染定标须重新对拍。
5. 若对方拒绝 C0 字段（例如坚持用焦耳而不是归一化能量），以对方为准改本文，版本升到 `v=2`，不复用 `v=1`。

## 不承诺的事

- 不承诺实时（C2 不做）。
- 不承诺“物理正确”：`yue` 只保证事件到样本的路径可复现、可诊断。
- 不承诺 `yue` 侧参考脉冲渲染等同于 PHYS-AUDIO 的物理模型输出；参考桥只是双方对拍的确定性基线。
- 不承诺支持多声道：当前 C0/C1 参考桥只支持单声道、采样率 ≤ 192 kHz、帧数 ≤ 10,000,000。
- 不承诺吸收对方的房间声学：房间/麦克风仍在 PHYS-AUDIO 侧。
- 不承诺跨版本二进制兼容：C1 结构体只保证同 `abi_version` 内布局不变。
