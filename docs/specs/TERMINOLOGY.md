# 术语与稳定编码

这份表是**协议**：字符串一旦发布，不改语义、不复用。新增原因码要先改这里，再改 `yue-core`，最后加测试。

## 样本与范围

| 术语 | 含义 |
| --- | --- |
| `Q31` | Q1.30 定点样本，`ONE = 2^30 = 1073741824`，值域 `[-ONE, ONE]` |
| `ONE` | 定点下的 1.0 |
| `SILENCE` | `Q31(0)` |
| `MAX` / `MIN` | `Q31(ONE)` / `Q31(-ONE)` |
| `in_range` | `-ONE ≤ x ≤ ONE` |
| `no_clip` | 浮点样本全部落在 `[-1.0, 1.0]`，`NaN` 视为违规 |

## 三值

| 值 | 含义 | 是否错误 |
| --- | --- | --- |
| `Active` | 这一跳正常、信号能过 | 否 |
| `Inactive` | 有意不响（Stop/闪避/上限） | 否 |
| `Unknown` | 缺证据，必须带原因码 | 不是错误，是"还不知道" |

## 原因码（稳定字符串）

| 枚举 | `code()` | 含义 |
| --- | --- | --- |
| `AssetMissing` | `asset_missing` | 素材不在包里 |
| `BankNotLoaded` | `bank_not_loaded` | 包没装载 |
| `ParamUnresolved` | `param_unresolved` | 参数没解析出来 |
| `BusUnreachable` | `bus_unreachable` | 总线在图上不可达 |
| `DeviceClosed` | `device_closed` | 设备没开 |
| `VoiceStarved` | `voice_starved` | 语音池被饿死 |

规则：

- `code()` 是日志/JSON 的稳定键；`Debug` 输出只用于人读，不保证稳定。
- `Unknown` 缺 `reason` 时，诊断层保守落到 `asset_missing`；这是兜底，不是默认值。
- 新增码要同时加：Lean 侧不需要逐码建模（Lean 用 `Nat` 抽象），Rust 测试 `reason_codes_are_stable` 要加断言，本文要加行。

## 跳名（hop）

约定 `域:对象`：

- `event:ui/click`、`action:play`、`bank:ui`、`bus:sfx`、`device:main`。
- 域限定在 `event` / `action` / `bank` / `bus` / `device` / `voice` 六类；新增域要写 ADR。
- 跳名是诊断输出的一部分，改名等于改可观测性契约。

## 诊断

| 术语 | 含义 |
| --- | --- |
| `Audible` | 全链 `Active` |
| `Silent { hop, why }` | 第一处非 `Active` 的跳与原因 |
| `Intentional` | 有意静音 |
| `Unknown(reason)` | 缺证据，带原因码 |
| `Malformed` | 链本身不成立（空链、证据缺失） |
| `first non-active` | 从链首数第一处非 `Active` 的跳，不是最后一处 |

## 混音

| 术语 | 含义 |
| --- | --- |
| `Contribution` | 一条语音对总线的贡献：`id + gain + samples` |
| `acc` | `i64` 中间累加数组 |
| `saturate` | 出口一次 `clamp(-ONE, ONE)` |
| `PDC` | 延迟补偿：每条输入补到相同到达时刻 |
| `busSum` | Lean 模型里的逐路饱和折叠（与 Rust 的"先累加后饱和"不同，见 MIXING.md） |

## 证明

| 术语 | 含义 |
| --- | --- |
| 定理（theorem） | Lean 里机器检查的命题，`lake build` 通过 |
| 模型（model） | Lean 的抽象定义（如 `Int`、`List`、`String`），不等于 Rust 实现 |
| 精化（refinement） | 证明"实现逐步满足模型"的关系；本仓库**尚未**做 f32/Q31 的逐位精化 |
| 假设（assumption） | 未证明、但在文档里明确写出的前提 |
| `sorry` | Lean 的占位证明；本仓库禁止 |
| 自定义 `axiom` | 无条件假设；本仓库禁止 |

## 版本

| 术语 | 含义 |
| --- | --- |
| C0 | 数据契约兼容：结构体布局、字段语义、原因码 |
| C1 | 离线桥兼容：同一输入产生同一 WAV，逐样本对拍 |
| C2 | 实时回调兼容：同一时钟下逐块对拍，允许固定延迟 |
| 保留码位 | 协议里未分配的值；不得静默赋予新语义 |
