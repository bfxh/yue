# 音乐时间换算

## 为什么不用浮点

140 BPM、48 kHz、4/4 拍下，一拍是 `60 * 48000 / 140 = 20571.428…` 个样本。浮点每次重算都会引入新的舍入；长跑几个小时，小节边界就会漂到前一小节或后一小节。

`yue-time` 把速度存成有理数，所有中间量用 `i128`，只在最终样本位置取整一次。

## 类型

```
Rational { num: i64, den: i64 }   // den > 0，构造时约分
Tempo {
  bpm: Rational,                  // 每分钟四分音符数，可为 127.5 = 255/2
  beats_per_bar: u32,
  ticks_per_beat: u32,            // 默认 960
}
```

## 公式

一拍样本数（能整除才返回 `Some`）：

```
samples_per_beat = 60 * sample_rate * bpm.den / bpm.num
```

一小节样本数：

```
samples_per_bar = samples_per_beat * beats_per_bar
```

任意 `(bar, beat, tick)` 的样本位置：

```
units = (bar * beats_per_bar + beat) * ticks_per_beat + tick
num   = units * 60 * bpm.den * sample_rate
den   = bpm.num * ticks_per_beat
sample_at = ceil(num / den).max(0)
```

**向上取整**是刻意选择：返回第一个不早于该边界的样本。这样

```
bar_of_sample(sample_at(b)) == b
```

对非整拍速度也成立。若用四舍五入，20571.428… 会落到 20571，反而属于前一小节。

## 测试

`yue-conformance/tests/time_exact.rs`：

- 10 种速度 × 3 种采样率 × 多个小节边界，验证 `bar_of_sample(sample_at(b)) == b`。
- 分数速度（`127.5`、`140/3` 等）跑 2000 个小节，验证 `sample_at` 单调不减。
- bar 0 的边界单独覆盖（从 `sample_at(0)` 起算，避免"prev = 0"假设）。

## Lean 模型（已完成的部分）

`proofs/Yue/Time.lean` 对小节边界（`beat = 0`、`tick = 0`）建立整数模型：

```
N = bpm.num
B = beats_per_bar
P = 60 * bpm.den * sample_rate
sampleAtBar N B P b = (b * (B * P) + N - 1) / N
barOfSample N B P s = (s * N) / (B * P)
```

`ticks_per_beat` 在 bar 边界约掉。已证 7 条：`sampleAtBar` 单调不减、`sampleAtBar 0 = 0`、在 `0 < N` / `0 < B` / `0 < P` / `N ≤ B * P`（一小节至少一个样本）前提下 `sampleAtBar` 严格递增且 `barOfSample (sampleAtBar b) = b`，`barOfSample` 单调不减，以及量化上下界 `sampleAtBar (barOfSample s) ≤ s` 与 `s < sampleAtBar (barOfSample s + 1)`（把样本号落到其所属小节后，边界夹住原样本号）。

## 尚未证明的部分

Rust 的 `Tempo::sample_at` 用 `i128` 计算并支持任意 `beat`/`tick`，`bar_of_sample` 分两步整除并做 `u64` 截断；这些与 Lean 模型之间**没有精化证明**，只由 `yue-conformance/tests/time_exact.rs` 的随机与边界测试覆盖。未建模的部分包括：

1. 任意 `(bar, beat, tick)` 的 `sample_at` 与 `bar_of_sample` 完整互逆。
2. `i128` 中间量的溢出边界与负数截断。
3. `ticks_per_beat` 不整除时的完整路径。

模型假设与差异逐条登记在 `docs/proofs/THEOREMS.md`。
