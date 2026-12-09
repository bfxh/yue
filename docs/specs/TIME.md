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

## 没有证明的部分

Lean 工程当前**没有**时间换算的定理。原因：`sample_at` 涉及 `i128` 乘除、`u64` 截断与 `ceil` 的分段讨论，形式化成本高于本阶段的收益；Rust 侧用随机化测试覆盖。

若要补证明，建议先证：

1. `sample_at` 对 `bar` 单调不减（`i128` 非负区间）。
2. `bar_of_sample(sample_at(b)) ≥ b` 与 `≤ b` 的两侧夹逼。
3. `ceil` 与 `bar_of_sample` 的下取整在同一有理数栅格上互逆。

这三条已登记在 `docs/proofs/THEOREMS.md` 的"待证清单"，不算已完成。
