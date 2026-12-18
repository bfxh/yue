# 音乐时间换算

## 为什么不用浮点

140 BPM、48 kHz、4/4 拍下，一拍是 `60 * 48000 / 140 = 20571.428…` 个样本。浮点每次重算都会引入新的舍入；长跑几个小时，小节边界就会漂到前一小节或后一小节。

`yue-time` 把速度存成有理数，快速路径用 `i128`，溢出时用 256 位精确整数，只在最终样本位置取整一次。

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

## 退化输入与溢出边界

- `Rational::new` 用 `i128` 做约分与符号归一，`i64::MIN` 作为分子不会被 `.abs()` 溢出；约分结果
  无法用 `i64` 表示（如 `Rational::new(i64::MIN, -1)`、`Rational::new(1, i64::MIN)`）时明确 panic。
- `sample_at` / `bar_of_sample` 对采样率为 0、拍号/分拍为 0、速度为 0 或负的退化 `Tempo`
  返回 0；`sample_at` 先用 `i128` 计算，若中间量会溢出则改用 256 位精确分子/分母并二分最小
  上取整，只有真实结果超过 `u64::MAX` 时才饱和；`bar_of_sample` 用 `u128` 并约去 `ticks_per_beat`
  避免中间溢出，结果超过 `u64::MAX` 时同样饱和。二者不再因极端参数 panic。
- `samples_per_beat` 在不能整除时不返回样本数；商超出 `u64` 可表示范围（例如
  `Rational::new(1, i64::MAX)` 的极慢速度）时返回 `None` 而不是 `as u64` 静默截断；
  `samples_per_bar` 继承该 `None`，并在乘以拍数溢出时也返回 `None`。

## 测试

`yue-conformance/tests/time_exact.rs`：

- 10 种速度 × 3 种采样率 × 多个小节边界，验证 `bar_of_sample(sample_at(b)) == b`。
- 分数速度（`127.5`、`140/3` 等）跑 2000 个小节，验证 `sample_at` 单调不减。
- bar 0 的边界单独覆盖（从 `sample_at(0)` 起算，避免"prev = 0"假设）。
- `yue-time` 单测与 `crates/yue-time/tests/test_panic_range.rs` 覆盖 `i64::MIN` 约分、零采样率、
  零速度/拍号、`i64::MAX` 速度、`u64::MAX` 样本位置的溢出边界，以及极慢速度下
  `samples_per_beat`/`samples_per_bar` 返回 `None` 而非截断；`time_exact.rs` 另有极端
  `bpm.num = 10^18`/`ticks_per_beat = u32::MAX` 的 `i128` 中间溢出回归，验证精确值
  `98_956_046_476_800` 未被误饱和。

## Lean 模型（已完成的部分）

`proofs/Yue/Time.lean` 对小节边界与任意 `(bar, beat, tick)` 建立整数模型：

```
N = bpm.num
B = beats_per_bar
T = ticks_per_beat
P = 60 * bpm.den * sample_rate
sampleAtBar N B P b = (b * (B * P) + N - 1) / N
barOfSample N B P s = (s * N) / (B * P)
sampleAtTick N B T P bar beat tick =
  (((bar * B + beat) * T + tick) * P + N * T - 1) / (N * T)
sampleAtTickCapped ... = min (sampleAtTick ...) (2^64 - 1)
```

已证 26 条：`sampleAtBar` 单调不减、`sampleAtBar 0 = 0`、在 `0 < N` / `0 < B` / `0 < P` / 一小节至少一个样本前提下严格递增且 `barOfSample (sampleAtBar b) = b`、`barOfSample` 单调不减、bar 量化上下界；以及任意 `beat`/`tick` 的 `sampleAtTick` 零值/退化到 `sampleAtBar`、对 `bar`/`beat`/`tick` 及三分量的单调性、ceil 上下界、`sampleAtTickCapped` 的未饱和相等/饱和到 `u64Max`，和一个极端参数见证（展开分子超出 `i128` 最大值，但精确结果 `98_956_046_476_800` 仍在 `u64` 内且截顶结果等于精确值）。还证明了任意 `(bar, beat, tick)` 与 `barOfSample` 的精确关系：样本点位于 `bar` 与下一小节边界之间，反推小节只能是 `bar` 或 `bar+1`；严格小于下一小节边界时恰为 `bar`，恰等于下一小节边界时为 `bar+1`，两者构成充要条件，并有边界见证。

## 尚未证明的部分

Rust 的 `Tempo::sample_at` 用 `i128` 计算并支持任意 `beat`/`tick`，`bar_of_sample` 分两步整除并做 `u64` 截断；这些与 Lean 模型之间**没有精化证明**，只由 `yue-conformance/tests/time_exact.rs` 的随机与边界测试覆盖。未建模的部分包括：

1. Rust `i128` 快速路径、`Wide256` 乘法与二分上取整的逐位实现精化，以及负数截断路径。
2. `time_exact.rs` 中零依赖 `BigU` 大整数对拍与 Lean 模型之间的形式精化（任意拍/分拍反推 `{bar, bar+1}` 的整数关系已由 `Yue.Time` 覆盖）。

模型假设与差异逐条登记在 `docs/proofs/THEOREMS.md`。
