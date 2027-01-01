# `yue-resample` 规范（多相 FIR 有理速率重采样）

状态：独立 crate 已实现，并已通过 `ResampleMode::PolyphaseFir` 接入 `yue-graph::Executor` 的异速率边重采样与 PDC（自 2027-01-01 起为图执行器默认边模式；`ZeroOrderHold` 保留为显式兼容选项）。图侧语义见 `docs/specs/GRAPH.md`。

## 1. 比例与时间轴

`Resampler` 的比例 `up/down` 表示**输出样本数 / 输入样本数**（输出/输入采样率）：

- 构造时用 `gcd` 约分；`up = 0` 或 `down = 0` 返回 `ZeroRatio`。
- 输出样本 `n` 对应的连续输入时间为 `n * down / up`，拆成
  `q = floor(n*down/up)`、`r = (n*down) mod up`（相位 `r ∈ [0, up)`）。
- 滤波中心在 `q + r/up`，输入抽头范围是 `q - half_len ..= q + half_len`，共 `2*half_len + 1` 个抽头。
- 因此因果前瞻为 `half_len` 个输入样本（`latency_input_samples()`）；这不是 0 延迟重采样器。
- 限制：约分后 `up ≤ MAX_PHASES = 2048`；`1 ≤ half_len ≤ MAX_HALF_LEN = 128`；
  系数表 `up * (2*half_len+1) ≤ MAX_COEFFICIENTS = 1,048,576`。
- 默认 `half_len = min(128, 16 * max(1, ceil(down/up)))`：下采样倍数越大，抽头越多以维持阻带；
  当 `down/up > 8` 时默认值被 128 封顶，阻带质量可能不足，调用方可显式指定 `with_half_len`（上限同样 128）。
- 质量档位 `ResampleQuality` 只缩放默认抽头数，不改变比例、时间轴或输出样本数：
  `Draft` 为默认的一半（至少 1），`Standard` 等于默认值（与 `new` 逐样本一致），
  `High` 为默认的 2 倍，`Ultra` 为默认的 4 倍；后两者都封顶到 128。
  对应接口为 `Resampler::plan_quality`、`quality_work_samples`、`with_quality`；
  实际抽头数以 `Resampler::half_len()` 为准，档位名称可由 `ResampleQuality::parse/as_str` 互转。
- 命令行 WAV 转换：`yue resample <in.wav> <out.wav> --rate N [--quality draft|standard|high|ultra] [--half-len N]`。
  支持单声道/立体声，按 4096 帧分块调用流式接口并 `flush`，输出帧数为
  `ceil(输入帧数 * 目标采样率 / 输入采样率)`；`--quality` 与 `--half-len` 互斥。
- 证书查询：`design_certificate(up, down, half_len)` 与 `Resampler::certificate()` 返回
  与已证明默认设计精确匹配的 [`DesignCertificate`](#8-运行时证书接口)，不匹配时返回 `None`。

## 2. 系数设计（确定性、离线构造）

对每个相位 `r = 0..up-1`，令 `frac = r/up`，对 `m = -half_len ..= half_len`：

- 截止频率：`fc = 0.5 * min(1, up/down)`（以输入采样率为单位的周期/样本）。
- 原型：`h(x) = 2*fc * sinc(2*fc*x)`，其中 `x = m - frac`，`sinc(z) = sin(pi*z)/(pi*z)`。
- 窗：Blackman 窗 `w(t) = 0.42 + 0.5*cos(pi*t) + 0.08*cos(2*pi*t)`，`t = x / (half_len + 1)`，
  且 `|t| >= 1` 时取 0。
- 量化：`raw = h(x) * w(t)` 量化到 Q31（`ONE = 2^30`，先四舍五入并夹到 `[-ONE, ONE]`）。
- 归一化：把中心抽头（`m = 0`）加上 `ONE - 相位系数和`，再夹到 **i32** 范围（不是再夹到 `±ONE`）。
  若调整值可由 `i32` 表示，系数和恰为 `ONE`，稳态 DC 增益严格为 1；否则 DC 绝对偏差等于夹取损失除以 `ONE`。
  在下述有限 binary64 最近偶数模型中，全部合法配置均已证明不会触发这个夹取。Rust 与模型按实例对拍。
- 三角函数的确定性：构造时不调用平台 libm 的 `sin`/`cos`，而是用固定泰勒级数的
  `sin_pi(x)`（只使用 IEEE-754 基本四则运算与 `floor`/`round`）。这样系数生成不依赖平台数学库；
  但跨平台的 IEEE-754 严格一致性没有 Lean 证明，只作为实现约定记录在此。
- 构造阶段会分配系数表 `Vec<i32>` 和环形历史 `Vec<i32>`；`process_into` / `flush_into` 不分配。
- 公开预检接口：`Resampler::plan_default(up, down)` 校验并返回约分后的 `(up, down, half_len)`，
  `Resampler::default_work_samples(up, down)` 返回默认配置下系数表与环形历史合计占用的 `i32`
  样本数；两者都不分配系数表，供图执行器在分配前做资源记账。

## 3. 流式执行与缓冲语义

- 环形输入历史长度固定为 `taps = 2*half_len+1`，保存最近 `taps` 个输入样本。
- 输出 `n` 可计算的条件是 `q + half_len < in_count`（所有抽头都已到达，或超出输入起点按 0 处理）。
  在 `u128` 上比较 `q128 + half` 和 `in_count`，只在就绪时转为 `u64`；按 `end=q+K`、`back=2K−j` 读取，`end<back` 取零，否则读 `end−back`。这样未来中心超出 u64 也不会让当前块在写出后报错，且 `q+j` 不会先溢出。
- 若送入 `input_len` 个输入后总输入数为 `C`，可确定的总输出数为
  `ceil(max(0, C - half_len) * up / down)`；`output_capacity` 返回本次块将新增的输出数。
- `process_into(input, out)`：
  1. 若已 flush 且 `input` 非空 → `AlreadyFlushed`；
  2. 预检每个输入样本是否在 `[-ONE, ONE]`（越界返回 `InputOutOfRange { index }`）；
  3. 预检 `out.len() >= output_capacity(input.len())`（不足返回 `OutputTooSmall { needed, got }`）；
  4. 全部预检通过后才推进状态；逐样本写入环形历史，并在条件满足时产出输出。
  任何错误都不修改 `ring`、`in_count`、`next_out` 或 `flushed`。
- `flush_into(out)`：补 `half_len` 个零输入抽头，排空剩余输出；总输出数恰好为
  `ceil(L * up / down)`（`L` 为 flush 前输入数）。重复调用返回 `Ok(0)`；flush 后 `process_into`
  非空输入返回 `AlreadyFlushed`。缓冲不足时同样在修改状态前报错。
- `reset()`：清空环形历史与计数、清除 flush 标记，保留系数表，热路径无分配。
- 累加：Q31 样本 × Q31 系数使用 `i128` 累加（避免多抽头超出 `i64`），出口按
  `(acc + 2^29) >> 30` 舍入并饱和到 `[-ONE, ONE]`。这里与 `yue-mix` 的 `i64` 累加约定不同：
  重采样单输出抽头数最多 257，使用 `i128` 是为了不依赖更紧的系数上界假设。

## 4. 错误类型

`ResampleError`：`ZeroRatio`、`RatioTooLarge { up, down }`、`InvalidHalfLen(usize)`、
`CoefficientsTooLarge { count }`、`InputOutOfRange { index }`、`OutputTooSmall { needed, got }`、
`AlreadyFlushed`、`PositionOverflow`，均实现 `Display` 与 `std::error::Error`。

## 5. 测试覆盖

`crates/yue-resample/src/lib.rs` 29 个单元测试（另 `cert.rs` 1 个任意精度整数测试）：

- 比例校验/约分、`48000/44100 -> 160/147`、默认抽头与前瞻；
- 各相位 Q31 系数和恰好为 `ONE`，零相位系数关于中心对称；
- 稳态 DC 增益严格为 `ONE`；
- 多种比例的 flush 输出数恰好 `ceil(L*up/down)`、重复 flush、flush 后拒绝输入；
- 多种比例与不等长分块下，整块处理与分块+flush 逐样本一致；
- 输入越界/输出不足/flush 缓冲不足的错误不修改状态；
- `reset` 后重跑结果逐样本一致；
- 输入短于前瞻时不产出，达到前瞻后立即产出；
- 1/2 下采样对输入 Nyquist 交替音（0.5 cycle/input）的峰值抑制到 `< ONE/100`；
- 2x 上采样低频正弦的峰值/RMS 保持在合理范围；
- 脉冲响应有限且不越界；
- `plan_default` / `default_work_samples` 与 `new` 的约分比例、默认抽头数和分配合计一致；
- 最大抽头 128 与最大相位 2048 系数表仍归一化到 `ONE`；
- 极端系数全部取 `ONE` 边界时累加/舍入/削波不溢出 `i128` 并饱和到合法 `i32` 范围；
- 最大抽头 DC 增益仍为 `ONE`；
- 在接近 `u64::MAX` 的常值前缀状态，最后有效抽头不回绕，下一未就绪中心不影响当前块；真正的计数溢出仍在预检时拒绝；
- 四档质量缩放的抽头/工作集/输出总数与边界封顶、`Standard` 与 `new` 逐样本一致、档位名称解析与非法比例错误一致；
- 证书查询对三套默认设计及任意约分输入的正确匹配、频带精确有理数与 Hz 换算、非匹配抽头返回 `None`；
- 三套已证固定系数表的 FNV-1a 指纹冻结，系数生成器变化时强制提示同步复核证书；
- 数值频响审计对三套已证设计取样并落在其连续频带界内（含通带/阻带、上采样无阻带）；
- `DesignSpec` 在四档中选最小满足项（半带标准档、宽松草稿档、上采样复误差约束、无解）；
- 审计/自动设计的通带、阻带、网格点、容差和非法比例错误分支；
- 任意设计的精确连续证书：147/160（含保护阻带）、160/147、1/2（含保护阻带）与 3/2 均给出 `ContinuousCertificate`，数值审计落在证书界内；`ResponseAudit`/`DesignChoice` 同步携带证书；请求频带非法、NaN、Nyquist 阻带和 3 抽头平坦通带等边界返回错误或 `None`。

`crates/yue-cli/tests/cli.rs` 端到端测试覆盖立体声 16→12 kHz 分块、质量档位与 `--half-len` 输出校验、三套默认设计的 `certified:` 与 `verified: continuous ...` 连续证书报告及未证抽头省略、44.1→48 kHz 长输入 CLI 输出与库单块输出逐样本一致、非法参数/未知选项/超相位比例失败且不 panic，以及 `yue design` 的 `status=verified`/`audited` 输出。

`crates/yue-conformance/tests/resample_stream.rs`（3 个测试）：固定种子随机化测试遍历 `up,down ∈ 1..=6`
全部 36 组比例，随机抽头数、随机 Q31 输入和随机分块，验证分块输出与整块输出逐样本一致，
且总样本数等于 `ceil(len*up/down)`；以独立 `readyCount` 公式核对运行中每次 `process_into` 的输出数与分块无关性；
另对四档质量与多组比例的整块/随机分块输出做逐样本一致校验。

这些测试证明的是具体样本的数值行为与流式一致性；解析频响界来自第 6 节引用的独立 Lean 工程及其运行时证书，不由此处样本测试推导。

## 6. Lean 证明与边界

`proofs/Yue/Resample.lean` 12 条定理（`phaseAt` / `centerAt` / `outCount` 的自然数模型）：

- 相位 `< up`、相位零点、中心零点、`center*up + phase = n*down` 分解；
- 中心随输出序号单调；
- 相位以 `up` 为周期、中心每 `up` 个输出前进 `down`；
- 总输出数 `outCount` 的零点、单调性、`down=1` 时等于 `len*up`；
- `ceilDivR_add_ge`：`ceil((a+b)/d) ≤ ceil(a/d) + ceil(b/d)`；
- `outCount_latency_gap`：`outCount len ≤ outCount (len-half) + latencyOut half`（其中
  `latencyOut half = ceil(half*up/down)`，是图侧 FIR 边延迟取整时“已产出输出足够消费”的整数依据）。

`proofs/Yue/ResampleFir.lean` 21 条定理（`Int`/`Nat` 数值界与调度模型）：

- 257 抽头极值 `firMaxAbs` 严格小于 `2^127`，加四舍五入偏移后仍落在 `i128` 范围；
- 任意等长点积与 FIR 累加的绝对值不超过 `firMaxAbs`，累加值及加偏移后的整数可用 `i128` 表示；
- 削波输出恒在 `[-ONE, ONE]` 且落在 `i32` 范围；归一化系数对合法常值输入输出恒等；
- 定义 `readyCount up down half len = outCount up down (len - half)`，证明中心可用当且仅当输出序号小于 `readyCount`、`readyCount` 对长度单调、flush 后达到 `outCount`、分块输出数可加且处理分块保持下一输出序号状态。

### 独立解析模型（非主证明工程）

[定义与验收](../../research/resample-error-bound/) 使用输入角频率 `ω`，令 `K=half_len`、`β=2fc`、`x=m−frac`。`H(ω)=Σh exp(iωx)` 已去掉理想分数相位；通带 `|ω|<πβ` 的目标 `b=1`，阻带 `πβ<|ω|≤π` 的目标 `b=0`。截止点不作承诺。

- **M1 已证**：矩形截断 `h=β sinc₀(πβx)`（`sinc₀(z)=sin(z)/z`，零点取 1）在 `|ω−v|≤r`、`(K+1)r≤1` 上的复误差不超过 `E=|H(v)−b|+r|H′(v)|+r²Σ|h|x²`。有限和保留相消，不是假设尾项绝对可和。
  零相位另有无网格闭式界：`0<β≤1` 且不在截止点时，令 `t₊=πβ+|ω|`、`t₋=abs(πβ−|ω|)`，误差 ≤ `2/(π(2K+1)) · (1/sin(t₊/2)+1/sin(t₋/2))`。该式不直接推广到非零相位。
- **M2 已证**：`0≤W≤1`，延拓后 `|W′|≤33π/50`，端点导数为零。窗后也适用 E；另有 `0,±s,±2s` 五个移频矩形误差按 `0.42,0.25,0.25,0.04,0.04` 加权的上界，`s=π/(K+1)`。通带幅度纹波、阻带幅度均受相应复误差控制；`E<1` 的通带内残余相位斜率 `|Im(H′/H)|≤(|H′(v)|+2rΣ|h|x²)/(1−E)`（输入样本），不是常群延迟保证。
- **M3 已证**：对任意正整数 `u,d`，稳态单音按 `Ω=ωd/u−2πk` 折叠；每个输出及去载波后每个归一化边带的误差 ≤ 各相位 E 的最大值。`u<d` 且在阻带则 `|ωd/u|>π`。覆盖全带时再对覆盖单元取最大。此处不含补零瞬态和非线性削波。
- **M4 已证（浮点预算带假设）**：`S=2^30`，`U=1/(2S)`。假定原型、窗（含自变量）及最后乘积的绝对误差分别 ≤ `ep,ew,em`，则 `F=ep+(1+ep)ew+em`。`|z|≤2` 时实数 23 次正弦多项式的截断界是 `2|z|^25/25!`，不是整个浮点误差。表误差 `T=2(2K+1)(F+U)+|1−ΣB|+L`，`B` 为未补偿的精确窗后抽头，`L` 是中心夹取损失除以 S。线性复误差 ≤ `E+T`；与同样削波的实数 B 点积比，输出绝对误差 ≤ `T+U`（含补零）。不承诺任意比率的 T 都小。
  对幅度为 `A` 的复单音取实部，若每个输入样本与该实部相差至多 `η`，相对同样削波的理想单音，绝对误差 ≤ `T+U+ηΣ|B|+|A|·max相位 E`。非稳态必须把边界误差纳入 `η`。

#### 逐操作误差界（带基础算术假设）

令 `e=2⁻⁴⁴`。假定 `fl` 在 `[-512,512]` 上的绝对舍入误差 ≤ e、保持 `n/2`（整数 `|n|≤2048`）精确，且 `0<fl(10⁻¹⁵)≤10⁻¹⁴`。对所有合法的表参数，[具体误差证明](../../research/resample-error-bound/Fir/PrototypeError.lean) 推出 `ep=7000000e`、`ew=100e`、`em=e`，无需另给三项系数预算。原始系数误差 ≤ `1/2500000`，相对同样削波的未补偿实数点积，最终误差 ≤ `|1−ΣB|+L+1/4800`。这些基本条件尚未对 Rust 运行平台形式化证明。

[有限 binary64 最近偶数模型](../../research/resample-error-bound/Fir/Even.lean) 中，实值 `m·2^k` 满足 `|m|≤2^53−1, −1074≤k≤971`。已证明最近值存在、并列时恰有一个偶数有效数候选、最近偶数选择唯一，并由此推出三条算术条件。`even_raw` 和 `even_output` 对该实值模型不再外加误差预算。模型不区分正负零，非有限数及溢出行为不在结论内。`python verify.py B64` 用整数比值逐操作复算并对拍，不能替代 Rust 精化。

#### 48 kHz → 24 kHz 默认配置（固定表已证）

[量化表证书](../../research/resample-error-bound/Fir/Halfband.lean) 使用 `K=32` 的 65 个整数。对 `|ω|≤3π/8`，`‖H−1‖≤1/3000`；对 `5π/8≤|ω|≤π`，`‖H‖≤1/3000`。这是连续频带界，分别对应绝对频率 0–9 kHz 和 15–24 kHz；不包括中间过渡带。该表相对同样削波理想单音的解码误差 ≤ `‖A‖/3000+η·1817563932/1073741824+1/2147483648`。A 含中心位置的载波相位，η 含输入舍入与边界误差。

此证书不依赖浮点假设，也没有证明所有平台必然生成该表。`python verify.py CERT` 用默认构造器检查全部 65 项和实际输出；若表不匹配，须重建证书。通用浮点模型可用 `python verify.py ROUND` 对拍。

#### 44.1 ↔ 48 kHz 默认配置（两张固定整数表已证）

输入频率使用绝对值。下列各界覆盖整个闭区间和全部相位，不需要浮点近似的频率网格。

| 输出率 / 输入率 | 通带 | 幅度纹波 | 复误差 | 去相位响应导数模 | 保护阻带 |
| --- | --- | --- | --- | --- | --- |
| [147/160](../../research/resample-error-bound/Fir/Downsample.lean)，K=32 | ≤18 kHz | ≤1/3900 | ≤1/80 | ≤1/225 | 23.625–24 kHz 幅度 ≤1/100 |
| [160/147](../../research/resample-error-bound/Fir/Upsample.lean)，K=16 | ≤18.375 kHz | ≤1/1100 | ≤1/24 | ≤1/70 | 无高于输出 Nyquist 的输入频带 |

`down_folded_stop` 证明该保护阻带的频率确实折回；没有对 22.05–23.625 kHz 作同样承诺。两方向的通带复误差及降采样阻带幅度界均传至每个输出时刻、载波偏差与去载波后各非零归一化镜像。`rate_output` 给出相对同样削波理想实单音的样本误差 `≤ ‖A‖·ε + η·Σ|qⱼ/S| + 1/(2S)`，ε 为该带复误差界，η 包括边界误差。非线性输出不沿用线性频谱界。

`python verify.py RATE` 与 `python bank_source.py --check` 分别逐项对拍默认构造器及重建证书源码。当前两张表共 14835 个整数；上述连续界对所列整数已证，跨平台都得到同一张表尚未证明。

#### 全参数中心余量与流输出（研究模型已证）

对每侧 `x=j+1±a`，首瓣由 `2β max(0,1−βx)` 包住，左右三角包络之和 ≤2；每一侧其余加窗 sinc 的带符号和绝对值 ≤`1/π`。因此实数中心补偿后绝对值 ≤`1+2/π≤5/3`。[中心余量定理](../../research/resample-error-bound/Fir/NoClamp.lean) 将此界传到最近偶数生成器：`|adjusted|≤1879048192`，严格在 `i32` 内，`L=0`（此处 L 指夹取损失），每行和恰为 S。

将精确实数行 B 也执行 `B*[K]=B[K]+1−ΣB`，其他项不变。[全流定理](../../research/resample-error-bound/Fir/Pipeline.lean) 对所有合法输入、通过计数预检的完整流给出：输出数是 `ceil(输入长度·u/d)`，任意分块含空块的发出次序一致；逐项对同样削波的 `B*` 全历史点积，误差 ≤ `1/4800`，对未补偿 B 则 ≤ `|1−ΣB|+1/4800`。输入与参考使用相同双端补零。这个常数仅衡量实现误差，不能取代频带设计误差。

[定宽运算](../../research/resample-error-bound/Fir/Machine.lean) 覆盖 `Int32`、`Int64`、`BitVec 128` 的乘加、算术右移及饱和。[控制逻辑](../../research/resample-error-bound/Fir/Control.lean) 和[环形读取](../../research/resample-error-bound/Fir/Ring.lean) 证明时刻 `floor(nd/u)+K+1` 上按余数取行、按年龄从环形历史取值与有符号 `q+j−K` 的全历史结果一致。`StreamOK` 要求含 K 个尾零的输入总数和总输出数均能由 u64 表示。

#### 有限宽带与混叠能量（研究模型已证）

有限复单音叠加、每音幅度 Aᵢ 和误差界 εᵢ，令 `Bmix=Σ‖Aᵢ‖εᵢ`。任意有限输出集合 W 的线性误差能量 ≤ `card(W)·Bmix²`。48→44.1 kHz 的各音均在 23.625–24 kHz 保护阻带时，取 `Bmix=Σ‖Aᵢ‖/100`。若各 `zᵢ=exp(i dωᵢ)` 的 N 次幂相同，连续 Nu 个输出可按相同 z 分组后平方求和；同一组仍要相干相加。只靠输入频率不同不能去掉交叉项。

[任意有理比率路线](../../research/resample-error-bound/Fir/Design.lean) 可取 `εᵢ=1/4800 + max相位 E(B*,bᵢ,vᵢ,rᵢ)`，每个频率须落在自己的合法单元内。有限长实部量化输入的实际削波输出误差 ≤ `Bmix+Σ|qⱼ/S|ηⱼ+U`，其中实部在输入支撑内须不超幅，`ηⱼ` 在支撑内为 U，外部为缺失样本绝对值。输出残差能量按此界逐项平方相加，不套用削波前正交性。

`python verify.py CENTER TRACE WIDE DESIGN` 复核主瓣补偿、真实槽位和分块、相干与正交频点、一般比率的边界能量。

#### 验证边界

[数值复核](../../research/resample-error-bound/verify.py) 用实际系数和逐样本输出检查四个阶段。实测 `u/d=1/4294967295, K=128` 时未补偿的直流偏差约 `0.999999975`。因此不能把中心补偿忽略，或把最大下采样倍率下的误差当作若干 LSB。

**未证**：手写模型到 Rust 源码、编译器、内存与每个平台浮点实现的逐位精化，异常与分配失败路径，图级 `pending`/PDC 队列，一般连续谱、回调耗时、连续声学与感知音质。

## 7. 与图执行器的关系

`yue-graph::Executor` 通过 `compile_exec_with_resampling` / `Executor::prepare_with_resampling`
的 `ResampleMode::PolyphaseFir` 使用本 crate：

1. 每条异速率边独立构造 `Resampler`，比例 `up/down = dst_rate/src_rate`（约分），
   同速率边不插重采样器；比例/系数表超限返回 `ExecError::Resample`。
2. 因果前瞻 `half` 个源样本换算到目的域为 `delayDst = ceil(half * dst_rate/src_rate)`
   个目的样本，计入该边到达时刻与 PDC 补齐；执行时目的全局样本 `k` 取流输出
   `y[k - delayDst]`（`k < delayDst` 为 0），再过 PDC 延迟线。
3. 源节点每块输出按顺序送入边的 `Resampler::process_into`；新产出先进入预分配的
   `pending` 环形队列，再按目的块消费。`fresh` 与 `pending` 容量在 `prepare_with_resampling`
   一次分配，`process_block` 不堆分配。
4. 预检错误仍不推进执行器状态；FIR 配置错误在 `compile_exec_with_resampling` /
   `prepare_with_resampling` 阶段返回。
5. 每条 FIR 边的 `Resampler` 系数表与环形历史都计入 `Executor` 的 `MAX_WORK_SAMPLES` 预算；
   编译期使用 `plan_default` 不分配系数表，`prepare_with_resampling` 在构造前用
   `default_work_samples` 记账，超限返回 `ExecError::ResourceLimit`。

`compile_exec` / `Executor::prepare` 默认使用 `PolyphaseFir`（ADR-0003）；`ZeroOrderHold` 仍可显式选择。

## 8. 运行时证书接口

`yue-resample` 把第 6 节三套已证默认整数表固化为只读元数据，避免调用方自行抄写常数或误套到其他抽头数：

- 公开类型 `Rational`（精确非负有理数，`value()` 转浮点，`scaled(rate)` 换算为 Hz）、
  `CertifiedStopband` 与 `DesignCertificate`。
- `design_certificate(up, down, half_len)` 先约分 `up/down`，仅当约分比例与 `half_len`
  同时精确匹配某套已证默认设计时返回静态证书；`Resampler::certificate()` 使用实例的实际
  比例和抽头数调用同一查询。自定义抽头数或 `High`/`Ultra` 档位通常不匹配，返回 `None`。
- 证书频带以**输入采样率**归一化（周期/输入样本）：`DesignCertificate::passband_high_hz`、
  `stopband_low_hz`、`stopband_high_hz` 可按任意输入采样率换算 Hz；比例相同时频带随采样率线性缩放。
- 三套证书与第 6 节固定表一致：
  - `147/160`（48→44.1 kHz），`K=32`：通带上界 `3/8`（18 kHz@48k），纹波 `1/3900`、
    复误差 `1/80`、导数 `1/225`；保护阻带 `63/128..1/2`（23.625–24 kHz@48k），幅度 `1/100`。
  - `160/147`（44.1→48 kHz），`K=16`：通带上界 `5/12`（18.375 kHz@44.1k），纹波 `1/1100`、
    复误差 `1/24`、导数 `1/70`；无保护阻带承诺。
  - `1/2`（48→24 kHz），`K=32`：通带上界 `3/16`（9 kHz@48k），纹波/复误差 `1/3000`；
    保护阻带 `5/16..1/2`（15–24 kHz@48k），幅度 `1/3000`；未给出导数界。
- 单元测试冻结三套系数表的 FNV-1a 指纹：修改 `sin_pi`、窗、默认抽头或系数生成逻辑导致表变化时，
  测试失败，必须重新运行 `research/resample-error-bound/verify.py` 并复核证书后才能更新指纹。
- `yue resample` 在匹配证书时追加一行 `certified: ...` 报告（精确有理数界与按输入采样率换算的 Hz）；
  随后调用 `continuous_certificate` 以静态证书的频带为请求，成功时再追加 `verified: continuous ...` 行，
  证明失败时退回 `audited: ...`。不匹配的档位/抽头不输出这两行。证书只说明第 6 节所列线性频响误差界，
  不包含第 6 节“未证”范围。

## 9. 数值频响审计、自动档位选择与连续频带证书

本节把有限网格数值审计与任意设计的精确整数连续证书放在一起：数值审计用于筛选与实现对照，
**不是形式化证明**；`continuous_certificate` 才给出不依赖采样网格的精确有理界。固定三套表的静态证书
仍由第 6 节及第 8 节的精确匹配查询提供。

- `Resampler::audit(passband, stopband: Option<f64>, grid_points)` 在每个频带取含两端的等距频点，
  对全部相位计算去分数延迟后的频响 `H_p(ω)`：通带 `[0, passband]` 相对目标 1 报告最大幅度纹波
  `passband_max_ripple` 与最大复误差 `passband_max_complex_error`；若给出阻带下界，则对
  `[stopband, 0.5]` 相对目标 0 报告 `stopband_max_gain` 和 `stopband_rejection_db()`。频带均以输入采样率
  归一化（周期/输入样本），默认误差类型为 `DesignError`（拦截非有限数、越界、网格点数超限）。
- **方向语义**：阻带只对降采样（`up < down`）的混叠抑制有意义；上采样（`up >= down`）输入 Nyquist 内
  全部是通带，镜像抑制由 `passband_max_complex_error` 控制（相位误差的相干/非相干上界），因此上采样
  应使用 `stopband=None`，不要把 `[stop, 0.5]` 当成阻带目标 0。
- `ResponseAudit` 在比例与 `half_len` 精确匹配时附带 `DesignCertificate`；未匹配的设计仍可审计，
  但 `certificate` 为 `None`。`continuous_certificate` 字段同时携带本次请求频带的 `ContinuousCertificate`
  （无法证明时为 `None`）。
- `DesignSpec`（`up`/`down`、通带上界、`max_passband_ripple`、可选 `max_passband_complex_error`、
  可选 `StopbandSpec { cycles_per_sample, max_gain }`、`grid_points`）的 `design()` 在
  `Draft`/`Standard`/`High`/`Ultra` 四档中按实际抽头数从小到大搜索，返回首个全部满足的
  `DesignChoice`（含质量档位、数值审计、工作集样本数与 `continuous_certificate`）；四档都不满足返回
  `DesignError::NoDesign`。这属于当前窗函数 sinc 设计族内的**自动档位选择**，不是任意滤波器综合器；
  采样网格上的数值满足仍不等于连续频带的数学证明；`design()` 命中后优先调用 `verify_spec(self)` 尝试附加覆盖完整请求频带且满足容差的连续证书，最终是否 `verified` 以 `continuous_certificate` 存在且 `covers_spec(&spec)` 为准。
- CLI：`yue design --up N --down N --pass CYC --ripple R [--complex R] [--stop CYC --stop-gain G] [--grid N] [--half-len N | --min-half-len] [--require-verified] [--explain-verified] [--suggest-verified]`
  （`--grid` 默认 128，范围 `2..=4096`；`--stop`/`--stop-gain` 必须成对；严格拒绝未知/重复/非有限参数）。
  输出 `up/down/quality/half_len/taps/work/pass_ripple/pass_complex/stop_gain/stop_db/certificate/status`；
  无阻带时 `stop_gain=none stop_db=none`。仅当 `continuous_certificate` 存在且
  `covers_spec(&spec)` 通过时输出 `status=verified` 并追加 `verified: continuous ...` 行，给出通带/阻带
  周期/样本、纹波、复误差、导数和阻带幅度界；否则输出 `status=audited`，有证书但未覆盖完整请求频带/
  未达请求界时追加 `audited: continuous certificate covers only a quantized subset or misses requested limits`，
  无证书时追加 `audited: finite-grid measurements only; no continuous certificate`。默认 `design()` 以网格
  审计选档，命中后优先尝试 `verify_spec(self)` 附加覆盖完整请求频带的证书，失败则回退保留量化子集证书；
  `--require-verified` 改用 `DesignSpec::design_verified()`，要求证书覆盖完整请求频带并满足请求容差，
  否则命令失败（`DesignError::NoCertifiedDesign`）。`--explain-verified` 在标准错误输出每个标准档位的诊断行
  （`diagnose quality=... half_len=... accepted=...` 及逐项 `checks passband/ripple/complex/stopband_band/stopband_amp`），
  区分“没有生成证书”与“证书存在但某一项界/频带不满足请求”。`--half-len N`（`1..=128`）绕过标准四档
  搜索，用 `Resampler::with_half_len` 构造单个自定义实例并经 `Resampler::verify_spec` 做同一套完整请求
  严格检查（诊断行 `quality=custom`、`attempts=1`、`work` 取该实例的 `work_samples()`）；默认若证书不满足
  请求则输出 `status=audited` 并说明证书未达请求，`--require-verified` 失败（`DesignError::NoCertifiedCustomDesign`），
  参数非法报错。`--min-half-len` 与 `--half-len` 互斥，逐个扫描 `half_len=1..=128` 并输出首个严格通过的
  最小自定义抽头数（`DesignSpec::min_verified_half_len()`）；无任何抽头通过时返回
  `DesignError::NoCertifiedCustomDesign`。`--suggest-verified` 在标准错误输出每个候选证书可证明的最紧容差建议
  （`suggest quality=... half_len=... pass=... ripple=... complex=... [stop=... stop_gain=...]`，
  无证书时 `certificate=none`）；容差由证书有理界向上取整为最小 `f64`（`Rational::upper_f64`），
  因此原频带加上建议容差可直接严格通过；与 `--require-verified` 同用时先打印建议再失败。

### 9.1 任意设计连续频带证书

- 公开类型 `ContinuousCertificate`（`up`/`down`/`half_len`、通带上界、纹波界、复误差界、导数界、
  `stopband: Option<CertifiedStopband>`）提供 `passband_high_hz`、`stopband_low_hz`、`stopband_high_hz`。
  `Resampler::continuous_certificate(passband, stopband)` 先校验 `0<passband<0.5` 与
  `passband<stopband<=0.5`（`stopband` 为 `Some` 时），失败返回 `DesignError::InvalidPassband` 或
  `InvalidStopband`；无法证明（包括阻带下界为 0.5 时没有开区间）时返回 `Ok(None)`。
- 频带量化为 `S=4096` 整数格：通带 `n=floor(passband*S)`（`n<2048`），阻带 `m=ceil(stopband*S)`（`m<2048`）。
  证书只覆盖量化后的子/超集频带，因而对请求频带安全。通带/阻带覆盖分别取最接近 `cos` 界的
  有理参数 `r/d`（通带 `d≤128`、阻带 `d≤2048`），用 `d cos x = b + r cos θ` 把输入角频率映入
  `θ∈ℝ`；其中 `4n≤4096` 的通带段使用四阶下界 `cos(2πf) ≥ 1 − 2u(1−u/7)²`（`u=(355/113)²f²`，
  由 `sin x ≤ x(1−x²/7)` 与 `π<355/113` 推出），其余通带段与阻带沿用原有有理余弦界。对每个相位预算出 `PreparedPower` 后，`ripple`/`slope`/`q` 的整数谓词各自在向下封闭的
  可行域内求最大可行值：以数值估计为探针指数扩展夹住阈值，再用精确整数谓词二分收敛
  （`maximize_feasible`），从而取得当前表在整数谓词下可证的最紧证书界。
- `up = 1` 且系数关于中心对称的行：相位中心化后的频率响应是实偶函数，DC 连续性给出 `H(ω) > 0`，
  因而复误差 `|H−1|` 等于模误差 `||H|−1|`，直接取 `passband_complex_error_bound = passband_ripple_bound`，
  不再使用 Lipschitz 斜率界（非对称行仍用 `error_bound_num(pass_n, slope)`）。`phases_can_meet_spec`
  的相位剪枝同步识别对称行，把复误差请求并入纹波阈值必要条件而不设置斜率必要条件，避免误杀可验证的短表。
- 行判据使用精确任意精度整数（不依赖 `i128`）镜像 Lean `Fir.Certificate`：
  `pass_ok_g` 检查行长度/和、`power_ok` 通带目标 `h²`（容差 `ripple`）与加权导数目标 `(uh)²`
  （容差 `slope²`）；`stop_ok_g` 检查目标 0 与容差 `q²`。任一行不通过则不颁发证书。
- 完整请求覆盖（`design_verified` / `--require-verified`）：`covers_spec(spec)` 对 `ContinuousCertificate`
  做精确有理比较（通带上界 `≥` 请求、纹波/复误差/阻带幅度 `≤` 请求容差、阻带下界 `≤` 请求）并检查
  请求频带是否包含在证书内。`DesignSpec::design_verified()` 在四档中按抽头从小到大搜索，调用
  `certify_for_spec`：通带向上取整 `n=ceil(passband*S)`、阻带向下取整 `m=floor(stopband*S)`（仍限制
  `1≤n,m<2048`），证书频带为请求频带的超集（而非子集），并用覆盖后的边界估计误差界；整数谓词更严格，
  无档位通过时返回 `DesignError::NoCertifiedDesign`，成功时选择中的 `continuous_certificate` 必满足
  `covers_spec`。`ContinuousCertificate::check_spec(spec)` 返回五项布尔 `SpecCheck`
  （`passband_covered`/`ripple_ok`/`complex_ok`/`stopband_covered`/`stopband_amplitude_ok`，
  提供 `all_ok` 与 `failure_count`；`covers_spec` 等价于 `check_spec(...).all_ok()`）。
  `DesignSpec::diagnose_verified()` 对同一组去重排序候选返回 `VerifiedDiagnosis`
  （含每个 `VerifiedAttempt { quality, half_len, certificate, check }` 与 `accepted` 汇总），
  供 CLI `--explain-verified` 与库调用定位失败原因。`Resampler::verify_spec(&spec) -> Result<SpecVerification, DesignError>`
  对任意已构造实例做同样检查，返回 `SpecVerification { certificate, check }`（`accepted()` 等价于证书存在
  且五项全通过）；规格约分后速率与实例不一致返回 `DesignError::RatioMismatch`，并新增
  `Resampler::work_samples()` 返回系数表+环形历史缓冲占用的 `i32` 样本数。
  `ContinuousCertificate::suggested_tolerances()` 返回 `SuggestedTolerances`（`max_passband_ripple`、
  `max_passband_complex_error`、`max_stopband_gain`，各自由 `Rational::upper_f64` 向上取整为可精确
  通过比较的最小 `f64`）。`DesignSpec::min_verified_half_len()` 返回 `CustomDesignChoice
  { half_len, audit, work_samples, continuous_certificate }`，逐个构造 `1..=MAX_HALF_LEN` 实例调用
  `verify_spec`，返回首个通过者（全局最小，无单调性假设）。扫描前先由
  `cert::phases_can_meet_spec` 从请求容差精确求出所需的 `ripple`/`slope`/`q` 最小整数阈值，逐相位
  检查对应精确整数谓词；任一相位在该阈值不通过即可判定此 `half_len` 不可能满足请求并立即跳过
  （相位级失败剪枝，仅做否定剪枝，不假设 `half_len` 间单调性；通过剪枝者仍走完整证书与
  `check_spec`）。证书生成使用 `i128` 自相关/能量快速路径、`PreparedPower` 相位缓存以及直接小肢乘法
  与融合 `sweep`；结果语义由 1/2、160/147 等严格证书回归测试与 `phases_can_meet_spec` 一致性测试锁定。
  `Rational` 与 `f64` 的比较按 IEEE-754 二进制值展开，不引入浮点舍入。频带量化方向与交叉相乘规格覆盖
  另由主证明工程 `proofs/Yue/CertCover.lean`（23 条，`Yue.CertCover`）建模：`gridCeil`/`gridFloor`
  的上下界、最小/最大性、半采样率端点与单调性，以及 `covers` 五项检查的分解与弱化传递；
  `Rational::upper_f64` 的位解码/`nextUp`/最小覆盖选择由 `proofs/Yue/F64Upper.lean`（26 条，
  `Yue.F64Upper`）建模；`Rational::value()` 的 IEEE-754 RNE 除法规格、`IsRNE` 与
  `upperStep` 最小覆盖端到端链路由 `proofs/Yue/F64Round.lean`（45 条，`Yue.F64Round`）建模
  （真实硬件除法指令与 Rust 位操作实现仍是接口前提）；相位剪枝的阈值与向下封闭抽象由
  `proofs/Yue/CertPrune.lean`（11 条）建模，研究工程 `Fir.Prune.lean`（13 条）已把
  `Fir.Certificate` 的 `powerOK`/`passOKG`/`stopOKG` 具体单调性、向下封闭与布尔分解逐条实例化；
  Rust `phases_can_meet_spec` 自身到 Lean 的逐位实现精化仍未形式化。
  `DesignSpec::design()` 在用网格审计选中档位后，会尝试调用 `verify_spec(self)` 生成覆盖完整请求频带
  且满足请求容差的证书，成功则把该覆盖证书同时填入 `DesignChoice.continuous_certificate` 与
  `audit.continuous_certificate`；失败则保留原 `audit` 的量化子集证书。CLI 仅当证书通过
  `covers_spec(&spec)` 时输出 `status=verified`，否则输出 `status=audited` 并说明证书只覆盖量化子集或未达请求界。
- 证书界：通带纹波 `≤ 1/(2*ripple-1)`、复误差 `≤ ceil((2π f / slope) * 1e9) / 1e9`
  （`err<1`，使用更紧有理上界 `2π < 710/113` 即 `π < 355/113`，由 `slope` 控制）、
  导数 `≤ 1/slope`；阻带幅度 `≤ 1/q`。`ripple`/`slope`/`q` 取可行域最大整数以最小化保守余量。
  `Fir.Certificate` 证明对应通用行/全相位/整表定理
  （`pass_power_general`、`row_pass_general`、`row_stop_general`、`certificate_pass_rows`、
  `certificate_stop_rows`）、余弦覆盖包含引理、四条使用 `π<63/20` 的余弦上下界，以及四阶通带界
  `cos_lower_le_quarter_tight`（`π≤355/113`）与 `up=1` 对称行实响应复误差界
  （`row_symmetric_real`、`symmetric_complex_bound`、`row_pass_symmetric`、`certificate_pass_rows_symmetric`）；
  Rust 测试对 147/160、160/147、1/2、3/2 四组生成证书并与数值审计交叉核对。`Fir.Certificate` 的
  `π<63/20` 引理用于其余余弦覆盖界，四阶通带界使用 `π≤355/113`，与证书误差界使用的 `2π<710/113`
  对应；Rust 到 Lean 的逐位精化仍未形式化，Rust 侧 `Rational::cmp_nonneg_f64` 已修复零对次正规数
  误判为 `Greater` 的 bug，并为 `value`/`upper_f64`/`cmp_nonneg_f64` 补了位级前提说明与宿主边界测试。
