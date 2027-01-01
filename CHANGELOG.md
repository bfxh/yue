# 变更记录

格式遵循 [Keep a Changelog](https://keepachangelog.com/zh-CN/1.1.0/)，版本号遵循 SemVer（0.x 期间 API 可变，数据契约按语义管理）。

## [Unreleased]

### 新增

- `Yue.CertSlope` 斜率误差界分子与 `minimum_slope`/`required_slope` 整数模型（2027-01-01）：新增 `proofs/Yue/CertSlope.lean` 17 条定理——`ceilDiv` 的整除刻画与单调性；`errorBoundNum` 的精确刻画及正 `pass_n` 下 `some` 等价于 `slope ≥ from_err`；`fromPiNum` 的严格不等式刻画、`from_pi ≤ from_err` 与 `minimumSlope` 化简；`errorBoundNum` 对 `slope` 反单调；`slopeOKB` 在 `minimumSlope` 以下为假、向上单调，`requiredSlopeModel_leastOK`/`requiredSlopeRustModel_leastOK` 证明 `required_slope` 的 `[minimum_slope, MAX_GAIN_DEN]` 二分返回 `SlopeOK` 最小阈值。不建模 `f64` 容差转精确有理数、`u64`/`u128` 溢出、`pass_n = 0`、`quantize_*` 舍入、`BigInt` 相位谓词或 Rust 源码逐位抽取。已接入 `proofs/Yue.lean`，主证明工程共 50 个模块、1070 条定理，`lake build` 通过；同步 `README.md`、`docs/proofs/THEOREMS.md` 与 `proofs/README.md`。
- `Yue.CertSearch` 阈值二分搜索整数模型（2027-01-01）：新增 `proofs/Yue/CertSearch.lean` 10 条定理——`searchMinAux`/`searchMin` 以 `mid = lo + (hi - lo) / 2` 复刻 `required_ripple_den`/`required_stop_den` 的二分循环，`searchMinAux_spec`/`searchMin_leastOK` 在向上单调、初值以下全假与上界可行前提下证明返回值为 `LeastOK` 最小阈值；`rippleOKB`/`stopOKB` 布尔判定、零值拒绝、单调性与 `searchMin_ripple_leastOK`/`searchMin_stop_leastOK` 把搜索实例化到 `CertPrune` 的 `RippleOK`/`StopOK`；不建模 `f64` 转精确有理数、`MAX_GAIN_DEN`、`None` 分支或 `required_slope` 误差界分子。已接入 `proofs/Yue.lean`，主证明工程共 49 个模块、1053 条定理，`lake build` 通过；同步 `README.md`、`docs/proofs/THEOREMS.md` 与 `proofs/README.md`。
- `Yue.CertPrune` 对称行合并阈值剪枝定理（2027-01-01）：新增 `SymmetricRow` 与 4 条定理——`least_ripple_max`（纹波与复误差两个请求界的 `RippleOK` 最小阈值合并后等于二者 `Nat.max`）、`no_slope_prune_false_blocks`（无斜率相位谓词 `Q r q` 在合并阈值上为假则排除所有更大参数）、`symmetric_phase_prune_sound`（同时满足纹波/复误差/阻带请求的证书必在合并最小阈值上通过无斜率相位谓词）、`symmetric_row_phase_prune_sound`（对称行入口）；把 `up=1` 对称行“复误差并入纹波阈值且不设斜率必要条件”的剪枝判据形式化为可证剪枝，未抽象 Rust `quantize_*`、阈值二分搜索与相位整数谓词本身。主证明工程共 48 个模块、1043 条定理，`lake build` 通过；同步 `README.md`、`docs/proofs/THEOREMS.md` 与 `proofs/README.md`。
- `Yue.F64Cmp` `cmp_nonneg_f64` 整数位级精化模型（2027-01-01）：新增 `proofs/Yue/F64Cmp.lean` 6 条定理——`compare_mul_pos`、`mul_lt_two_pow`、`checkedMul128_eq_some`、`pow128_le_of_leadingZeros_lt`、`pow128_le_of_shift_ge` 与主定理 `cmpNonnegF64_eq_exact`；在 `Yue.F64Upper.F64Bits` 上逐分支建模零值快路径、次正规数、正常数正指数（含 `checkedMul128` 溢出与移位过大快捷方向）与负指数分支（零分子、移位过大/前导零不足快捷方向），证明在 `u32` 范围分子分母与合法非负有限位模式下整数模型等于精确交叉相乘比较 `compare (num * 2^1074) (b.scaled * den)`；不建模 `f64::to_bits()` 位提取、真实硬件指令或 `phases_can_meet_spec` 完整整数实现。已接入 `proofs/Yue.lean`，主证明工程共 48 个模块、1039 条定理，`lake build` 通过；同步 `README.md`、`docs/proofs/THEOREMS.md`、`proofs/README.md`。
- `yue-resample` 四阶通带覆盖界与 `up=1` 对称行复误差证书（2027-01-01）：`cert.rs::pass_cover` 的 `4n≤4096` 段改用四阶下界 `cos(2πf) ≥ 1−2u(1−u/7)²`（`u=(355/113)²f²`，由 `π<355/113` 与五阶 `sin` 上界推出），其余段与阻带不变；`certify_with_mode` 对 `up=1` 且系数关于中心对称的行直接把复误差界取为纹波界 `1/(2·ripple−1)`（实偶响应 + DC 正性），`phases_can_meet_spec` 同步在对称行把复误差请求并入纹波阈值且不设置斜率必要条件。紧容差 `1/2` 标准规格 `pass=0.18/ripple=0.00034/complex=0.00034/stop=0.35/stop-gain=0.00034` 由 `audited` 变为 `verified`（`passband 0..369/2048 ripple/complex≤1/5157 derivative≤1/179; stopband 1433/4096..1/2 amp≤1/13101`）；基准规格 `min_verified_half_len` 从 22（45 抽头）降到 18（37 抽头），3/2 draft 的 ripple 收紧为 `1/1887`，48k→24k `verified` 行收紧为 `ripple/complex≤1/3051 derivative≤1/174; amp≤1/4813`。新增 `cert.rs` 单测 `pass_cover_quartic_is_sound_and_tighter_than_quadratic`；更新 `lib.rs` 与 `yue-cli/tests/cli.rs` 的证书/剪枝黄金断言。
- 研究工程 `Fir.Prune` 与四阶/对称行 Lean 证明（2027-01-01）：新增 `research/resample-error-bound/Fir/Prune.lean` 13 条公开定理——`gateH_pos`/`gateH_sq`、`mass_nonneg`、`powerOK_den_mono`（`powerOK` 对最终分母向下封闭）、`powerOK_ripple_iff`、`passOKG_eq_tests`/`stopOKG_eq_test`、`passOKG_mono`/`stopOKG_mono`、`passHeadOK_iff`、`passOKG_head`、`stopOKG_imp_powerOK`/`passOKG_imp_powerOK`，并加入 `Fir.lean`；`Fir/Certificate.lean` 新增 5 条公开定理——`row_symmetric_real`（对称行中心化响应为实）、`symmetric_complex_bound`（复误差由纹波界控制）、`row_pass_symmetric`、`certificate_pass_rows_symmetric`、`cos_lower_le_quarter_tight`（四阶通带下界）。研究工程共 250 条公开定理，主证明工程仍为 47 模块 1033 条。
- `Rational::cmp_nonneg_f64` 零值对次正规数修复与位级假设/边界测试（2027-01-01）：修复 `exponent < 0` 分支在 `lhs_num == 0` 且 `shift ≥ 128` 时误走溢出快捷分支返回 `Ordering::Greater` 的真实 bug，现在零有理数对任意正次正规/小数返回 `Ordering::Less`；为 `cmp_nonneg_f64`、`value`、`upper_f64` 补充 binary64 位布局、RNE 硬件除法、`f64::from(u32)` 精确、`to_bits`/`next_up` 与一次 `le_f64` 检查至多上移一格的逐位精化前提说明；新增 `rational_bit_level_boundaries_match_exact_cross_multiplication` 覆盖 `0`、最小次正规、`1/u32::MAX`、`u32::MAX`、精确二进制值与相邻浮点方向。全仓 429 个 `#[test]` / 430 passed（`yue-resample` 42 个单元测试、`yue-cli` 29 个端到端用例）；同步 `README.md`、`docs/proofs/THEOREMS.md`、`docs/specs/RESAMPLE.md`、`docs/results/BENCH.md` 与 `research/resample-error-bound/README.md`。
- `Yue.F64Round` IEEE-754 RNE 除法与 `upper_f64` 端到端最小覆盖模型（2027-01-01）：新增 `proofs/Yue/F64Round.lean` 45 条定理——`u32` 范围有理数经 `floorK`/`normNumerator` 归一化到 53 位有效数，`roundSig` 实现最近舍入并平局取偶，证明 `IsNearest`/`IsTieEven`/`IsRNE`、`rneDivBits` 或其 `nextUp` 必覆盖精确商、严格前驱不覆盖，并由 `upperStep_minimal` 得出 `upperStep num den (rneDivBits num den)` 是最小合法 binary64 覆盖者；模型形式化的是 IEEE-754 RNE 规格而非真实硬件除法指令，`to_bits`/`le_f64` 的 Rust 逐位实现仍是接口前提。
- `Yue.CertPrune` 相位剪枝阈值模型（2027-01-01）：新增 `proofs/Yue/CertPrune.lean` 11 条定理——有理交叉相乘、`RippleOK`/`StopOK` 阈值界向上封闭性、最小阈值 `LeastOK` 不大于任何满足请求的证书参数、最小阈值剪枝失败排除所有更大参数、满足请求的证书参数必过剪枝；把 `phases_can_meet_spec` 的阈值剪枝抽象为向下封闭证书谓词模型（`Fir.Certificate` 具体单调性引理的逐条实例化与 Rust 逐位精化仍未完成）。
- `yue-resample` 默认设计优先附带覆盖证书与 CLI 诚实状态（2027-01-01）：`DesignSpec::design()` 在网格审计命中后调用 `verify_spec(self)`，若严格验证通过且证书覆盖完整请求频带，则同步写入 `DesignChoice.continuous_certificate` 与 `audit.continuous_certificate`，否则保留原量化子集证书；`yue design` 仅当证书 `covers_spec(&spec)` 时输出 `status=verified`，有证书但只覆盖子集/未达请求界时输出 `status=audited` 并说明原因。新增 `design_attaches_covering_certificate_only_when_it_satisfies_spec` 单元测试，更新两处 CLI 黄金断言；主证明工程共 47 个模块、1033 条定理，全仓 427 个 `#[test]` / 428 passed（`yue-resample` 40 个单元测试、`yue-cli` 29 个端到端用例）；同步 `docs/proofs/THEOREMS.md`、`proofs/README.md`、`README.md` 与 `docs/specs/RESAMPLE.md`。
- `yue-resample` 严格连续证书界收紧与最小抽头再降一档（2027-01-01）：复误差界改用更紧的 `2π < 710/113`（`π < 355/113`）和 `1e-9` 网格（`ERROR_SCALE=1_000_000_000`），`minimum_slope` 同步用新常量；`ripple`/`slope`/`q` 改为在向下封闭整数谓词可行域上做最大可行值二分搜索（`maximize_feasible`，启发式探针指数扩展夹阈值），不再停在减半序列的保守参数。1/2 标准规格（含阻带）最小严格可行 `half_len` 从 23 降到 22（45 抽头），证书界收紧为 `ripple≤1/2013 complex≤9593881/500000000 derivative≤1/59 stop amp≤1/7181`；CLI 黄金输出与相关测试同步，新增 `tighter_error_bound_uses_sharp_pi_and_scaled_denominator`、`maximize_feasible_finds_largest_accepted_monotone_parameter`、`required_denominators_match_exact_bound_comparisons` 三个单元测试。
- `yue-resample` 最小可证抽头搜索相位级失败剪枝（2027-01-01）：新增 `cert::phases_can_meet_spec`，从请求纹波/复误差/阻带容差精确求出所需最小 `ripple`/`slope`/`q` 整数阈值，逐相位检查精确整数谓词，任一相位在阈值失败即跳过该 `half_len`；只做必要条件的否定剪枝，通过后仍生成完整证书并 `check_spec`，不对 `half_len` 间做单调性假设。`min_verified_half_len` 接入该剪枝；新增一致性测试 `phase_pruning_is_sound_and_never_rejects_verifiable_half_len`，debug 下 1/2 最小搜索约 0.10 s→0.056 s，48000/44100 无解搜索 release 约 0.47 s。
- `Yue.F64Upper` binary64 位模式与 `Rational::upper_f64` 最小覆盖模型（2027-01-01）：新增 `proofs/Yue/F64Upper.lean` 26 条定理——11 位指数/52 位尾数打包位模式、次正规与正规数 `scaled` 精确解码、`nextUp` 位模式加一与打包单射、`scaled` 严格增大与有限性保持、`Covers` 精确交叉相乘比较、`upperStep` 的覆盖/最小覆盖性（`upperStep_minimal`/`upperStep_is_least_cover`）及 0、最小次正规、1/2 示例；硬件 `f64` 除法 round-to-nearest-even 与 `Rational::value` 的精确关系仍是未形式化的接口前提。主证明工程共 45 个模块、977 条定理；`rational_upper_f64_rounds_up_and_suggested_tolerances_verify` 增加 2000 组确定性随机有理数的前驱不覆盖位级最小性检查；同步 `docs/proofs/THEOREMS.md`、`proofs/README.md`、`README.md`、`docs/specs/RESAMPLE.md` 与 `docs/results/BENCH.md`。全仓 426 个 `#[test]` / 427 passed（`yue-resample` 39 个单元测试、`yue-cli` 29 个端到端用例）。
- `yue-resample` 任意自定义抽头最小可行搜索与 `yue design --min-half-len`（2027-01-01）：新增 `DesignSpec::min_verified_half_len() -> Result<CustomDesignChoice, DesignError>`，逐个构造 `half_len=1..=128` 实例并调用 `verify_spec`，返回首个严格通过者（`CustomDesignChoice { half_len, audit, work_samples, continuous_certificate }`），无可行抽头返回新增 `DesignError::NoCertifiedCustomDesign`；`--half-len` 严格失败也改用该错误文案。`yue design` 新增 `--min-half-len`（与 `--half-len` 互斥；可与 `--explain-verified`/`--suggest-verified`/`--require-verified` 组合），重构 `DesignArgs` 参数结构与自定义输出格式化。新增 1 个 `yue-resample` 单元测试（边界最小性、工作集、无解与非法参数）和 1 个 `yue-cli` 端到端测试（最小 `half_len=23`、少一抽头失败、冲突参数与无解情形）。
- `yue-resample` 严格连续证书生成性能优化与基准（2027-01-01）：`cert.rs` 自相关与能量改用 `i128` 快速路径（输入上界保证不溢出；`BigInt::from_i128` 修复低位零 limb 保留）、`PreparedPower` 缓存每相位长除递推结果跨纹波/斜率/阻带重试复用、`BigInt::mul_i64` 直接单肢乘、`sweep` 直接按 `adjacent` 展开避免临时 `Vec<BigInt>`；新增多相 160/147 严格证书紧界回归测试，全部已有 1/2/147/160/160/147/3/2 证书语义测试保持通过。debug 下 147/160 `half_len=32` 约 7.2 s→2.2 s、48000/44100 严格设计约 98 s→17.2 s，release 分别约 0.39 s 与 2.4 s；同步 `docs/results/BENCH.md`。
- `Yue.CertSuggest` 证书建议容差的二进向上取整 Lean 模型（2027-01-01）：新增 `proofs/Yue/CertSuggest.lean` 20 条定理——`upDiv` 向上整除的覆盖与最小性、`dyadicCeil` 在 `1/2^exp` 网格上的覆盖/最小性/零/整数/单调性、`1/3→2/4` 等具体例子，以及 `SuggestBounds`/`SuggestedDyadic` 的纹波、复误差、阻带建议覆盖与最小性汇总；不建模 IEEE-754 位级舍入或 Rust 逐位精化。已接入 `proofs/Yue.lean`，主证明工程共 44 个模块、951 条定理；同步 `docs/proofs/THEOREMS.md`、`proofs/README.md` 与 `README.md`。全仓 422 个 `#[test]` / 423 passed（`yue-resample` 35 个单元测试、`yue-cli` 29 个端到端用例）；同步 `docs/specs/RESAMPLE.md` 与 `README.md`。
- `yue-resample` 证书建议容差与 `yue design --suggest-verified`（2027-01-01）：新增 `Rational::upper_f64()`（返回不小于精确有理值的最小 `f64`，用精确 `le_f64` 核对舍入方向并在结果偏小时上移一个相邻浮点值）与 `SuggestedTolerances { max_passband_ripple, max_passband_complex_error, max_stopband_gain }`，`ContinuousCertificate::suggested_tolerances()` 把证书有理界转换为可直接作为容差且保证精确检查通过的 `f64`。`yue design` 新增 `--suggest-verified`，在标准错误输出每个候选证书的最紧容差建议（`suggest quality=... half_len=... pass=... ripple=... complex=... [stop=... stop_gain=...]`，无证书时 `certificate=none`；`--half-len` 下输出 `quality=custom` 单条），与 `--require-verified`/`--explain-verified` 可组合。新增 1 个 `yue-resample` 单元测试（`upper_f64` 上下相邻值、精确值与建议容差回填严格通过、无阻带建议）和 1 个 `yue-cli` 端到端测试（提取 standard 建议值回填后 `--require-verified` 成功、custom 建议输出）（全仓 419 个 `#[test]` / 420 passed，`yue-resample` 33 个单元测试，`yue-cli` 28 个端到端用例）；同步 `docs/specs/RESAMPLE.md`、`README.md`。
- `yue-resample` 任意自定义重采样器严格验证与 `yue design --half-len`（2027-01-01）：新增 `Resampler::verify_spec(&DesignSpec) -> Result<SpecVerification, DesignError>`（返回 `SpecVerification { certificate, check }` 及 `accepted()`，调用 `cert::certify_for_spec` 覆盖完整请求频带并与实例速率按约分后比较，不匹配返回新增 `DesignError::RatioMismatch`）与 `Resampler::work_samples()`（系数表加环形历史缓冲占用的 `i32` 样本数）；`design_verified`/`diagnose_verified` 复用该路径。`yue design` 新增 `--half-len N`（`1..=128`），对任意自定义抽头数输出 `quality=custom` 的审计结果，证书不满足请求时默认 `status=audited`、`--require-verified` 失败、`--explain-verified` 输出单条 `quality=custom` 诊断。新增 1 个 `yue-resample` 单元测试（自定义实例、短抽头失败、极紧容差、约分速率等价与不匹配、校验优先级、`work_samples`）和 1 个 `yue-cli` 端到端测试（全仓 417 个 `#[test]` / 418 passed，`yue-resample` 32 个单元测试，`yue-cli` 27 个端到端用例）；同步 `docs/specs/RESAMPLE.md`、`README.md`。
- `Yue.CertCover` 严格连续证书频带量化与规格覆盖 Lean 模型（2027-01-01）：新增 `proofs/Yue/CertCover.lean` 23 条定理——`bandScale=4096`/`bandHalf=2048` 网格上 `gridCeil` 向上、`gridFloor` 向下量化的上下界与最小/最大性、半采样率端点界、两量化器单调性与 `gridFloor ≤ gridCeil`，精确有理交叉相乘 `ratLe` 的自反/传递，`CertBoundsModel`/`CoverReq` 五项检查（通带、纹波、复误差、阻带、阻带幅度）分解与弱化传递，以及与 Rust 测试一致的 `18/100 → 738/4096`、`35/100 → 1433/4096`、`369/4096`、`1/2` 具体计算；不建模浮点转网格位模式、整表整数证书谓词或 Rust 逐位精化。已接入 `proofs/Yue.lean`，主证明工程共 43 个模块、931 条定理；同步 `docs/proofs/THEOREMS.md`、`proofs/README.md`、`docs/specs/RESAMPLE.md` 与 `README.md`。
- `yue-resample` 严格证书逐项诊断与 `yue design --explain-verified`（2027-01-01）：新增 `SpecCheck`（`passband_covered`/`ripple_ok`/`complex_ok`/`stopband_covered`/`stopband_amplitude_ok`、`all_ok`、`failure_count`）与 `ContinuousCertificate::check_spec`；新增 `DesignSpec::diagnose_verified()` 返回 `VerifiedDiagnosis` 与每个标准档位的 `VerifiedAttempt { quality, half_len, certificate, check }`，用于区分“无法生成证书”和“某一项界/频带未达请求”；`yue design` 新增 `--explain-verified` 在标准错误输出逐档位诊断（可与 `--require-verified` 同用），并重构 `DesignSpec` 的参数校验与候选枚举复用。新增 1 个 CLI 端到端测试并扩展严格证书单元测试（全仓 415 个 `#[test]` / 416 passed，`yue-cli` 26 个端到端用例）；同步 `docs/specs/RESAMPLE.md` 与 `README.md`。
- `yue-resample` 完整请求频带的精确连续证书与 `design_verified` / `--require-verified`（2027-01-01）：`ContinuousCertificate::covers_spec` 按 IEEE-754 二进制精确有理比较检查证书是否覆盖请求通带/阻带并满足纹波、复误差与阻带幅度容差；`cert::certify_for_spec` 将通带向上、阻带向下量化到 `1/4096` 生成请求频带的超集证书（现有 `continuous_certificate` 仍为向下/向上量化的子集语义，不变）；新增 `DesignSpec::design_verified()` 在标准四档中按抽头从小到大搜索同时满足连续证书与完整规格的档位，失败返回 `DesignError::NoCertifiedDesign`。`yue design` 新增 `--require-verified` 开关（默认 `design()` 行为与输出不变）。新增 `yue-resample` 严格覆盖/边界/无证书回归测试与 1 个 CLI 端到端测试（全仓 414 个 `#[test]` / 415 passed，`yue-resample` 31 个单元测试）；同步 `docs/specs/RESAMPLE.md` 与 `README.md`。

### 修复

- `Rational::cmp_nonneg_f64` 在 `exponent < 0` 分支对零分子直接返回 `Ordering::Less`，修复 `0` 与次正规数比较误判为更大的问题；其余分支不变。

### 变更

- 异速率边默认重采样模式切换为 `PolyphaseFir`（2027-01-01，ADR-0003 accepted）：`compile_exec` / `Executor::prepare` 现在默认对每条异速率边使用流式多相 FIR，因果前瞻 `half` 换算为 `delayDst = ceil(half*up/down)` 计入到达时刻与 PDC；同速率图无额外延迟且逐样本不变。`ResampleMode::ZeroOrderHold` 保留为显式选项（`compile_exec_with_resampling(..., ZeroOrderHold)` / `Executor::prepare_with_resampling(..., ZeroOrderHold)`）。输出值与 `total_latency_base` 相对旧默认改变（如 `1/1→2/1` 与 `2/1→1/1` 各 16、`147/160→1/1` 18、`1/1→147/160` 33 个 48 kHz 基准样本），CHANGELOG 明示；新增 `default_edge_mode_is_polyphase_fir_and_zoh_stays_explicit` 回归测试，6 个依赖默认 ZOH 的多速率旧用例改为显式 `ZeroOrderHold`（`yue-graph` 78 个测试，全仓 412 个 `#[test]` / 413 passed）；同步 `docs/specs/GRAPH.md`、`docs/specs/RESAMPLE.md`、`docs/positioning/SCOPE.md`、`docs/results/NEGATIVE.md`、`docs/results/RESAMPLE-EDGE-EVAL.md`、`docs/governance/adr/0003-edge-resample-default-mode.md` 与 `README.md`。

### 工具链

- MSRV 抬到 Rust 1.101（当前 stable）；MSRV 作业同步为 1.101.0。
- proofs/ 的 Lean 工具链从 v4.36.0 升到 v4.37.1（proofs/lean-toolchain、CI job 名同步），lake build 通过。
- 修掉 clippy 1.101 的新 lint：定长 chunks_exact 改 s_chunks，
umer % denom != 0 改 !numer.is_multiple_of(denom)；行为不变。


### 新增

- `yue-graph` 平方（Square）整形节点与 Lean 模型（2026-12-30）：新增 `Op::Square` 与 `ExecNode::square`。节点是单输入 Q1.30 平方（waveshaper），输入必须恰好一路（否则 `BadArity`），零固有延迟（声明的 `latency` 由节点延迟线实现）、无每节点状态、热路径零堆分配；每个节点样本计算 `y[n] = sat((x[n] * x[n] + HALF) >> 30)`（`x` 在 `[-ONE, ONE]` 时平方不超过 `ONE²`，加 `HALF` 后连 `i64` 都不溢出，四舍五入右移 30 后削波到 `[-ONE, ONE]`）；输出恒非负且在 `[0, ONE]` 内，关于 0 对称，`0 → 0`、`±ONE → ONE`、`HALF → ONE/4`，非负区间单调不降。新增 4 个 `yue-graph` 单元测试（单输入 arity 校验、探针值与对称/非负/单调语义、16 组随机输入对独立参考实现逐样本对拍且输出在 `[0, ONE]`、跨空块分块/`with_latency(2)` 延迟线/多相 FIR 边后接 `Square`）、`yue-conformance` 30 组含 `Square` 节点的随机混合多速率 DAG（ZOH/PolyphaseFir）分块一致性测试，并扩展 graph fuzz、确定性 graph 冒烟与 `square_shaper` 语料种子（10 组共 70 个）。新增 Lean `proofs/Yue/GraphSquare.lean` 23 条定理（`squareStep`/`squareRun` 的平方非负、平方加偏移非负与 `i64` 安全、输出 `[0, ONE]`/`i32` 界、关于 0 对称、`0`/`±ONE`/`HALF` 精确结果，以及输出个数保持、任意输出有界且非负、分块拼接、输入流取负不变与全零流保持，主证明工程共 42 个模块、908 条定理）；同步 `docs/specs/GRAPH.md`、`docs/proofs/THEOREMS.md`、`docs/results/NEGATIVE.md`、`proofs/README.md` 与 `README.md`。
- `yue-graph` 取小/取大（Min/Max）选择节点与 Lean 模型（2026-12-30）：新增 `Op::Min`、`Op::Max` 与 `ExecNode::min`/`ExecNode::max`。节点是双输入 Q1.30 选择器，输入必须恰好 2 路（否则 `BadArity`），零固有延迟（声明的 `latency` 由节点延迟线实现）、无每节点状态、热路径零堆分配；每个节点样本计算 `y[n] = min(a[n], b[n])` / `y[n] = max(a[n], b[n])`（两路输入按各自输入边到达并补齐），两路输入在 `[-ONE, ONE]` 时输出也在 `[-ONE, ONE]` 与 `i32` 范围内；交换两输入结果不变、幂等、结合律、吸收律 `min(a, max(a, b)) = a`/`max(a, min(a, b)) = a`，值域内 `min(x, ONE) = x`、`min(x, -ONE) = -ONE`、`max(x, -ONE) = x`、`max(x, ONE) = ONE`。新增 4 个 `yue-graph` 单元测试（双输入 arity 校验与 `pad`/延迟校验、探针值与格语义、16 组随机输入对独立参考实现逐样本对拍且输出有界、跨空块分块/`with_latency(2)` 延迟线/两路异速率输入含多相 FIR 边后接 `Min`/`Max`）、`yue-conformance` 30 组含 `Min`/`Max` 节点的随机混合多速率 DAG（ZOH/PolyphaseFir）分块一致性测试，并扩展 graph fuzz、确定性 graph 冒烟与 `min_pair`、`max_pair` 语料种子（10 组共 69 个）。新增 Lean `proofs/Yue/GraphMinMax.lean` 42 条定理（`minVal`/`maxVal`/`minRun`/`maxRun` 的交换律、幂等、结合律、左右界与条件式选择、吸收律、与 `ONE`/`-ONE` 化简、两输入有界时输出 `[-ONE, ONE]`/`i32` 界，以及等长配对输出个数保持、任意输出有界与等长前缀逐块拼接，主证明工程共 41 个模块、885 条定理）；同步 `docs/specs/GRAPH.md`、`docs/proofs/THEOREMS.md`、`docs/results/NEGATIVE.md`、`proofs/README.md` 与 `README.md`。
- `yue-graph` 内部常量源（Const）节点与 Lean 模型（2026-12-30）：新增 `Op::Const(i32)`、`ExecNode::constant` 与 `ConstOutOfRange`。节点是零输入内部常量源，`value` 是 Q1.30 常量值，必须在 `[-ONE, ONE]`（越界返回 `ConstOutOfRange`），带输入返回 `BadArity`；每个节点样本输出 `value`，不占用外部 `sources` 缓冲槽位（`source_nodes` 只列 `Source` 节点）；零固有延迟（声明的 `latency` 由节点延迟线实现，延迟期间输出 0）、无状态、热路径零堆分配。新增 4 个 `yue-graph` 单元测试（零输入 arity/常量值范围校验、无外部 `sources` 时跨空块输出恒定常量与作为 `Mix` 输入与外部源饱和相加且源槽位只计 `Source`、16 组随机常量值对拍且输出有界、跨空块分块/`with_latency` 延迟线前导 0/多相 FIR 边后接 `Gain` 整块逐块一致）、`yue-conformance` 30 组含 `Const` 节点（部分图无外部 `Source`）的随机混合多速率 DAG（ZOH/PolyphaseFir）分块一致性测试，并扩展 graph fuzz、确定性 graph 冒烟与 `const_dc` 语料种子（10 组共 67 个）。新增 Lean `proofs/Yue/GraphConst.lean` 14 条定理（`constRun` 输出长度保持、所有输出等于 `c`、`|c| ≤ ONE` 时输出 `[-ONE, ONE]`/`i32` 界、空流/单步展开、等于 `n` 个 `c` 重复、非空、逐块拼接 `constRun_append`、`c = 0`/`ONE`/`-ONE` 特例、映射 `f` 得到 `f c` 常值流与长度 1 为 `[c]`，主证明工程共 40 个模块、843 条定理）；同步 `docs/specs/GRAPH.md`、`docs/proofs/THEOREMS.md`、`docs/results/NEGATIVE.md`、`proofs/README.md` 与 `README.md`。
- `yue-graph` 直流偏置（Bias）节点与 Lean 整数模型（2026-12-30）：新增 `Op::Bias(i32)`、`ExecNode::bias` 与 `BiasOutOfRange`。节点是单输入直流偏置（bias / DC offset），`bias` 是 Q1.30 偏置值，必须在 `[-ONE, ONE]`（越界返回 `BiasOutOfRange`），非单输入返回 `BadArity`；每个节点样本计算 `y[n] = sat(x[n] + bias)`（和落在 `[-2·ONE, 2·ONE]`，用 `i64` 计算后削波到 `[-ONE, ONE]`）。`bias = 0` 在值域内恒等、零输入输出 `bias`、`bias = ONE` 把非负输入推满幅、`bias = -ONE` 把非正输入推负满幅、满幅端点有精确结果；偏置与样本可交换、对样本与偏置分别单调不降；零固有延迟（声明的 `latency` 由节点延迟线实现）、无每节点状态、热路径零堆分配。新增 4 个 `yue-graph` 单元测试（单输入 arity/偏置值范围校验、`bias = 0` 恒等/`bias = ONE/4` 平移/`bias = ±ONE` 饱和/单调与同时取负对称、16 组随机偏置与输入对独立参考实现逐样本对拍且输出在 `[-ONE, ONE]`、跨空块分块/延迟线/多相 FIR 边后接 `Bias`）、`yue-conformance` 30 组含 `Bias` 节点的随机混合多速率 DAG（ZOH/PolyphaseFir）分块一致性测试，并扩展 graph fuzz、确定性 graph 冒烟与 `bias_offset` 语料种子（10 组共 66 个）。新增 Lean `proofs/Yue/GraphBias.lean` 25 条定理（`biasAdd`/`biasRun` 的 `[-ONE, ONE]` 与 `i32` 界、`bias = 0` 值域内恒等、零输入输出偏置、和不越界时等于 `x + bias`、上下满幅饱和、满幅端点精确结果、偏置与样本可交换、削波与偏置对样本/偏置单调不降、`bias = ONE` 对非负输入饱和与 `bias = -ONE` 对非正输入饱和，以及 `biasRun` 输出个数保持、任意输出有界、`biasRun_append` 分块拼接、`bias = 0` 恒等、零输入流输出全 `b` 与常值流常值化，主证明工程共 39 个模块、829 条定理）；同步 `docs/specs/GRAPH.md`、`docs/proofs/THEOREMS.md`、`docs/results/NEGATIVE.md`、`proofs/README.md` 与 `README.md`。
- `yue-graph` 全波整流（Abs）节点与 Lean 整数模型（2026-12-30）：新增 `Op::Abs` 与 `ExecNode::abs`。节点是单输入全波整流，非单输入返回 `BadArity`；每个节点样本计算 `y[n] = |x[n]|`（`x < 0` 取 `-x`，否则直通）。输入在 `[-ONE, ONE]` 时输出恒非负且在 `[0, ONE]` 内（`-x` 不会在 `i32` 上溢出），关于 0 对称、幂等、非负输入直通；零固有延迟（声明的 `latency` 由节点延迟线实现）、无每节点状态、热路径零堆分配。新增 4 个 `yue-graph` 单元测试（单输入 arity 校验、探针值与对称/幂等/非负语义、16 组随机输入对独立参考实现逐样本对拍且输出在 `[0, ONE]`、跨空块分块/延迟线/多相 FIR 边后接 `Abs`）、`yue-conformance` 30 组含 `Abs` 节点的随机混合多速率 DAG（ZOH/PolyphaseFir）分块一致性测试，并扩展 graph fuzz、确定性 graph 冒烟与 `abs_rectify` 语料种子（10 组共 65 个）。新增 Lean `proofs/Yue/GraphAbs.lean` 23 条定理（`absVal`/`absRun` 的输出非负、值域内输出 `[0, ONE]` 与 `i32` 界、零输入保持、非负/非正语义、对称、幂等、`x ≤ |x|` 与 `-x ≤ |x|`、非负区间单调，以及 `absRun` 输出个数保持、输出全非负、任意输出有界、`absRun_append` 分块拼接、幂等、对称输入流输出相同、零输入流保持、非负输入流恒等与常值流常值化，主证明工程共 38 个模块、804 条定理）；同步 `docs/specs/GRAPH.md`、`docs/proofs/THEOREMS.md`、`docs/results/NEGATIVE.md`、`proofs/README.md` 与 `README.md`。
- `yue-graph` 硬限幅（Clamp）节点与 Lean 整数模型（2026-12-30）：新增 `Op::Clamp(i32)`、`ExecNode::clamp` 与 `ClampLimitOutOfRange`。节点是单输入硬限幅（clamp / hard clip），`limit` 是 Q1.30 限幅值，必须在 `[0, ONE]`（越界返回 `ClampLimitOutOfRange`），非单输入返回 `BadArity`；每个节点样本计算 `y[n] = clamp(x[n], -limit, limit)`（`x > limit` 取 `limit`，`x < -limit` 取 `-limit`，否则直通）。`0 ≤ limit` 时输出对任意输入恒在 `[-limit, limit]`，`limit = ONE` 在值域内恒等直通（对任意输入等于 `clip(x)`），`limit = 0` 恒为静音；幂等、关于 0 对称、关于输入单调不降；零固有延迟（声明的 `latency` 由节点延迟线实现）、无每节点状态、热路径零堆分配。新增 4 个 `yue-graph` 单元测试（arity/限幅值范围校验、`limit = ONE` 恒等/`limit = 0` 静音/`limit = ONE/2` 削波边界与内部直通/对称与幂等、16 组随机限幅值与输入对独立参考实现逐样本对拍且输出在 `[-limit, limit]`、跨空块分块/延迟线/多相 FIR 边后接 `Clamp`）、`yue-conformance` 30 组含 `Clamp` 节点的随机混合多速率 DAG（ZOH/PolyphaseFir）分块一致性测试，并扩展 graph fuzz、确定性 graph 冒烟与 `clamp_limit` 语料种子（10 组共 64 个）。新增 Lean `proofs/Yue/GraphClamp.lean` 26 条定理（`clampLimit`/`clampRun` 的 `[-limit, limit]` 界、`limit ≤ ONE` 时 `[-ONE, ONE]` 与 `i32` 界、`|x| ≤ limit` 直通、上限/下限语义、零输入保持、`limit = 0` 恒静音、`limit = ONE` 退化为 `clip` 且值域内恒等、幂等、对称、单调、非负/非正保持，以及 `clampRun` 输出个数保持、任意输出有界、`clampRun_append` 分块拼接、幂等、`limit = ONE` 恒等、`limit = 0` 全零、零输入保持与全 ≥ `limit`/全 ≤ `-limit` 流常值化，主证明工程共 37 个模块、781 条定理）；同步 `docs/specs/GRAPH.md`、`docs/proofs/THEOREMS.md`、`docs/results/NEGATIVE.md`、`proofs/README.md` 与 `README.md`。
- `yue-graph` 隔直高通（DcBlock）节点与 Lean 流式模型（2026-12-30）：新增 `Op::DcBlock(i32)`、`ExecNode::dcblock` 与 `DcBlockCoefOutOfRange`。节点是单输入隔直高通（DC blocker），`r` 为 Q1.30 反馈系数，必须在 `[0, ONE]`（越界返回 `DcBlockCoefOutOfRange`），非单输入返回 `BadArity`；差分方程 `y[n] = sat(((x[n] - x[n-1]) * ONE + r * y[n-1] + HALF) >> 30)`（`HALF = 2^29`，初值 `x[-1] = y[-1] = 0`），每步输出削波到 `[-ONE, ONE]` 并作为新 `y` 状态、当前输入作为新 `x1` 状态；`(x - x1) * ONE` 界 `2·ONE²`、加 `r * y1`（界 `ONE²`）后总界 `3·ONE²`，加 `HALF` 后远小于 `i64` 上界；`r = ONE` 且 `y1 = x1` 时在值域内恒等直通、`r = 0` 是饱和一阶差分（常值输入首样本直通后归零）、零初态首样本直通为 `clip(x)`；零固有延迟（声明的 `latency` 由节点延迟线实现）、每节点 2 个 `i32` 状态 `(x1, y1)`、热路径零堆分配。新增 4 个 `yue-graph` 单元测试（arity/系数范围校验、`r = ONE` 恒等/`r = 0` 单位脉冲与常值归零/`r = ONE/2` 常值指数衰减、16 组随机系数与输入对独立参考实现逐样本对拍且输出有界、跨空块分块/延迟线/多相 FIR 边后接 `DcBlock`）、`yue-conformance` 30 组含 `DcBlock` 节点的随机混合多速率 DAG（ZOH/PolyphaseFir）分块一致性测试，并扩展 graph fuzz、确定性 graph 冒烟与 `dcblock_remove` 语料种子（10 组共 63 个）。新增 Lean `proofs/Yue/GraphDcBlock.lean` 26 条定理（`dcStep`/`dcRaw`/`dcPush`/`dcRun` 的累加器界 `3·ONE²`、加 `HALF` 的 `i64` 安全、输出 `[-ONE, ONE]` 与 `i32` 界、零初态首样本直通、`r = ONE` 且 `y1 = x1` 的恒等与零初态整条流恒等、`r = 0` 饱和一阶差分、零输入静音、输出个数保持、任意输出有界、合法初态下最终状态有界、`dcRun_append` 分块拼接、`r = 0` 常值输入首样本直通后归零并进入稳态 `(c, 0)`，主证明工程共 36 个模块、755 条定理）；同步 `docs/specs/GRAPH.md`、`docs/proofs/THEOREMS.md`、`docs/results/NEGATIVE.md`、`proofs/README.md` 与 `README.md`。
- `yue-graph` 压摆率限制（Slew）节点与 Lean 流式模型（2026-12-30）：新增 `Op::Slew(i64)`、`ExecNode::slew`、`MAX_SLEW_STEP` 与 `SlewStepOutOfRange`。节点是单输入压摆率限制，`step` 是每样本最大变化量（Q1.30 差值）必须在 `[0, 2·ONE]`（越界返回 `SlewStepOutOfRange`），非单输入返回 `BadArity`；设上一输出 `y`、输入 `x`：`x - y > step` 时 `y' = y + step`，`x - y < -step` 时 `y' = y - step`，否则 `y' = x`，结果削波到 `[-ONE, ONE]`（值域内且 `step ≥ 0` 时分支值介于 `y` 与 `x` 之间）；中间差值用 `i64`（`x - y` 可达 `2·ONE = 2^31`，超出 `i32`）；`step = 0` 保持上一输出（零初态静音）、`step = 2·ONE` 在值域内恒等直通、`x = y` 是不动点；零固有延迟（声明的 `latency` 由节点延迟线实现）、每节点 1 个 `i32` 状态、热路径零堆分配。新增 4 个 `yue-graph` 单元测试（arity/步长范围校验、`step = 0` 保持/`MAX_SLEW_STEP` 恒等/`ONE/4` 四步斜坡、16 组随机步长与输入对独立参考实现逐样本对拍且输出有界并核对每步变化量 ≤ `step`、跨空块分块/延迟线/多相 FIR 边后接 `Slew`）、`yue-conformance` 30 组含 `Slew` 节点的随机混合多速率 DAG（ZOH/PolyphaseFir）分块一致性测试，并扩展 graph fuzz、确定性 graph 冒烟与 `slew_declick` 语料种子（10 组共 62 个）。新增 Lean `proofs/Yue/GraphSlew.lean` 23 条定理（`slewStep`/`slewRaw`/`slewPush`/`slewRun` 的分支值界、输出 `[-ONE, ONE]` 与 `i32` 界、`step = 0` 保持、`step ≥ 2·ONE` 恒等、不动点、静音、单步变化量界、输出介于两端、输出个数保持、任意输出有界、最终状态有界、`slewRun_append` 分块拼接、`step = 0` 常值流、恒等流与零输入/常值流不动点，主证明工程共 35 个模块、729 条定理）；同步 `docs/specs/GRAPH.md`、`docs/proofs/THEOREMS.md`、`docs/results/NEGATIVE.md`、`proofs/README.md` 与 `README.md`。
- `yue-graph` 乘法（VCA / 环形调制）节点与 Lean 整数配对模型（2026-12-30）：新增 `Op::Mul` 与 `ExecNode::mul`。节点是双输入 Q31 乘法，输入必须恰好 2 路（否则 `BadArity`），每个节点样本计算 `y[n] = sat((a[n] * b[n] + HALF) >> 30)`（`HALF = 2^29`；`a`/`b` 在 `[-ONE, ONE]` 时乘积绝对值不超过 `ONE²`，加 `HALF` 后连 `i64` 都不溢出，四舍五入右移 30 后削波到 `[-ONE, ONE]`），零固有延迟（声明的 `latency` 由节点延迟线实现）、无每节点状态、热路径零堆分配；交换两输入结果不变、乘 `ONE` 在值域内恒等、乘 `0` 归零。新增 4 个 `yue-graph` 单元测试（arity 校验与错误变体、边界值与接线对称、16 组随机输入对独立参考实现逐样本对拍且输出有界、跨空块分块/延迟线/两路异速率输入含多相 FIR 边后接 `Mul`）、`yue-conformance` 30 组含 `Mul` 节点的随机混合多速率 DAG（ZOH/PolyphaseFir）分块一致性测试，并扩展 graph fuzz、确定性 graph 冒烟与 `mul_vca` 语料种子（10 组共 61 个）。新增 Lean `proofs/Yue/GraphMul.lean` 25 条定理（`mulStep`/`mulRun` 的乘积 `ONE²` 界、加 `HALF` 的 `i64` 安全、输出 `[-ONE, ONE]` 与 `i32` 界、交换律、乘 `ONE` 恒等、乘 `0` 归零、两边取负不变、四个边界值、等长配对输出个数保持与任意输出有界、`mulRun_append` 分块拼接、`mulRun_comm` 与全 `ONE`/全 `0` 流化简，主证明工程共 34 个模块、706 条定理）；同步 `docs/specs/GRAPH.md`、`docs/proofs/THEOREMS.md`、`docs/results/NEGATIVE.md`、`proofs/README.md` 与 `README.md`。
- 异速率边默认模式评估与回调基准 `--zoh` 对比（2026-12-30）：新增 `crates/yue-conformance/tests/graph_edge_resample_eval.rs` 4 个测试（2× 上采样镜像 ZOH −16.0 dB vs FIR −93.8 dB；2× 下采样带外音折返 ZOH −0.0 dB vs FIR 到测量噪声底；`1/1→2/1`/`2/1→1/1`/`147/160→1/1`/`1/1→147/160` 的 `total_latency_base`：ZOH 0、FIR 16/16/18/33；同速率图两种模式逐样本一致）。`yue-callback-bench` 新增 `--zoh` 开关与 JSON `mode` 字段（同一张图 `polyphase_fir` p50 ≈ 7.8 µs / p99 ≈ 14.8 µs vs `zero_order_hold` p50 ≈ 3.3 µs / p99 ≈ 5.5 µs，均 `deadline_misses = 0`），`scripts/check_callback_bench.py` 校验 `mode`。新增 `docs/results/RESAMPLE-EDGE-EVAL.md` 与 `docs/governance/adr/0003-edge-resample-default-mode.md`（状态 `proposed`：建议下一次 minor 将默认边模式切到 `PolyphaseFir`，本次不改默认行为）；同步 `docs/results/BENCH.md`、`docs/specs/GRAPH.md` 与 `README.md`。
- 回调节拍基准 `yue-callback-bench`（2026-12-30）：新增 `yue-cli --bin yue-callback-bench`，把 `yue-graph` 执行器当作 48 kHz 音频回调逐块调用（64 帧 ≈ 1.333 ms 块周期；5 轮独立 `prepare_with_resampling(..., PolyphaseFir)` × 7,500 次 `process_block` = 37,500 次回调，合 50 秒音频），记录每次调用耗时并输出 JSON：`master_rate`/`block`/`callbacks`/`deadline_us`/`compute_ms`/`p50_us`/`p90_us`/`p99_us`/`max_us`/`deadline_misses`/`sink`。被测图含 48 kHz 与 44.1 kHz 两路源（后者经 147/160 多相 FIR 边重采样）、`OnePole`、`Gain`、`Biquad`、3 抽头 `Fir` 与 4 路 `Mix`（主节点）；本机参考 p50 ≈ 7.8 µs、p90 ≈ 10.0 µs、p99 ≈ 15.2 µs、max ≈ 101 µs、错失 0。新增 `scripts/check_callback_bench.py` 校验字段完整性/百分位单调/宽松上限，CI `bench` 任务运行并上传 `callback-bench.json` 制品；新增 2 个 bin 内单测（最近邻秩百分位、图有效性与确定性、截止期数值）。明确边界：软件节拍基准，非真实音频设备/实时内核测量、非分配器计数、非证明（见 `docs/results/BENCH.md`、`docs/results/NEGATIVE.md`）。
- `yue-graph` 单极点低通（OnePole）滤波节点与 Lean 流式模型（2026-12-30）：新增 `Op::OnePole(i32)`、`ExecNode::onepole` 与 `OnePoleCoefOutOfRange`。节点是单输入一阶 IIR 指数平滑，Q1.30 平滑系数 `k` 必须在 `[0, ONE]`（越界返回 `OnePoleCoefOutOfRange`，非单输入返回 `BadArity`）；差分方程 `y[n] = sat((k*x[n] + (ONE - k)*y[n-1] + HALF) >> 30)`（`HALF = 2^29`，初值 `y[-1] = 0`），两个权重非负且和为 `ONE`，合法输入下累加器绝对值不超过 `ONE²`（加 `HALF` 后连 `i64` 都不溢出），四舍五入右移 30 后削波到 `[-ONE, ONE]` 再转 `i32`，因此任意合法系数下输出与状态始终有界；`k = ONE` 为恒等直通、`k = 0` 保持上一输出（零初态保持静音）、`x = y` 是不动点；零固有延迟，声明的 `latency` 由节点延迟线实现，热路径零堆分配、每节点仅固定 1 个 `i32` 状态。新增 4 个 `yue-graph` 单元测试（校验/错误变体与边界、恒等/保持/脉冲响应、16 组随机系数与输入对独立参考实现逐样本对拍且输出有界、跨空块分块/延迟线/多相 FIR 边后接 OnePole）、`yue-conformance` 30 组含 `OnePole` 的随机混合多速率 DAG（ZOH/PolyphaseFir）分块一致性测试，并扩展 graph fuzz、确定性 graph 冒烟与 `onepole_smooth` 语料种子（10 组共 60 个）。新增 Lean `proofs/Yue/GraphOnePole.lean` 24 条定理（`onePoleStep`/`onePolePush`/`onePoleRun` 的凸组合累加器 `ONE²` 界、加 `HALF` 的 `i64` 安全、削波输出/状态 `i32` 与 `[-ONE, ONE]` 界、`k = ONE` 恒等、`k = 0` 保持、`x = y` 不动点、零输入静音、常值流不动点与 `onePoleRun_append` 分块拼接，主证明工程共 33 个模块、681 条定理）；同步 `docs/specs/GRAPH.md`、`docs/proofs/THEOREMS.md`、`docs/results/NEGATIVE.md`、`proofs/README.md` 与 `README.md`。
- `yue-graph` 双二阶（Biquad）IIR 滤波节点与 Lean 流式模型（2026-12-19）：新增 `Op::Biquad`、`BiquadCoeffs`、`ExecNode::biquad`、`ExecNode.biquad` 与 `BIQUAD_COEF_MAX`（`2·ONE = 2^31`）。节点是单输入转置直接 II 型，Q1.30 系数 `(b0,b1,b2,a1,a2)`（`a0` 归一化为 `ONE`，用 `i64` 存放以覆盖 `+2·ONE`）必须在 `[-BIQUAD_COEF_MAX, BIQUAD_COEF_MAX]`；非 `Biquad` 节点不得携带系数，缺系数/携带系数返回 `InvalidBiquad`，越界返回 `BiquadCoefOutOfRange`。每步三处 `i128` 累加（合法输入时绝对值界 `3/5/4·ONE²`，加 `2^29` 后连 `i64` 都不溢出），四舍五入右移 30 后先削波到 `[-ONE, ONE]` 再转 `i32`，两个状态同样削波，因此任意合法系数（含不稳定极点）下状态与输出不会溢出且始终有界；零固有延迟，声明的 `latency` 由节点延迟线实现，热路径零堆分配、每节点仅固定两个 `i32` 状态。新增 4 个 `yue-graph` 单元测试（校验/错误变体、恒等与单极点解析脉冲响应、极端不稳定反馈与 12 组随机系数对拍、跨空块分块/延迟线/多相 FIR 边后接 Biquad）、`yue-conformance` 30 组随机混合多速率 DAG 分块一致性测试（含 `Fir` 与 `Biquad` 均覆盖 ZOH/PolyphaseFir），并扩展 graph fuzz、确定性 graph 冒烟与 `biquad_unstable` 语料种子（10 组共 59 个）。新增 Lean `proofs/Yue/GraphBiquad.lean` 27 条定理（`biquadPush`/`biquadRun` 的 Q60 累加器界与 `i64`/`i128` 安全、每步输出与状态饱和界、任意输入流输出界/状态界、单位系数恒等、仅 `b0` 的首样本增益语义、零输入静音与 `biquadRun_append` 分块拼接，主证明工程共 32 个模块、657 条定理）；同步 `docs/specs/GRAPH.md`、`docs/proofs/THEOREMS.md`、`docs/results/NEGATIVE.md`、`proofs/README.md` 与 `README.md`。
- `yue-graph` 因果 FIR 滤波节点与 Lean 流式模型（2026-12-19）：新增 `Op::Fir`、`ExecNode::fir` 与 `ExecNode.taps`，支持 1..=257 个奇数 Q31 抽头（每个在 `[-ONE, ONE]`）的单输入因果卷积 `y[n] = Σ h[k]·x[n-k]`；固有中心延迟 `(len-1)/2` 自动计入节点 `latency` 与 PDC，但运行期不叠加第二段延迟线（避免双倍延迟）。节点历史采用预分配定长环形缓冲，热路径零堆分配；点积用 `i128` 累加、`(acc + 2^29) >> 30` 四舍五入并削波到 `[-ONE, ONE]`；抽头副本与历史按预算计入 `MAX_WORK_SAMPLES`。新增错误 `InvalidFirTaps`/`FirTapOutOfRange`/`FirLatencyMismatch` 与 `MAX_FIR_TAPS`。新增 6 个 `yue-graph` 单元测试、`yue-conformance` 30 组随机混合多速率 DAG 分块一致性测试，并扩展 graph fuzz 生成 `Fir` 节点。新增 Lean `proofs/Yue/GraphFir.lean` 16 条定理（流式 `graphFirPush`/`graphFirRun` 的 `i128` 点积界、输出界、历史/输出长度保持、任意输出有界、单抽头恒等、直流不动点与 `graphFirRun_append` 分块拼接，主证明工程共 31 个模块、630 条定理）。
- `yue-resample` 任意设计连续频带精确证书与 Lean 泛化证明（2026-12-19）：新增 `crates/yue-resample/src/cert.rs` 的无依赖任意精度整数与 `ContinuousCertificate`/`CertifiedStopband`，`Resampler::continuous_certificate(passband, stopband)` 用精确整数功率判据与有理余弦覆盖，为任意通过检查的设计生成不依赖采样网格的通带纹波、复误差、导数与可选阻带上界；`ResponseAudit` 与 `DesignChoice` 同步携带 `continuous_certificate`。`yue design` 输出 `status=verified` + `verified: continuous ...` 或 `status=audited` + `audited: ...`，`yue resample` 在默认静态证书后追加 `verified: continuous ...`。新增 Lean `research/resample-error-bound/Fir/Certificate.lean` 11 条定理（广义整数行证书、全相位/整表聚合、余弦覆盖包含及四条使用 `π<63/20` 的余弦界，研究工程共 232 条）。新增 2 个 `yue-resample` 单元测试、`cert.rs` 任意精度整数测试与 1 个 `audited` 分支 CLI 端到端测试；研究工程 `verify.py` 探针同步复制 `cert.rs` 以匹配 `lib.rs` 的 `mod cert`。
- `yue-resample` 数值频响审计、自动档位选择与 `yue design` CLI（2026-12-18）：新增 `ResponseAudit`、`DesignSpec`、`StopbandSpec`、`DesignChoice`、`DesignError`、`MAX_AUDIT_GRID` 与 `Resampler::audit`，对任意比例/抽头计算各相位通带纹波、复误差与降采样阻带增益；`DesignSpec::design` 在四档质量中按抽头从小到大选择满足通带/复误差/阻带指标的档位；新增 `yue design --up/--down/--pass/--ripple [--complex] [--stop --stop-gain] [--grid]`。明确区分有限网格数值审计与三套已证设计的连续频带证书（仅精确匹配时附带 `certificate`）。新增 4 个 `yue-resample` 单元测试与 2 个 CLI 端到端测试。
- `yue-resample` 质量档位与 WAV 重采样 CLI（2026-12-18）：新增 `ResampleQuality`（`Draft`/`Standard`/`High`/`Ultra`）、`Resampler::plan_quality`、`quality_work_samples`、`with_quality`，仅按档位缩放默认抽头数（`Standard` 与 `new` 逐样本一致，封顶 128）；新增 `yue resample <in.wav> <out.wav> --rate N [--quality ...] [--half-len N]`，支持单声道/立体声、4096 帧分块流式处理与 `flush`，校验参数冲突、未知选项和超相位比例。新增 3 个 `yue-resample` 单元测试与 3 个 CLI 端到端测试。
- 运行时 FIR 设计证书与 CLI 报告（2026-12-18）：新增 `Rational`、`CertifiedStopband`、`DesignCertificate`、`design_certificate(up, down, half_len)` 与 `Resampler::certificate()`，把三套已证默认设计（147/160、160/147、1/2 半带）的精确有理频带和误差界暴露给调用方；`yue resample` 在比例与抽头数精确匹配时追加 `certified:` 报告，未匹配的自定义/高档位不输出。冻结三套系数表 FNV-1a 指纹防止生成器变化导致证书失效；新增 2 个证书单元测试、2 个 CLI 证书测试和 1 个四档质量分块一致性测试，并扩展 `resample` fuzz 覆盖新 API。

### 修复

- `yue-resample`：先在 `u128` 上判断下一个中心是否就绪，再转为 `u64`；从已就绪窗口的右端回推抽头位置。修正长流接近 `u64::MAX` 时的中间加法溢出、错误样本及输出已写入后误报 `PositionOverflow`。不改变 API 或正常区间的结果。

### 独立证明

- 新增 `research/resample-error-bound`：固定 Lean / Mathlib v4.36.0，覆盖连续频响界、三套默认表、有限宽带混叠、最近偶数舍入、全参数中心补偿以及定宽环形输出。主证明和 CI 不依赖本目录；不是 Rust 编译器精化证明。

### 工程加固

- 工程加固（2026-12-18）：
  - **fuzz / sanitizer**：`fuzz/` 提供 4 个 cargo-fuzz 目标（`rle`、`manifest`、`phys`、`lossy_wire`）；`yue-conformance/tests/parser_fuzz_smoke.rs` 以固定种子生成畸形输入做零依赖冒烟；CI 新增 cargo-fuzz 构建与 nightly AddressSanitizer 冒烟。
  - **C ABI 导出**：新增第 17 个 crate `yue-abi`（`staticlib`），安全导出 `yue_phys_decode_impulse_v1` 与 `yue_phys_abi_version`，提供 `interop/phys-c1/yue_phys_abi.h`、64 字节静态断言与 `abi_smoke.c`；`scripts/check_c_abi.sh` 构建静态库并与 C 程序链接运行。
  - **Opus 外部适配骨架**：`yue-codec::opus` 提供 `OpusConfig`（合法采样率/帧时长校验）与 fail-closed `OpusSkeletonFactory`（`OPUS_ERR_NOT_LINKED`），可经 `open_encoder`/`open_decoder` 走完整 `YLA1` 路径但不实现 Opus 位流。
  - **性能基准**：`yue-cli --bin yue-bench` 覆盖图执行器、FIR 重采样、FFT 卷积、混音、SHA-256、RLE 与语音池，CI 生成 JSON 制品并用 `scripts/check_bench.py` 检查完整性/宽松上限。
  - **Lean 扩展**：`Yue.Voice` 新增保留上限淘汰与 id 扫描抽象模型（82 条），`Yue.Acc` 新增 `tryMixModel` 长度上限（37 条），新增 `Yue.Phys`（5 条，共 19 个模块、346 条定理）。

### 工程加固（续）

- 持续 fuzz 与语料库（2026-12-18）：`fuzz/corpus/{rle,manifest,phys,lossy_wire}/` 提交 28 个种子文件（合法/RLE 长游程/错误魔数/零游程/count 不一致/残尾；manifest/hex/垃圾文本；C0 manifest、JSONL 与 64 字节 ABI 样本；`YLA1` 合法/坏 CRC/坏魔数/截短）；`parser_fuzz_smoke` 新增 `committed_fuzz_seed_corpus_is_exercised` 回归全部种子；CI 新增 `fuzz-run` 对各目标带语料运行 15 秒（`-max_total_time=15`）。
- BSHSQ 联合 C ABI 链接（2026-12-18）：`interop/phys-c1/bshsq_joint/{Cargo.toml.in,lib.rs,joint_smoke.c}` 把 BSHSQ `vxl-phys-acoustics::c0::render_c0_impulses` 导出为最小 C 桥接静态库；`scripts/check_bshsq_abi.sh` 构建 `libyue_abi.a` 与该桥接库并编译 C 冒烟程序，固定 BSHSQ `7ca6734d591cdf0376bc1f5598dee5bd69171e59`，验证 `yue_phys_decode_impulse_v1` 解码后经 BSHSQ 渲染的单条（8192）/延迟（8192）/双事件（16384）/静音（0）样本及 `bad_normal` 错误码 `-8`，本地实际链接运行通过。
- Lean 再精化（2026-12-18）：新增 `Yue.Http`（9 条：C0/C1 控制字符、双向/零宽格式字符、可打印 ASCII 安全、拼接拒绝、三位 ASCII 状态码）与 `Yue.Abi`（6 条：九类 C ABI 返回码互异/负数、八类显式映射与 `other` 回退 `-1`）；`Yue.Voice` 新增 10 条淘汰顺序模型（`dropFirstState`/`dropOldestRetained` 先 `Stopped` 后 `Virtual`，活跃数不变、保留数减一、存在性与不误删）。共 **21 个模块、371 条定理**。

### 工程加固（续二）

- WAV 纯字节解析与 fuzz 扩展（2026-12-18）：`yue-codec` 新增 `decode_wav(&[u8])`（与 `read_wav` 共用 RIFF/WAVE、`fmt `、对齐、大小上限与分配校验，`read_wav` 改为读文件后委托）；新增 `fuzz` 目标 `wav` 与 `frame`（同时驱动 `PcmFrameDecoder`、`LossyDecoder<ImaAdpcmBackend>` 与 `conceal_into`），`fuzz/corpus/{wav,frame}/` 新增 14 个种子文件，更新 `parser_fuzz_smoke`（随机字节覆盖 `decode_wav`/帧解码器、语料回归及有效 YFR1/YLA1 种子到达后端解码）与 CI `fuzz-run` 目标列表。当前 6 个 fuzz 目标、42 个种子文件。
- C1 ABI 解码优先级证明（2026-12-18）：新增 `Yue.AbiDecode`（23 条），复用 `Yue.Wire` 字节模型证明 `decode_abi_impulse_v1` 的长度→版本→flags→frame→保留区→position/normal/energy 有限性→energy 范围→normal 单位长度严格短路优先级、保留区全零判定、全条件成功与成功结果各前置条件。共 **22 个模块、394 条定理**；仍不建模 `f32` 位模式、`1e-6` 单位长度容差或 Rust 逐位精化。

### 工程加固（续三）

- YFR1 帧容器字节级证明（2026-12-18）：新增 `Yue.FrameWire`（26 条）与 `crates/yue-conformance/tests/frame_wire.rs`（2 个性质测试）；模型按 Rust `parse_packet`/`decode_into` 顺序证明头部长度（26）→魔数 `YFR1`→版本=1→格式=1→保留=0→配置匹配→载荷长度匹配→总长度截断/尾随→抽象 CRC→序号匹配的短路优先级与成功前置条件，Rust 侧锁定头部偏移并用多错叠加包验证优先级。共 **23 个模块、420 条定理**、**303 个 `#[test]`**（全仓 304 passed）；CRC32 多项式/检错性质与 Rust 字节缓冲区/trait 实现仍未建模。

### 工程加固（续四）

- YLA1 有损解码字节级证明（2026-12-18）：新增 `Yue.LossyDecode`（41 条）与 `crates/yue-conformance/tests/lossy_decode.rs`（2 个性质测试）；模型复用 `Yue.Wire.parseAndValidate`，证明 `imaPayloadBytes s = ceil(s/2)` 的零值/正值/奇偶/容量边界，容器错误优先包装为 `wire`（截断→魔数→版本→格式→保留→配置→长度截断/尾随→抽象 CRC），容器通过后 `OutOfOrder` 优先于载荷长度检查、随后 `WrongPayloadSize` 优先于成功，并给出成功时长度/魔数/版本/格式/保留/配置/CRC 等前置条件；Rust 测试锁定头部偏移、多错叠加优先级、序号错优先于 IMA 载荷长度错及合法解码后序号推进。另在 `fuzz` 的 `manifest` 目标加入 `ManifestSignature::parse`。共 **24 个模块、461 条定理**、**305 个 `#[test]`**（全仓 306 passed）。

### 工程加固（续五）

- 时间溢出修复与 `Yue.Time` 扩展（2026-12-18）：先以极端用例确认 `yue-time::Tempo::sample_at` 的 `i128` 中间乘法在超大 `bpm.num`/`bpm.den`/拍号下会误饱和到 `u64::MAX`（正确结果 `98_956_046_476_800`），新增回归测试后改为 `i128` 快速路径 + 溢出时 256 位精确分子/分母与单调二分上取整，仅真实结果超 `u64` 才饱和；`Yue.Time` 新增 11 条定理（共 18 条）建模任意 `(bar, beat, tick)` 的 `sampleAtTick`、单调/ceil 上下界、`sampleAtTickCapped` 与旧 `i128` 中间溢出见证。
- 帧状态机与 CRC32 显式化（2026-12-18）：新增 `Yue.FrameState`（25 条）建模 YFR1/YLA1 解码、`conceal` 与编码适配层状态机——失败不改输出/待写字节与序号，成功序号严格 `+1` 并在 `u32::MAX` 后回绕到 0，`conceal` 追加静音并推进序号；新增 `crates/yue-conformance/tests/frame_state.rs`（2 个性质测试）。新增 `Yue.Crc32`（29 条）显式建模 IEEE 802.3 CRC32 递推，证明空串、`"123456789" → 0xCBF43926`、32 位状态界、状态可组合、按字节异或线性、任意非空字节表单比特翻转检出，并给出帧容器抽象 `crc head payload = crc32 (head ++ payload)` 桥接定理。
- `FrameConfig` 与编码路径细化（2026-12-18）：新增 `Yue.FrameConfig`（15 条）证明 `validate` 的采样率/声道/每声道样本边界、合法配置总样本 ≤ 11520 与 PCM16 载荷 ≤ 23040 `< 2^32`，并锁定六类越界组合拒绝；新增 `crates/yue-conformance/tests/frame_config.rs`（2 个测试）覆盖边界校验、最大合法配置 PCM/IMA 往返、非法公开字段配置拒绝，以及 PCM/有损编码器失败无副作用、成功前缀保留、序号回绕与 `reset` 后端归位。
- fuzz 与确定性冒烟扩展（2026-12-18）：新增 `voice`（语音池操作序列与容量/`active_ids_into` 不变量）、`graph`（图编译与两种重采样模式执行）与 `resample`（任意比率规划及小比率 `process_into`/`flush_into`/溢出查询）三个 fuzz 目标，语料扩至 9 目标 48 个文件，CI `fuzz-run` 覆盖全部目标；`parser_fuzz_smoke` 增加三类确定性驱动、全部新语料回归与 `ManifestSignature::parse` 随机文本覆盖；`bank_manifest.rs` 新增签名解析/验证/篡改与畸形文本回归测试。共 **27 个模块、541 条定理**、**311 个 `#[test]`**（全仓 312 passed，21 个一致性套件）。

### 工程加固（续六）

- IMA ADPCM 数值安全（2026-12-18）：新增 `proofs/Yue/AdpcmState.lean`（21 条）建模 89 项标准步长表有界且为正、`imaDelta ≤ 4 * step`、更新前中间量落在 `i32`、`i16` 饱和、预测器 `[-32768, 32767]` 与索引 `[0, 88]` 不变量，以及任意 nibble 序列编解码保持不变量；`adapter_tests.rs` 增加小状态穷举与随机参考模型对拍测试（单测 13 个）。
- 时间互逆与大整数对拍（2026-12-18）：`Yue.Time` 扩至 26 条，证明任意 `(bar, beat, tick)` 的 `sampleAtTick` 落在 `bar` 与下一小节边界之间，反推小节只能是 `bar` 或 `bar+1`，严格小于边界为 `bar`、恰等于边界为 `bar+1` 并给出充要关系与边界见证；`time_exact.rs` 新增零依赖 `BigU` 大整数极端参数对拍（共 6 个测试）。
- 多相 FIR 数值界与调度模型（2026-12-18）：新增 `proofs/Yue/ResampleFir.lean`（21 条）证明 257 抽头点积 `firMaxAbs < 2^127`、累加与舍入偏移不溢出 `i128`、削波输出在 `[-ONE, ONE]` 与 `i32` 范围、归一化相位常值恒等，以及 `readyCount`/`centerAvailable`、flush 达到 `outCount`、分块输出可加且保持下一输出序号状态；`yue-resample` 新增 3 个极值单测（共 16 个），`resample_stream.rs` 增加运行中输出数与独立 `ready` 公式/分块无关性测试（共 2 个）。
- 图拓扑与延迟传播（2026-12-18）：新增 `proofs/Yue/GraphTopo.lean`（23 条）证明 `inputMax` 可取得、`arrival_eq`、任意路径权值 `PathLat ≤ arrival` 且最长路径取到、`padFor` 对齐、`range_is_topo`/`TopoOrder`、可达下标严格增大与无环、汇点列表及 `totalLatency` 取得；`graph_latency.rs` 使用独立 DFS 判环与记忆化最长路 oracle 对拍任意节点下标排列的随机 DAG 与任意随机图（共 4 个测试）。
- 结构化 fuzz 与语料扩展（2026-12-18）：新增状态化目标 `frame_codec`，扩展 `graph`（更多节点、执行块与构造环断言）、`resample`（最大 2048 相位、160/147、1/1,000,000、2047/1,000,000、最大抽头 128、half=1）、`phys`（`parse_events(text,0)`、`parse_bundle`、`decode_abi_impulse_v1`）及 `parser_fuzz_smoke` 对应驱动；语料库扩至 10 目标 58 个种子文件，CI `fuzz-run` 覆盖全部目标。共 **30 个模块、614 条定理**、**321 个 `#[test]`**（全仓 322 passed，21 个一致性套件）。

### 安全

- 安全审计修复（2026-12-18）：
  - `yue-bank::parse_hex` 改为按字节半字节解析，修复字节长度恰为 64 的含多字节 UTF-8 字符串在非字符边界切片时的 panic；影响 `Manifest::parse`、`ManifestSignature::parse`、`yue-phys` manifest `checksum` 与 CLI `store get`。
  - `yue-phys` 手写 JSON 解析器新增 `MAX_JSON_DEPTH = 64`（含最外层容器），超限返回新增的 `PhysError::JsonTooDeep`；manifest 未知字段与 JSONL 事件里的深层嵌套不再触发递归栈溢出。
  - `yue-codec::write_wav` 校验声道数（`1..=2`）与非零采样率，使用 checked 算术检查 RIFF/u32 长度、数据长度与 `byte_rate`，超限返回新增的 `CodecError::TooLarge`；`read_wav` 的 chunk 结束偏移与奇数字节对齐改用 checked 加法。
  - `yue-cli render` 拒绝 0 采样率、非有限或负时长，并把请求限制在 10,000,000 帧以内，避免 `--secs`/`--rate` 极端值触发超大分配或头部算术溢出。
- 安全审计第二批（2026-12-18）：
  - `yue-graph` 执行器 `prepare*` 新增 `MAX_BASE_BLOCK = 65_536` 与全局预分配预算 `MAX_WORK_SAMPLES = 16_777_216`（覆盖节点缓冲、节点/边延迟线、边暂存、FIR `fresh`/`pending`），超限返回 `InvalidBlockSize` / 新增的 `ExecError::ResourceLimit`，防止恶意速率比、`latency` 或高扇入图把图定义放大成数 GB 分配。
  - `yue-time` 的 `Rational::new` 改用 `i128` 约分并拒绝无法用 `i64` 表示的结果；`Tempo::sample_at` 改用 checked 运算并在退化输入返回 0、溢出时饱和到 `u64::MAX`；`bar_of_sample` 约去 `ticks_per_beat` 并用 `u128` 计算，消除零采样率除零与 `i128` 溢出 panic。
  - `yue-bank::LocalStore` 的 `contains`/`get`/`put` 改用 `symlink_metadata`，只接受普通文件，遇到符号链接/目录/设备返回新增的 `StoreError::NotRegularFile`，不再跟随链接读取或写向外部路径。
- 安全审计第三批（2026-12-18）：
  - `yue-graph` FIR 重采样边在 `prepare_with_resampling` 中为每条边构造独立 `Resampler`，其系数表与环形历史（最多约 52.6 万 `i32`/边）此前未计入 `MAX_WORK_SAMPLES`；大量异速率边可叠出数 GB 分配。现在在构造前用 `Resampler::default_work_samples` 精确记账，超限返回 `ExecError::ResourceLimit`；`compile_exec_with_resampling` 改用不分配系数表的 `Resampler::plan_default`，避免编译期逐边重复分配。
  - `yue-bank::LocalStore` 此前只拒绝对象文件本身的符号链接，`objects/`、`objects/<xx>/` 或 `tmp/` 目录被替换为符号链接时 `open`/`put`/`get`/`contains`/`verify_all` 仍可能跟随到存储根目录外；现在用 `symlink_metadata` 校验这些目录为真实目录，否则返回新增的 `StoreError::NotDirectory`。
- 安全审计第四批（2026-12-18）：
  - `yue-time::Tempo::samples_per_beat` 对极端慢速（如 `Rational::new(1, i64::MAX)`）的 `i128` 商使用 `as u64` 静默截断，返回错误样本数；现改用 `u64::try_from(...).ok()`，超出 `u64` 返回 `None`（`samples_per_bar` 同样返回 `None`）。
  - `yue-codec::read_wav` 不再用 `fs::read` 无界读入：只接受普通文件（拒绝目录、设备、FIFO），元数据超过新增 `MAX_WAV_BYTES = 256 MiB` 直接返回 `CodecError::TooLarge`，分配用 `try_reserve_exact`（失败返回 `OutOfMemory`），读取用 `take(MAX_WAV_BYTES + 1)` 封顶并再次检查实际长度。
  - `yue-bank::HttpRemote::read_head` 拒绝响应状态行/头部行中的任何 Unicode 控制字符（ESC/C0/C1/DEL/制表符/裸 CR/LF 等），返回 `RemoteError::Protocol`，避免服务端可控 reason/非法行经 `Backend`/`Protocol` 错误文本向终端注入转义序列或伪造日志行。
- 安全审计第八批（2026-12-18）：
  - `yue-phys::parse_events` 新增 `MAX_EVENT_LINE_BYTES = 64 KiB` / `MAX_EVENTS = 1_000_000` 与 `PhysError::{EventLineTooLong, TooManyEvents}`；`render_impulses` 用 `try_reserve_exact` 并在分配失败返回 `PhysError::OutOfMemory`。
  - `yue-graph::Executor::process_block` 把所有 `starts`/`lens` 写入推迟到输出容量与源样本预检通过之后，保证可预检错误不修改执行器状态。
  - `yue-bank`：`Manifest::try_to_text` / `ManifestSignature::try_to_text` 增加安全序列化校验并拒绝控制字符、空白、超长行与非法 `key_id`（`to_text` 非法返回空串，`sign`/`verify` 拒绝 `SignatureError::BadManifest`）；`HttpRemote` 状态码严格 3 位数字、`Content-Length` 仅 ASCII 数字，并拒绝 bidi/格式字符。
  - `yue-voice::Pool`：新增 `MAX_RETAINED_VOICES = 4096` 淘汰最旧 Stopped/Virtual 非活跃语音，`next_id` 在 `u32::MAX` 后回绕并跳过已用 id。
  - `yue-mix`：新增 `MAX_MIX_SAMPLES = 16_777_216`、`try_mix`/`try_mix_slice` 与 `MixError::{TooLarge, AllocationFailed}`，`mix`/`mix_slice` 校验输入并在超限/分配失败时返回空向量不 panic。
  - `yue-fft`：拒绝指数长度溢出（`checked_next_power_of_two`）、`fft`/`ifft`/卷积改用 `try_reserve_exact` 并新增 `FftError::AllocationFailed`。
  - `yue-codec::write_wav` 改用同目录临时文件 + `rename` 原子替换，`read_wav` 拒绝零采样率。
- 安全审计第七批（2026-12-18）：
  - `yue-filt::Biquad::impulse_response(n)` 改用 `try_reserve_exact`，`usize::MAX` 等不可分配长度返回空向量而不触发容量溢出 panic，新增回归测试。
  - `yue-bank::LocalStore` 的 `verify_object`/`verify_manifest`/`verify_all` 与 `put` 已存在对象校验改用 64 KiB 分块流式 SHA-256，不再按对象大小 `fs::read` 分配内存；`get` 用元数据长度 + `try_reserve_exact`，分配失败映射 `Io(OutOfMemory)`；新增 8 MiB 稀疏对象校验测试。
  - `yue-codec::write_wav` 输出缓冲与 `read_wav` 样本缓冲改用 `try_reserve_exact`，分配失败返回 `CodecError::OutOfMemory`。
- 安全审计第五批（2026-12-18）：
  - `yue-cli` 不再用无界 `fs::read`/`fs::read_to_string` 读取本地输入：`hash` 改为先检查普通文件再 64 KiB 分块流式计算 SHA-256；`store put`、`store verify`、`sign`、`verify-signature`、`remote` 与 `phys render` 统一走受限读取（先查元数据拒绝目录/设备/FIFO，普通文件、`MAX_CLI_INPUT_BYTES = 256 MiB` 上限、`try_reserve` + `take(limit + 1)` 封顶），避免超大文件/特殊文件 OOM 或阻塞。
  - `yue-codec::read_wav` 改为 `open` 前先检查路径元数据拒绝非普通文件（此前先 `open`，Unix FIFO 会在 `open` 阻塞），`open` 后再核对元数据；继续保留 `MAX_WAV_BYTES = 256 MiB` 封顶读取与 `try_reserve_exact`。
  - `yue-bank::HttpRemote::with_timeout(Duration::ZERO)` 不再把零超时传给会在零值 panic 的 `TcpStream::connect_timeout`，连接/请求前返回 `RemoteError::Config`。
- 安全审计第六批（2026-12-18）：
  - `yue-codec::decode_rle` 增加展开样本上限 `MAX_RLE_SAMPLES = 16_777_216`（32 MiB）：在完成魔数/残尾/零游程/总数一致校验后、分配前检查，超限返回 `CodecError::TooLarge`，抵御 65535 倍游程解压炸弹；`CodecError::TooLarge` 文案改为通用 `data exceeds size limits`。
  - `yue-pcm::quantize` / `dither` 清理非有限输入：NaN 归零、Inf 饱和到 `[-1,1]`、非有限 `lsb` 抖动按 0 处理，保证输出始终有限且在范围内。
  - `yue-bank::Manifest::parse` 新增 `MAX_MANIFEST_LINE_BYTES = 4096`、`MAX_MANIFEST_CUES = 100_000` 上限并拒绝 Cue 名中的控制字符（返回 `BadLine`），关闭“未设行长上限”已知缺口。
  - `yue-phys` JSON `\uXXXX` 仅接受四个 ASCII 十六进制数字，拒绝 `+`/`-` 等符号；`HttpRemote` 响应体改用 `try_reserve_exact` 分配，失败返回 `RemoteError::Io(OutOfMemory)` 而非进程 abort。
- 测试：新增 `extremely_slow_tempo_returns_none_instead_of_wrapping`、`wav_reader_rejects_oversized_and_non_regular_files`（第五批补 FIFO 分支）、`read_head_rejects_control_characters_in_response`、`zero_timeout_is_rejected_without_panicking`、`hash_streams_multi_chunk_file`、`cli_reads_reject_special_and_oversized_inputs`、`rle_rejects_decompression_bomb_above_sample_limit`、`quantize_and_dither_sanitize_non_finite_samples`、`manifest_rejects_overlong_lines_control_names_and_excess_cues`、`impulse_response_handles_unallocatable_length_without_panicking`、`store_verify_streams_sparse_objects_and_checks_manifest_and_all`、`events_reject_overlong_lines_and_excess_count`、`manifest_and_signature_serialization_reject_injection`、`read_head_rejects_lenient_numbers_bidi_and_bad_status`、`try_mix_bounds_length_and_rejects_invalid_inputs`、`pool_bounds_retained_voices_and_handles_id_wrap`、`checked_next_pow_two_rejects_overflow`、`wav_writer_replaces_target_and_rejects_zero_sample_rate_on_read`、`c_export_decodes_layout_and_maps_errors`、`opus_config_enforces_legal_rates_and_durations`、`opus_skeleton_fails_closed_without_touching_outputs`、`parsers_survive_deterministic_adversarial_smoke`、`committed_fuzz_seed_corpus_is_exercised`；并保留首批/第二批/第三批的 `parse_hex_rejects_non_ascii_without_slicing_panic`、`manifest_signature_validation_errors` 非 ASCII tag 分支、`json_nesting_depth_is_bounded_without_stack_overflow`、`wav_writer_rejects_invalid_or_overflowing_headers`、`render_rejects_oversized_or_invalid_inputs`、`extreme_rational_and_tempo_inputs_do_not_panic`、`test_panic_range.rs`、`executor_rejects_oversized_preallocation_requests`、`fir_resampler_coefficients_are_charged_to_work_budget`、`default_plan_and_work_samples_match_constructor`、`store_rejects_symlink_objects_without_following`、`store_rejects_symlink_directories` 等回归测试；全仓共 **298 个 `#[test]`**（17 个一致性套件），本地 `make check` 全部通过。
- 文档：同步 `SECURITY.md`（威胁表与已修复记录）、`docs/specs/PHYS.md`、`docs/specs/GRAPH.md`、`docs/specs/STORE.md`、`docs/specs/TIME.md`、`docs/specs/REMOTE.md`、`docs/specs/RESAMPLE.md`、`docs/specs/MIXING.md`、`docs/specs/VOICE.md`、`README.md` 与 `CHANGELOG.md`。

### 新增

- PHYS-AUDIO C0 互操作：向 `bfxh/BSHSQ`（`vxl-phys-acoustics` 物理音频侧）提交 issue [`#325`](https://github.com/bfxh/BSHSQ/issues/325)，随附 `yue-c0.md`、5 个 golden 与 `validate_c0.py`；在干净 BSHSQ 检出（`124ab296f20d419d98e0a9d88400e35448b894d1`）中按 PR 布局复跑 `validate_c0.py --self-test tests/golden`，4 个合法向量通过、`bad_normal` 被拒绝，逐文件 SHA-256 与 `yue` 侧一致；同步 `docs/interop/README.md`、`docs/integration/PHYS-AUDIO.md`、`docs/specs/PHYS.md`、`docs/positioning/SCOPE.md` 与 `README.md`；文档/测试向量 PR 已通过 [`bfxh/BSHSQ#326`](https://github.com/bfxh/BSHSQ/pull/326) 合入 `main`（squash `acafcc349d3ee38cd4b00da05088eebb49d6bab2`）（C1 联合对拍随后完成，见下条）。
- PHYS-AUDIO C1 联合对拍：BSHSQ `7ca6734d591cdf0376bc1f5598dee5bd69171e59` 新增 `vxl_phys_acoustics::c0::render_c0_impulses`、`crates/vxl-phys-acoustics/tests/c0_impulse.rs`（3 个测试）与 `scripts/render_c0.py`（复用 `validate_c0.py`，`--self-test` 覆盖 4 个通过 golden 与 `bad_normal` 拒绝）；用 `yue` 的 4 个 golden 目录分别运行 `yue phys render` 与 `render_c0.py`，48 kHz / 48,000 帧 / 96,044 字节 WAV 逐字节一致，`yue phys compare` 均为 `ok frames=48000 max_abs=0.0 max_rel=0.000000 snr_db=inf`，`bad_normal` 双方退出码 1 拒绝；同步 `docs/integration/PHYS-AUDIO.md`、`docs/specs/PHYS.md`、`docs/interop/README.md`、`docs/interop/yue-c0.md`、`docs/positioning/SCOPE.md`、`README.md`。该对拍只确认 C0 事件到参考脉冲 WAV 的桥，不代表 BSHSQ A1–A10 物理声学模型输出；64 字节 C ABI 随后通过 `scripts/check_bshsq_abi.sh` 完成与 BSHSQ `vxl-phys-acoustics` 的实际静态链接冒烟（见上）。
- Lean：`Yue/Wire.lean` 扩展至 **96 条定理**（新增 14 条）——新增 `wireHeaderOfBytes` 与 `parseWireHeader_eq_ok_of_ge`，`wireHeaderOfBytes_fields_at_offsets` 逐字段证明 10 个头部字段等于按偏移 0/4/5/6/7/8/12/14/18/22 与宽度 4/1/1/1/1/4/2/4/4/4 从原始字节切出的小端值（`wireHeaderOfBytes_offsets_match_table` 对上 `fieldOffsets`/`yla1HeaderWidths` 常量）；新增 `parseAndValidate_of_ge`、`validateHeader_wireHeaderOfBytes_none_iff`，以及 `parseAndValidate_bad_magic_of_bytes`/`bad_version_of_bytes`/`bad_format_of_bytes`/`bad_reserved_of_bytes`/`config_mismatch_of_bytes`/`truncated_priority_of_bytes`/`trailing_priority_of_bytes`/`bad_crc_of_bytes`/`ok_of_bytes`，把截断→magic→version→format→reserved→config→长度→CRC 的严格优先级直接落到原始字节偏移上。
- Lean：`Yue/Time.lean` 从 5 条扩展到 **7 条定理**（新增 2 条）——补 `sampleAtBar_barOfSample_le`（`0 < N/B/P` 时 `sampleAtBar (barOfSample s) ≤ s`）与 `lt_sampleAtBar_barOfSample_succ`（`s < sampleAtBar (barOfSample s + 1)`），给出小节量化的上下夹界；全工程当前 **18 个模块、332 条定理**。
- Lean：`Yue/Rle.lean` 从 17 条扩展到 **33 条定理**（新增 16 条）——新增 `Yrl1Error`（`badMagic`/`badLength`）与 `decodeRecordsE`/`decodeYrl1E` 带错误变体模型，校验顺序对齐 Rust `decode_rle`（魔数/长度 → 残尾 → `count > 记录数 × 65535` → 零游程/记录 → `count` 与展开总数）；负向定理覆盖短输入/坏魔数（首、次字节）、1/2/3 字节残尾、零游程（记录层与完整 `YRL1` 流）、`count` 超上限、`count` 不一致，以及合法记录的 `decodeYrl1E (yrl1Bytes rs) = ok rs` 与 `totalSamples_le_length_mul`；当时全工程 **18 个模块、316 条定理**（最新计数见上）。
- `yue-codec`：`decode_rle` 对抗性输入加固——不再用不可信头部 `count` 直接 `Vec::with_capacity`；先校验记录区长度、`count ≤ 记录条数 × 65535`、逐条记录非零并累加总数，再按实际总量 `try_reserve_exact`，新增 `CodecError::OutOfMemory` 映射分配失败；畸形输入仍返回 `BadMagic`/`BadLength`。
- 测试：`yue-codec` 新增 `rle_rejects_untrusted_count_without_allocating`（空记录超大 count、超上限、总数不符）与 `rle_accepts_exact_maximum_and_multiple_runs`；`yue-conformance/tests/codec_roundtrip.rs` 新增 `rle_rejects_adversarial_headers_and_records`（坏魔数、0..7 短输入、u32::MAX count、零游程、1..3 残尾与 131070 最大合法双游程）；全仓共 **263 个 `#[test]`**（16 个一致性套件）。
- 文档：同步 `docs/specs/RLE.md`（33 条 Lean 模型、解码校验顺序与分配策略、测试与未证边界）、`docs/proofs/THEOREMS.md`、`proofs/README.md`、`docs/results/NEGATIVE.md`、`docs/positioning/SCOPE.md` 与 `README.md`。
- Lean：`Yue/Rle.lean` 从 4 条扩展到 **17 条定理**（新增 13 条）——按任意正上限拆分同值游程：`replicate_add_eq`、`expand_append`、`splitRun_expand`、`splitRun_bounds`、`expand_splitRuns`、`splitRuns_bounds`、`expand_splitRuns_65535`、`splitRuns_65535_bounds`；`YRL1` 字节层模型：`u16Bytes`/`recordBytes`/`recordsBytes`/`RecordsOk`/`decodeRecords`（零游程与尾随残字节拒绝）、`totalSamples`/`yrl1Magic`/`yrl1Bytes`/`decodeYrl1`，以及 `recordBytes_length`、`recordsBytes_length`、`decodeRecords_recordsBytes`、`yrl1Bytes_length`、`decodeYrl1_yrl1Bytes`（合法记录列表编码再解码逐项还原）；当时全工程 **18 个模块、300 条定理**（最新计数见上）。
- `yue-codec`：`decode_rle` 拒绝头部与记录之后不足 4 字节的尾随残片（此前会被忽略）；零游程与 `count` 不匹配仍返回 `CodecError::BadLength`，编码仍按 `65535` 截断拆分。
- 测试：`yue-codec` 新增 `rle_splits_runs_at_65535_and_writes_little_endian_header`（65535×2+3 拆为 3 条记录、头部 `YRL1`/小端 count、每条值逐字节核对）与 `rle_rejects_zero_run_and_partial_trailing_record`；`yue-conformance/tests/codec_roundtrip.rs` 新增 `rle_long_runs_split_at_65535_with_exact_record_count`（覆盖 65534/65535/65536/131070/131071 的精确记录数、长度、展开总数、值域与尾随拒绝）；全仓共 **260 个 `#[test]`**（16 个一致性套件）。
- 规范与文档：新增 `docs/specs/RLE.md`（`YRL1` 线格式、编码/解码规则、17 条 Lean 模型、测试覆盖与未证边界）；同步 `README.md`、`proofs/README.md`（第 28 条踩坑）、`docs/proofs/THEOREMS.md`、`docs/positioning/SCOPE.md` 与 `docs/results/NEGATIVE.md`。
- Lean：`Yue/Acc.lean` 扩展至 **34 条定理**——初版 8 条覆盖 `absLe_mono`、`absLe_mul`、`rawGain_bounds`、`gainQ_eq_raw`（合法范围内 `gainQ` 等于未削波商，对应 Rust 算术右移）、`sumQ_bounds`、`sumQ_fits_64`、`mix_i64_headroom`（`64 * ONE = 2^36` 到 `i64` 两端余量）与 `sumQ_in_i64`（最多 64 路贡献的累加器严格在 `i64` 范围内）；新增 26 条覆盖出口输出界与 `mix_into` 纯函数校验/写入模型：`absLeB_true_iff`/`samplesOk_true_iff`/`prevOk_true_iff`/`idsOkFrom_cons_iff`/`gainsOk_cons_iff`/`allSamplesOk_cons_iff`、`validateFrom_cons_none`/`validateFrom_ids_error`/`validateFrom_gain_error`/`validateFrom_sample_error`/`validateFrom_none_iff`/`validateM_none_iff`/`validateM_too_many`（路数上限优先、逐条 `id → gain → samples` 短路）、`gainTermAt_bounds`/`mixAccAt_fits_64`/`mixAccAt_in_i64`/`mixOutAt_bounds`（未钳位累加界与出口 `clip` 输出界），以及 `writeSlots_length`/`writeSlots_bounds`/`writeSlots_get?`/`mixIntoModel_error_of_validate`/`mixIntoModel_error_iff`/`mixIntoModel_ok_iff`/`mixIntoModel_ok_length`/`mixIntoModel_ok_bounds`/`mixIntoModel_ok_get`（错误不产生输出、成功长度保持并逐槽写入）；当时全工程 **18 个模块、300 条定理**（最新计数见上）。
- 测试：`yue-mix` 新增 `gain_terms_and_accumulator_fit_i64_at_max_voices`（500 组确定性随机 `(sample, gain)` 核对单路增益项在 `[-ONE, ONE]` 且等于 `div_euclid` 向下取整、64 路满幅累加器 `64 * ONE = 2^36` 远小于 `i64` 上下限且出口饱和到 `ONE`），并在 `crates/yue-mix/tests/validation_order.rs` 新增集成测试 `validation_order_is_interleaved_and_fail_fast`（路数上限优先于字段错误、逐条 `id → gain → samples` 与逐条检查顺序、失败时输出缓冲保持不变、`mix_slice_into` 共用校验）；`yue-mix` 单测 14 个 + 该集成测试 1 个；当时全仓共 **260 个 `#[test]`**（16 个一致性套件；最新计数见上）。
- 文档：同步 `docs/specs/MIXING.md`（`Yue.Acc` 34 条与校验/写入模型边界）、`proofs/README.md`（第 26、27 条踩坑）、`docs/proofs/THEOREMS.md`、`docs/positioning/SCOPE.md`、`docs/results/NEGATIVE.md` 与 `README.md`。
- Lean：新增 `Yue/Fixed.lean`（**11 条定理**）——在 `Yue.Mix.satAdd` 之上补 Q31 整数运算模型：`clip_eq_self_of_absLe`、`satAdd_zero_of_absLe`、`satAdd_eq_one_of_ge`、`satAdd_eq_neg_one_of_le`、`satAdd_max_max`、`satAdd_min_min`、`satAdd_min_max`、`satAdd_not_assoc`（饱和加非结合性见证），以及 `gainQ a g = clip ((a * g + 2^29) / 2^30)` 的 `gainQ_bounds`、`gainQ_zero_gain`、`gainQ_one`；当时全工程 **17 个模块、253 条定理**（最新计数见上）。
- 测试：`yue-core` 新增 3 个单测——200 组确定性随机样本对拍 `saturating_add` 与 `i64` 夹逼/交换律/零元、饱和加非结合性显式见证、200 组随机样本对拍 `gain` 整数公式与值域，`yue-core` 单测共 12 个；当时全仓共 **255 个 `#[test]`**（16 个一致性套件；最新计数见上）。
- 文档：同步 `docs/specs/Q31.md`（11 条 `Yue.Fixed` 模型清单、未证边界与 12 个测试）、`proofs/README.md`（第 25 条踩坑）、`docs/proofs/THEOREMS.md`、`docs/positioning/SCOPE.md` 与 `README.md`。
- Lean：`Yue/Voice.lean` 扩展至 **76 条定理**（新增 10 条 `active_ids_into` 写入模型）——新增 `activeIds`（按存储顺序列出活跃 id）、`writeActiveAux`（递归消费缓冲区头、跳过非活跃语音并写入活跃 id）、`activeIdsInto`（先检查容量，不足返回 `Except.error activeCount`）；定理覆盖 `activeCount_eq_length_activeIds`、`writeActiveAux_none_iff`、`writeActiveAux_spec`（成功时写入数=活跃数、长度不变、前缀=`activeIds`、尾部不变）、`writeActiveAux_some_of_ge`、`activeIdsInto_short_error`、`activeIdsInto_error_iff`、`activeIdsInto_ok_of_ge`、`activeIdsInto_ok_spec`、`activeIdsInto_ok_exists_iff`、`activeIdsInto_zero`。当时全工程 **16 个模块、242 条定理**（最新计数见上）。
- 测试：`yue-voice` 新增 `active_ids_into_writes_only_prefix_and_never_touches_buffer_on_error`（含非连续活跃 id、超长缓冲尾部哨兵、恰好容量、0..3 短缓冲保持不变、全停止后空缓冲 `Ok(0)`），单测共 9 个；`yue-conformance/tests/voice_event.rs` 新增 `pool_active_ids_into_prefix_tail_and_error_immutability_under_random_operations`（60 组 × 300 次随机操作检查前缀、尾部哨兵与短缓冲不变性），该文件共 5 个测试；当时全仓共 **252 个 `#[test]`**（16 个一致性套件；最新计数见上）。
- 文档：同步 `docs/specs/VOICE.md`（76 条模型清单、模型边界与测试覆盖）、`proofs/README.md`（补第 24 条踩坑）、`docs/proofs/THEOREMS.md`、`docs/positioning/SCOPE.md` 与 `README.md`。
- Lean：`Yue/Wire.lean` 扩展至 **82 条定理**（新增 28 条 `YLA1` 校验顺序与错误变体模型）——新增 `WireError`（`truncated`/`trailingBytes`/`badMagic`/`badVersion`/`badFormat`/`badReserved`/`configMismatch`/`badCrc`）、`WireHeader`、`WireConfig`、`parseWireHeader` 及其长度预检三定理（短于 26 字节精确返回 `Truncated 26 len`，够长必成功）；`checkMagic`/`checkVersion`/`checkFormat`/`checkReserved`/`checkConfig`、显式五层 `match` 的 `validateHeader` 与六条优先级/通过条件定理（`validateHeader_bad_magic`/`bad_version`/`bad_format`/`bad_reserved`/`bad_config`/`none_iff`）；`checkCrc` 两定理；`checkPacketLen` 的溢出/截断/尾随/成功表与 `checkPacketLen_ok_iff` 五定理；`validatePacket` 的 magic→version→format→reserved→config→长度→CRC 优先级、`bad_crc`、`ok_of_all`、`ok_iff` 十定理；`parseAndValidate` 串联模型与 `parseAndValidate_short_truncated`/`isOk_iff` 两定理。当时全工程 **16 个模块、232 条定理**（最新计数见上）。
- 测试：`yue-conformance/tests/frame_adapter_wire.rs` 新增 3 个测试——`read_header` 逐长度 0..25 先于所有字段返回精确 `Truncated` 且 26 字节畸形头仍可读出原始字段；完整 `magic → version → format → reserved → config → 长度 → CRC` 逐级短路顺序（含篡改 CRC 后的 `BadCrc` 期望/实际值）；声道数/采样率/每声道样本数三类配置不一致均返回 `ConfigMismatch`，该文件共 9 个测试；全仓共 **250 个 `#[test]`**（16 个一致性套件）。
- 文档：同步 `README.md`、`proofs/README.md`（补第 23 条踩坑）、`docs/proofs/THEOREMS.md`、`docs/specs/ADAPTER.md` 与 `docs/specs/PHYS.md` 的 Wire 82 条/232 条/250 测试与校验顺序模型边界。
- Lean：`Yue/Wire.lean` 此前扩展至 **54 条定理**（新增 26 条字节级精化）——`takeN_length_of_le`、`dropN_length`、`takeFieldLE_none_iff`/`takeFieldBE_none_iff`、`takeFieldLE_some_of_le`/`takeFieldBE_some_of_le`、`takeFieldLE_some_length`/`takeFieldBE_some_length`；`decodeFieldsLE_isSome_iff`/`decodeFieldsBE_isSome_iff`（字段流解码成功当且仅当字节数恰等于宽度和）、`decodeFieldsLE_none_of_length_ne`/`decodeFieldsBE_none_of_length_ne`、`decodeFieldsLE_none_of_short`/`decodeFieldsLE_none_of_long`/`decodeFieldsBE_none_of_short`/`decodeFieldsBE_none_of_long`、`decodeFieldsLE_some_spec`/`decodeFieldsBE_some_spec`；`yla1_header_widths_sum`、`yla1_header_bytes_eq_widths_sum`、`fieldOffsets_length`、`yla1_prefix_offsets_eq`/`yla1_header_offsets_eq`（前缀与含 CRC32 头部的累计偏移）；`parseYla1Header_none_of_short`、`parseYla1Header_isSome_iff`（至少 26 字节才成功）、`parseYla1Header_encode`（合法字段串后接任意负载时逐字段还原）。当时全工程 **16 个模块、204 条定理**（最新计数见上）。
- 测试：`yue-conformance/tests/wire_fields.rs` 新增 2 个字节级性质测试（300 组随机宽度/字节下小端与大端字段流仅当 `len == sum(widths)` 时接受，且输出值个数等于字段数；100 组随机 26 字节头逐长度 0..25 均返回精确 `Truncated`、逐字段按文档偏移读取且多余尾随字节不影响头部解析），该文件共 5 个测试；当时全仓共 **247 个 `#[test]`**（16 个一致性套件；最新计数见上）。
- 文档：同步 `README.md`、`proofs/README.md`（补第 22 条踩坑）、`docs/proofs/THEOREMS.md`、`docs/specs/ADAPTER.md` 与 `docs/specs/PHYS.md` 的当时 Wire 54 条/204 条/247 测试与字节级边界。
- Lean：新增 `Yue/Voice.lean` 并扩展至 66 条定理——语音池容量上限、严格更低优先级抢占、`pickVictim` 选键 `(priority, id)` 最小且不抢占同/更高优先级、被抢占者标为停止、虚拟化时无低优先级可抢占、`markStopped` 计数与 id 保持，`stop`/`revive` 状态机（命中返回、停止后不可复活、仅虚拟语音且池未满时可复活、复活保持 id/priority/frames 且活跃数恰加一、池满/非虚拟目标不变），以及 `start`/`stop`/`revive` 各自保持容量、id 唯一、id 新鲜三个不变量（`start_invariants`/`stop_invariants`/`revive_invariants`）；`proofs/README.md` 补第 20、21 条踩坑记录（全工程最新计数见上）。
- `yue-voice`：新增 `Pool::active_ids_into(&mut [u32]) -> Result<usize, usize>` 零堆分配活跃 id 查询：先检查容量，不足时返回 `Err(needed)` 且不修改缓冲区；成功时按存储顺序写入并返回写入数量。
- 测试：`yue-voice` 新增 2 个单测（`active_ids_into` 成功/容量不足不改缓冲；`stop`/`revive` 状态、容量与幂等边界，共 8 个），`yue-conformance/tests/voice_event.rs` 新增 2 个随机性质测试（100 组 × 500 次操作检查抢占仅在严格更低优先级、victim 为 `(priority, id)` 最小者、虚拟化时无低优先级、`active_ids_into` 与 `active_ids` 一致及容量不足不改写；100 组 × 500 次操作以 `BTreeMap` 预言机逐次核对 `start`/`stop`/`revive` 返回值、状态、计数、priority/frames 与活跃 id，共 4 个）。
- 规范：新增 `docs/specs/VOICE.md`（语音池状态、操作、6 条不变量、Lean 模型 66 条定理与边界、测试覆盖）；同步 `docs/proofs/THEOREMS.md`、`proofs/README.md`、`docs/positioning/SCOPE.md` 与 `README.md`。
- Lean：`Yue/Wire.lean` 此前扩展至 28 条定理——新增 C1 64 字节 ABI 布局模型：`encodeFieldsLE_length`、`abiV1Widths = [4,4,8,12,12,4,4,4,12]` 宽度和 64、`abiV1Bytes`、`fieldOffsets abiV1Widths = [0,4,8,16,28,40,44,48,52,64]`、`abiV1_decode_encode`（逐字段还原）、`abiV1_encode_length`、`leBytesAux_zero`、`fromLE_replicate_zero`、`fromLE_eq_zero_iff`、`leBytesAux_eq_zero_iff`（`reserved0`/`reserved1` 全零判定）；全工程 15 个模块、112 条定理（`proofs/README.md` 补第 19 条踩坑记录）。
- `yue-phys`：公开 `ABI_OFFSET_VERSION`/`ABI_OFFSET_FLAGS`/`ABI_OFFSET_FRAME`/`ABI_OFFSET_POSITION`/`ABI_OFFSET_NORMAL`/`ABI_OFFSET_ENERGY`/`ABI_OFFSET_MATERIAL_ID`/`ABI_OFFSET_RESERVED0`/`ABI_OFFSET_RESERVED1` 与 `ABI_FIELD_WIDTHS: [usize; 9] = [4,4,8,12,12,4,4,4,12]`，`decode_abi_impulse_v1` 改用常量定位各字段与保留区（错误变体与优先级不变）。
- 测试：`yue-conformance` 新增 `tests/phys_abi.rs`（4 个性质测试：偏移常量与 Lean 模型 `fieldOffsets` 一致、逐字段在其文档偏移处解码、拒绝分支覆盖全部畸形类别、拒绝优先级符合文档顺序）；全仓共 241 个 `#[test]`（16 个一致性套件）。
- C0 提交材料：新增 `docs/interop/yue-c0.md`（独立 C0 契约）、`docs/interop/README.md`（文件去向、issue/PR 草稿、提交前核对）、`interop/phys-c0/golden/impulse_{unit,delayed,double,silent,bad_normal}.jsonl`（与 conformance golden 逐字节一致）与 `interop/phys-c0/validate_c0.py`（仅 Python 3.11 标准库，`--self-test` 覆盖 4 个合法 golden 与 1 个拒绝用例）；**尚未向 PHYS-AUDIO 仓库实际提交 issue/PR**。
- 规范与集成文档：`docs/specs/PHYS.md` 当时增补 ABI 偏移常量、`phys_abi.rs` 与 Wire 28 条/112 条定理说明；同步 `docs/integration/PHYS-AUDIO.md`（PR 步骤指向 `docs/interop/` 与 `interop/phys-c0/`）、`docs/specs/ADAPTER.md`、`docs/proofs/THEOREMS.md`、`proofs/README.md`、`docs/positioning/SCOPE.md` 与 `README.md`。

- `yue-phys`（第 16 个 crate，M4 PHYS-AUDIO C1 离线桥）：零第三方依赖、`forbid(unsafe_code)`；手写最小 JSON 解析器与严格校验，公开 `PhysManifest`/`Impulse`/`AbiImpulseV1`/`CompareTolerance`/`CompareReport`/`PhysError` 与 `parse_manifest`/`verify_manifest_checksum`/`parse_events`/`parse_bundle`/`decode_abi_impulse_v1`/`render_impulses`/`compare_wav`；支持 `manifest.json`（含可选 `delay_samples`）、JSONL 事件、64 字节小端 ABI 笔试解码、48 kHz 单声道参考脉冲渲染（`energy=1 → Q31 0.25 → PCM16 8192`，同帧 `i64` 累加后饱和）与 WAV 固定延迟对齐/相对误差或 SNR 判据对拍。规范见 `docs/specs/PHYS.md`；第 17 个 crate `yue-abi` 提供安全 C ABI 导出（见 `docs/integration/PHYS-AUDIO.md`）。
- `yue-cli`：新增 `phys render <manifest.json> <events.jsonl> <out.wav>` 与 `phys compare <ref.wav> <cand.wav> [--delay-ref N] [--delay-cand N] [--rel X] [--snr-db X]`（不通过退出码 1）。
- 测试：`yue-phys` 新增 8 个单元测试；`yue-conformance` 新增 `tests/phys_c1.rs`（4 个：5 组 golden 与独立参考渲染逐样本对拍、逐用例约束、`bad_normal` 拒绝、`compare_wav` 延迟/损坏判据）与 `tests/golden/phys/{unit_origin,delayed,double,silent,bad_normal}/{manifest.json,events.jsonl}`（纯文本）；`yue-cli` 新增 `phys_render_and_compare_roundtrip`（13 个 CLI 测试）；`yue-conformance` 新增 `tests/wire_fields.rs`（3 个大端/小端字段级测试）与 `tests/external_backend.rs`（2 个测试示例后端，仅测试用）；`yue-codec::external` 新增 1 个模块文档 doctest；全仓当时共 237 个 `#[test]`。
- Lean：`Yue/Wire.lean` 当时扩展至 18 条定理——新增大端字节表 `beBytesAux`/`fromBE`、长度保持、`fromLE_append`/`fromBE_append`/`fromBE_reverse`、大端往返、`takeN`/`dropN` 切片还原、小端/大端字段切分与 `decodeFieldsLE_encode`/`decodeFieldsBE_encode` 字段串编解码精化、`yla1_prefix_widths_sum`；全工程 15 个模块（后续总数见上）。
- 规范与集成文档：新增 `docs/specs/PHYS.md`；更新 `docs/integration/PHYS-AUDIO.md`（区分“`yue` 侧离线桥 + golden 自测已实现”与“双方联合对拍/对方仓库 PR 待做”）、`docs/specs/ADAPTER.md`、`docs/proofs/THEOREMS.md`、`proofs/README.md`、`docs/positioning/SCOPE.md`、`README.md` 与 `scripts/check_repo.py`（`EXPECTED_CRATES` 加入 `yue-phys`）。

- `yue-codec`：新增 `lossy_wire` 模块，把 `YLA1` 固定头部拆成无状态纯函数与公开常量：`LOSSY_PREFIX_BYTES`/`LOSSY_HEADER_BYTES`、`LOSSY_OFFSET_*`、`LossyHeader`、`encode_prefix`/`encode_header`/`read_header`、`validate_magic`/`validate_version`/`validate_format`/`validate_reserved`/`validate_config`、`check_packet_len`（`checked_add` 处理溢出/偏短/偏长）与 `verify_crc`；`adapter` 改为按固定顺序复用这些函数，错误变体与报告优先级保持不变。新增 `impl<B: LossyBackend + ?Sized> LossyBackend for Box<B>` 透明委托。
- `yue-codec`：新增 `external` 模块（Cargo feature `external-backend`，空依赖、默认关闭）：外部格式号保留区间 `64..=255`（`ExternalFormat`/`is_external_format`）、`ExternalBackendFactory` 与 `open_encoder`/`open_decoder`（校验配置、工厂支持、返回实例的 config/format 一致后装配适配层）；不链接、不实现任何第三方编解码器。Makefile 与 CI 的 clippy/test/doc/MSRV 检查统一加 `--all-features`。
- 测试：`lossy_wire` 新增 4 个单元测试（固定偏移逐字节布局、字段往返、校验错误变体、长度边界与溢出）；`external` 新增 5 个单元测试（保留区间、工厂打开编解码端并按格式号 200 往返、非法/不支持配置预检、返回格式不符拒绝、`Box` 委托）；`yue-conformance` 新增 `tests/frame_adapter_wire.rs`（6 个用例：硬编码 26 字节头对拍、边界字段组合往返、每个头字节 × 3 掩码篡改拒绝且不改输出、所有截断与尾随字节精确错误、校验顺序优先级与 `u32::MAX` 载荷长度拒绝、长度纯函数边界表）；全仓共 219 个 `#[test]`。
- Lean：新增 `Yue/Wire.lean`（5 条定理）——`fromLE_leBytesAux_lt`（`x < 256^n` 的小端字节表往返）、`fromLE_leBytesAux_two`/`fromLE_leBytesAux_four`（16/32 位特例）、`yla1_prefix_bytes_eq`/`yla1_header_bytes_eq`（22/26 字段宽度）；全工程 15 个模块、89 条定理。
- 规范：`docs/specs/ADAPTER.md` 增补 `lossy_wire` 字节层纯函数、校验顺序、`Box` 委托与 `external-backend` 工厂骨架说明；同步 `THEOREMS.md`、`proofs/README.md`、`SCOPE.md` 与 `README.md`。
- `yue-codec`：新增 `adapter` 模块（M3 适配层）：`LossyBackend` trait（`encode_payload`/`decode_payload`/`conceal_payload`/`reset_state`、`format`、`config`）、`BackendError`、`LossyEncoder<B>`/`LossyDecoder<B>`（实现 `FrameEncoder`/`FrameDecoder`，负责 `YLA1` 26 字节容器头、32 位序号回绕、CRC32、错误阶段映射与失败不污染调用方缓冲），以及内置 `ImaAdpcmBackend`（IMA ADPCM 4-bit、每声道预测器/步长索引、跨帧状态、纯整数确定性、`ceil(sample_count/2)` 载荷字节）。`FrameError` 新增 `Backend { stage, code }` 与 `BackendStage::{Encode, Decode, Conceal}`。不实现 Opus 位流，不引入第三方运行时；规范见 `docs/specs/ADAPTER.md`。
- 测试：`yue-codec::adapter` 新增 11 个单元测试（载荷长度、静音精确往返、奇数样本补零、独立参考 nibble 对拍、逐帧往返、编码失败无副作用、解码错误映射与隔离、丢包补偿、`reset`、构造校验、截断/尾随拒绝）；`yue-conformance` 新增 `tests/frame_adapter.rs`（5 个用例：4 组独立 Python 参考 golden 码流与解码 PCM 逐字节对拍、60 组 Opus 类配置三帧正弦往返与 SNR 回归线、跨帧状态连续、丢包+篡改隔离、后端错误码/输出长度映射）；全仓共 204 个 `#[test]`。
- Lean：新增 `Yue/Adpcm.lean`（5 条定理）——`unpack_pack_even`、`unpack_pack_odd`（合法 nibble 打包/拆包往返）、`nextStepIndex_le_max`、`nextStepIndex_zero_low`、`nextStepIndex_max_high`（步长索引钳在 `[0, 88]`）；全工程 14 个模块、84 条定理。
- 规范：新增 `docs/specs/ADAPTER.md`（`YLA1` 线格式、后端 trait 契约、错误映射、IMA ADPCM 后端、形式化关系与测试覆盖）。

- `yue-codec`：新增 `frame` 模块（M3 接口层）：`FrameConfig`（采样率/声道数/每声道帧长，`opus_class` 支持 8/12/16/24/48 kHz 与 2.5/5/10/20/40/60 ms 预设）、`FrameEncoder`/`FrameDecoder` trait、`FrameInfo`、`FrameError`，以及纯 std 未压缩 PCM16 参考实现 `PcmFrameEncoder`/`PcmFrameDecoder`。`YFR1` 帧格式固定 26 字节头（魔数/版本/格式/配置/32 位序号/载荷长度/CRC32），载荷为小端交错 `i16`；序号 `u32::MAX` 后回绕，严格校验连续性；编码/解码/静音补偿失败时不修改输出缓冲、不推进序号；`conceal_into` 为丢失帧追加静音并推进期待序号。本实现不实现 Opus 位流或有损压缩，规范见 `docs/specs/FRAME.md`。
- 测试：`yue-codec::frame` 新增 8 个单元测试（CRC32 已知向量、配置校验与 `opus_class` 预设、逐帧往返、编码错尺寸/坏 CRC/乱序无副作用、畸形头部、静音补偿、`reset`/起始序号/`u32::MAX` 回绕）；`yue-conformance` 新增 `tests/frame_codec.rs`（2 个用例：60 组 Opus 类配置随机往返、随机丢包补偿与逐包篡改拒绝）；全仓共 188 个 `#[test]`。
- Lean：新增 `Yue/Frame.lean`（4 条定理）——`splitFuel_flatten`、`splitFrames_flatten`（固定帧长分块拼接往返）、`nextIndex_step`、`nextIndex_wraps`（32 位帧序号不提前回绕、最大后归零）；全工程 13 个模块、79 条定理。
- `yue-bank`：新增远端对象存储模块 `remote`：`ObjectBackend` 传输抽象（`get` / `contains` /
  `put`）、`RemoteStore<B>`（`push_object` / `pull_object` / `push_manifest` / `pull_manifest` /
  `verify_remote_manifest`，拉取重算 SHA-256 后才写入本地、推送前本地校验、按哈希去重统计
  `TransferReport`）、`RemoteError`、`PushOutcome`、`PullOutcome`，以及纯 std 的 HTTP/1.1 后端
  `HttpRemote`（对象路径 `<prefix>/objects/<前2位>/<其余62位>`，GET/HEAD/PUT，Bearer 令牌，
  默认 10 秒超时与 64 MiB 响应体上限，拒绝 chunked/重定向/非法头与超限响应）。HTTP 为明文，
  安全边界见规范。
- `yue-cli`：新增 `remote push <root> <url> <manifest>`、`remote pull <root> <url> <manifest>`、
  `remote check <url> <manifest>` 子命令，仅接受 `http://host[:port][/prefix]`，可选环境变量
  `YUE_REMOTE_TOKEN` 作为 Bearer 令牌。
- 测试：`yue-bank::remote` 新增 7 个单元测试（回环 mock HTTP 服务器：带令牌的清单推拉往返与去重、
  损坏/缺失远端对象拒绝落盘、远端清单哈希/字节数校验、本地损坏对象拒绝上传、HTTP 401/409/
  超限/非法配置、本地或远端已存在时跳过网络、直接后端读写与冲突）；`yue-cli` 新增 2 个端到端测试；
  全仓共 178 个 `#[test]`。
- Lean：新增 `Yue/Remote.lean`（4 条定理）——`casLookup_put_preserve_some`、
  `casLookup_pull_some`、`casLookup_pull_none_mem`、`casLookup_pull_present`：远端拉取不覆盖
  本地已有键、远端有且清单包含时拉取后本地必存在该键；全工程 12 个模块、75 条定理。
- 规范：新增 `docs/specs/REMOTE.md`（分层、对象布局与 HTTP 契约、推拉语义、错误模型、安全边界、
  CLI、形式化模型关系与测试覆盖）。
- `yue-bank`：新增流式 `Sha256`（`new` / `update` / `finalize`，内部固定缓冲不分配）；
  `sha256` 改为其一次性封装，任意分块与一次性结果一致。
- `yue-bank`：新增 `hmac_sha256`（RFC 2104，零堆分配，超过 64 字节密钥先哈希）、
  `verify_hmac_sha256`（固定 32 字节常数时间比较）与 `SignatureError`。
- `yue-bank`：新增 `ManifestSignature`（`sign` / `verify` / `to_text` / `parse`）与
  `MANIFEST_SIG_DOMAIN` / `MANIFEST_SIG_HEADER`：对
  `"yue.manifest.v1\n" || key_id || "\n" || Manifest::to_text()` 做 HMAC-SHA256，
  三行文本格式 `yue-manifest-signature-v1` / `key-id` / `tag`；空密钥、非法 key id、未知版本与
  多余内容均拒绝；改动清单字段、key id 或标签都会使验证失败。
- `yue-cli`：新增 `sign <manifest> <key-id> <key-file> <sig-out>` 与
  `verify-signature <manifest> <sig-file> <key-file>` 子命令。
- 测试：`yue-bank` 新增 5 个单元测试（流式 SHA-256 分块对拍、RFC 4231 HMAC 用例、标签篡改、
  签名往返/篡改、解析校验），`yue-cli` 新增 2 个端到端测试；全仓共 169 个 `#[test]`。
- Lean：新增 `Yue/Auth.lean`（4 条定理）——常数时间标签比较失配累加器的清零当且仅当序列相等、
  `verifyTag` 等价性与自比较归零；全工程 11 个模块、71 条定理。
- 规范：新增 `docs/specs/AUTH.md`（HMAC-SHA256 构造、规范消息、签名文本格式、API/CLI、安全边界）。
- `yue-graph`：新增 `ResampleMode::{ZeroOrderHold, PolyphaseFir}`、`compile_exec_with_resampling`、
  `Executor::prepare_with_resampling` 与 `Executor::resample_mode`，把 `yue-resample` 多相 FIR
  接入异速率边重采样与 PDC：源块增量送入每边 `Resampler::process_into`，前瞻 `half` 源样本换算为
  目的域延迟 `delayDst = ceil(half*dst_rate/src_rate)` 并计入到达时刻/补齐，目的全局样本取
  `y[k - delayDst]`（`k < delayDst` 为 0）；`fresh` 暂存与 `pending` 固定环形队列在 prepare 阶段
  一次分配，`process_block` 热路径零堆分配；同速率边不插重采样器；比例/系数表超限在编译/配置阶段
  返回 `ExecError::Resample { node, input, error }`，运行期队列不变量失效返回 `ExecError::ResampleUnderrun`。
  默认 `compile_exec` / `Executor::prepare` 仍为确定性零阶保持，兼容既有输出。
- `yue-graph` 新增 7 个 FIR/PDC 单元测试（延迟与补齐、单边与独立 `Resampler + delayDst` 逐样本对拍、
  整块/逐块一致、同速率直通、比例超限拒绝、FIR 并行路径 PDC 对齐、最大 2048 相位上采样）；
  `yue-conformance` 新增 40 组固定种子随机多速率 FIR DAG 分块一致性测试。全仓当时共 162 个 `#[test]`（后续增量见上）。
- Lean：`Yue.Resample` 新增 `ceilDivR_add_ge`（`ceil` 次可加性）与 `outCount_latency_gap`
  （FIR 边延迟取整后已产出输出足以消费的整数依据），模块共 12 条定理；全工程当时共 67 条（后续增量见上）。
- `yue-resample`（第 15 个 crate）：新增 Q31 定点、有理速率多相 FIR 重采样器
  `Resampler`（`new` / `with_half_len` / `output_capacity` / `process_into` / `flush_into` /
  `reset` / `latency_input_samples`）与 `ResampleError`。窗函数 sinc + Blackman 窗系数在构造时
  用固定泰勒级数 `sin_pi` 生成（不调用平台 libm），每相位系数和调整到恰为 `ONE`；输出位置
  `q = floor(n*down/up)`、相位 `r = (n*down) mod up`；`i128` 累加、舍入并饱和到 `[-ONE, ONE]`；
  环形输入历史固定 `2*half_len+1`，`process_into`/`flush_into` 热路径不分配，输入/输出/缓冲
  预检失败不改状态；`flush_into` 输出数恰为 `ceil(L*up/down)`。
- 规范：新增 `docs/specs/RESAMPLE.md`（比例语义、确定性系数设计、流式/预检/错误语义、测试覆盖与未证边界）。
- Lean：`Yue.Resample`（10 条初始定理）——相位 `< up`、相位/中心零点、`center*up + phase = n*down` 分解、
  中心单调、相位周期 `up`、中心每周期前进 `down`、总输出数 `ceil(len*up/down)` 的零值/单调/`down=1` 特例。
- `yue-resample` 新增 12 个单元测试，`yue-conformance` 新增 `resample_stream.rs`（36 组随机比例/分块对拍），
  全仓当时共 162 个 `#[test]`（9 个随机化一致性套件 + 8 个 CLI 端到端用例；后续增量见上）。
- `yue-graph`：新增多速率 + PDC 图执行器（`crates/yue-graph/src/exec.rs`）：
  `Rate`、`Op`（`Source`/`Gain`/`Mix`）、`ExecNode`、`compile_exec`、`ExecCompiled`、
  `ExecError`、`Executor`。节点延迟按自身采样率计并由延迟线真实执行；跨速率到达时刻向上取整，
  PDC 补齐到目的节点最大值；边重采样为确定性零阶保持（明确非高质量抗混叠）；块按
  `ceil(t*n/d)` 切分并跨块保持状态；`Executor::prepare` 一次分配，`process_block` 热路径
  无堆分配并直接调用 `yue_mix::mix_into`；输入预检失败不推进 `base_pos`。
- `yue-graph`：`compile` 与 `compile_exec` 均在编译期拒绝超过 `MAX_VOICES`（64）的总线扇入，
  新增 `GraphError::TooManyInputs` / `ExecError::TooManyInputs`。
- 规范：新增 `docs/specs/GRAPH.md`（多速率块划分、延迟/PDC、零阶保持、零分配执行与证明边界）。
- Lean：`Yue.Graph`（10 条定理）——PDC 补齐列表对齐（`padList_aligns`）、最大界、
  `ceil` 样本计数零值/单调/块长为零/相邻块长度可加（望远镜恒等式）。
- `yue-graph` 新增 13 个执行器/扇入单元测试，`yue-conformance` 新增 2 个随机化图执行器分块一致性测试（全仓共 141 个 `#[test]`）。
- `yue-bank`：新增本地内容寻址存储 `LocalStore`（`crates/yue-bank/src/store.rs`）：
  `objects/<前2位>/<其余62位>` 布局、`put` 暂存后原子改名且已存在时校验不覆盖、
  `get`/`verify_object` 读回重新计算 SHA-256、`verify_manifest` 核对清单字节数、
  `verify_all` 扫描并拒绝非法命名；新增 `StoreError`、`StoredObject`。
- `yue-cli`：新增 `store put|get|check|verify` 子命令；新增 2 个真实进程端到端测试。
- 规范：新增 `docs/specs/STORE.md`（本地 CAS v0 布局、语义与边界）。
- Lean：`Yue.Bank`（6 条定理）——本地 CAS 键值模型的缺失键写入、已存在键不覆盖、
  其他键不受影响、幂等、条目数上界、无重复键保持。
- `yue-bank` 新增 10 个存储测试（全仓共 126 个 `#[test]`）。
- `yue-mix`：`mix_into` / `mix_slice_into`（零堆分配，写入调用方缓冲区）、`MixError`、`MAX_VOICES = 64`。写入前校验严格递增 `id`、路数上限与 Q31 范围，失败时不改动 `out`；固定种子 200 组与 `mix`/`mix_slice` 逐样本对拍。
- Lean：`Yue.Time`（5 条定理）——小节边界样本号模型 `sampleAtBar` 的单调性、严格递增、`barOfSample (sampleAtBar b) = b` 等。
- Lean：`Yue.Rle` 初版 4 条定理——`spanEq` 剩余不增长与还原性质，列表级 `expand (runs xs) = xs` 往返（后续扩展至 33 条，最新计数见上）。
- `yue-core::pack`：`pack_trits` / `unpack_trits`（5 trit/byte，拒绝 `>= 243` 与 trit `>= 3`），`ParamFrame`（12×8×32×5 混合进制参数帧，`encode` / `decode` 拒绝 `>= 15360` 的保留码位），`PackError`。
- Lean：`Yue.Pack` 新增 4 条定理（参数帧 14 bit 容量界、编码值域、四字段往返、任意合法码位解出的字段界）。
- `yue-mix` 新增 7 个测试、`yue-core::pack` 新增 6 个测试、`yue-bank::store` 新增 10 个测试（全仓共 126 个 `#[test]`）。

### 变更

- `decode_rle` 的字节层长度校验更严格：记录区长度必须是 4 的倍数，拒绝任何尾随残字节（旧行为会忽略不足一条记录的尾部字节）。
- 同步 `docs/specs/MIXING.md`、`docs/specs/GRAPH.md`、`docs/specs/RESAMPLE.md`、`docs/specs/AUTH.md`、`docs/specs/REMOTE.md`、`docs/specs/TIME.md`、`docs/specs/PACKING.md`、`docs/specs/STORE.md`、`docs/proofs/THEOREMS.md`、`proofs/README.md`、`README.md`：新接口、75 条定理与未建模边界。
- 参数帧字段名统一为设计稿的「音级 12 × 八度 8 × 力度 32 × 奏法 5」。
- `mix`/`mix_slice` 仍为离线分配接口；零分配入口已可用，M2 图执行器已通过 `mix_into` 接线。
- `yue-bank` 清单真实性：`ManifestSignature` 使用对称密钥 HMAC-SHA256，仅覆盖清单规范文本与 key id；不提供公钥可验证性、不可否认性、防重放或密钥管理。
- M2 图执行器提供 `Source`/`Gain`/`Mix`，保留默认零阶保持边，并可通过 `ResampleMode::PolyphaseFir` 使用多相 FIR 边重采样与联动 PDC；更多算子/调度、真实回调基准以及是否把 FIR 设为默认模式仍在路线图中。

## [0.1.0] - 2026-12-09

M0：可验证的音频底座。

### 新增

- **14 个 crate**：`yue-core`、`yue-pcm`、`yue-time`、`yue-filt`、`yue-fft`、`yue-codec`、`yue-graph`、`yue-mix`、`yue-voice`、`yue-event`、`yue-bank`、`yue-doctor`、`yue-cli`、`yue-conformance`。
- **Q1.30 定点**：`Q31`、饱和加、Q31 增益、i16 映射、`is_no_clip`/`clip`。
- **PCM**：i16 ↔ f32、量化、XorShift32 确定性抖动、三角 dither、μ-law。
- **时间**：有理数速度、小节/拍/分拍 → 样本（ceil 语义）、样本 → 小节。
- **滤波**：Biquad（转置直接 II 型）、稳定三角形判据、RBJ 低通、单极点。
- **FFT**：DFT/IDFT、迭代基 2 FFT、`ifft` 共轭技巧、FFT 卷积与直接卷积对拍。
- **编码**：16-bit PCM WAV 读写、`YRL1` RLE 编码。
- **图**：Kahn 拓扑排序、环检测、到达时刻传播、PDC 补齐、总延迟。
- **混音**：按 `id` 升序、`i64` 累加、出口饱和、分段一致。
- **语音池**：虚拟化、严格低优先级抢占、活动/虚拟计数。
- **事件**：4 状态 × 3 命令穷举转移。
- **内容身份**：自带 SHA-256（NIST 向量通过）、清单解析、去重率。
- **诊断**：三值链路、第一处非 `Active`、原因码、`explain`。
- **CLI**：`hash` / `info` / `render` / `doctor`。
- **Lean 4 证明**：5 个模块、26 个定理（`proofs/`），无 `sorry`、无自定义 `axiom`。
- **测试**：101 个（含 7 个随机化一致性套件、6 个 CLI 端到端用例）。
- **CI/治理**：fmt、clippy、test、doc、Lean、仓库策略检查；CODEOWNERS、PR 模板、ADR。

### 已知缺口

- `mix`/`mix_slice` 返回 `Vec`，是离线 API，不是硬实时接口（M2 改 `mix_into`）。
- 主混音是 Q31，但滤波/FFT 仍是浮点，未定点化。
- Lean 定理只覆盖整数抽象，**没有** f32/Q31 精化证明。
- 与 PHYS-AUDIO 只定义 C0 数据契约，C1 对拍未开始。
- 未做 fuzz/sanitizer；随机化测试是固定种子属性测试。
- 未发布到 crates.io。

### 安全

- 所有 crate `#![forbid(unsafe_code)]`；零运行时第三方依赖。
- WAV/清单解析返回 `Result`，不 panic；SHA-256 用 NIST 向量校验。
