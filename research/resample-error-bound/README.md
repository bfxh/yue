# 多相 FIR 解析误差界（独立 Lean 4 工程）

[先行规格](SPEC.md) · [仓库定理清单](../../docs/proofs/THEOREMS.md) · [Rust 规范](../../docs/specs/RESAMPLE.md)

本目录固定 Lean 4.36.0 和 Mathlib v4.36.0（提交 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`）。与 `../../proofs` 没有导入关系，也不改 Rust 公共 API、依赖或 CI。模型对应 `50b0396` 加上本次 [流计数边界修复](../../crates/yue-resample/src/lib.rs)，命名空间 `Fir`。

## 复核

在仓库根进入本目录。需要能运行固定版本 `lake`、Python 3.11+ 和本仓库的 Rust 工具链；首次准备 Mathlib 需要联网。清单已锁定依赖，不必运行 `lake update`。

```sh
cd research/resample-error-bound
lake exe cache get Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv Mathlib.Analysis.SpecialFunctions.ExpDeriv Mathlib.Analysis.Calculus.MeanValue Mathlib.Analysis.Complex.Trigonometric Mathlib.Tactic.Linarith Mathlib.Tactic.FieldSimp Mathlib.Tactic.Ring Mathlib.Tactic.Positivity Mathlib.Tactic.NormNum Mathlib.Tactic.GCongr Mathlib.Tactic.LinearCombination Mathlib.Tactic.FunProp Mathlib.Analysis.Calculus.Deriv.MeanValue Mathlib.Algebra.BigOperators.Intervals
lake build
python audit.py
python verify.py
python bank_source.py --check
```

也可用 `lake exe cache get` 下载全部缓存。`audit.py` 读取本目录 Lean 源，检查禁用占位、显式公理等，再由 Lean 对每个公开定理打印传递公理依赖。当前 689 条，只有 `propext`、`Classical.choice`、`Quot.sound`。这不是 Rust 或 Mathlib 的逐文件形式审计。

| 阶段 | 独立构建 | 独立数值对拍 | 主要结论 |
| --- | --- | --- | --- |
| M1 | `lake build Fir.M1 Fir.ZeroPhase` | `python verify.py M1` | [单元误差](Fir/M1.lean)；[有限和比较](Fir/Dirichlet.lean) 与 [零相位闭式界](Fir/ZeroPhase.lean) |
| M2 | `lake build Fir.M2` | `python verify.py M2` | [窗、频移、相位斜率](Fir/M2.lean) |
| M3 | `lake build Fir.M3` | `python verify.py M3` | [有理调度、折叠及归一化边带](Fir/M3.lean) |
| M4 | `lake build Fir.M4` | `python verify.py M4` | [生成器](Fir/Generator.lean)、[舍入](Fir/Quantize.lean)、[表补偿](Fir/Table.lean)、[最终输出](Fir/M4.lean) |
| 逐操作预算 | `lake build Fir.PrototypeError` | `python verify.py ROUND` | 从基础舍入假设推导具体上界 |
| 量化表证书 | `lake build Fir.Halfband` | `python verify.py CERT` | 48 kHz → 24 kHz 两段连续频带及输出 |
| 44.1 ↔ 48 kHz | `lake build Fir.Downsample Fir.Upsample Fir.Images` | `python verify.py RATE` | 全相位整数自相关证书和归一化边带 |
| 最近偶数 | `lake build Fir.Even` | `python verify.py B64` | 有限 binary64 投影与具体 M4 界 |
| 中心余量 | `lake build Fir.NoClamp` | `python verify.py CENTER` | 所有相位无夹取、两种 DC 参考 |
| 环形与定宽链 | `lake build Fir.Pipeline Fir.Control` | `python verify.py TRACE` | 分块、触发时间、每项定宽输出 |
| 频谱叠加 | `lake build Fir.WideStream` | `python verify.py WIDE` | 相干、正交及瞬态边缘 |
| 任意比率端到端 | `lake build Fir.Design` | `python verify.py DESIGN` | 从生成表到最终多音误差能量 |
| 任意连续频带证书 | `lake build Fir.Certificate` | Rust `yue-resample` 证书测试 | 通用整数功率判据、余弦覆盖与全相位连续界 |
| 一般行紧复误差界 | `lake build Fir.ComplexBound` | 研究工程 Lean 证明 | 任意 `u>0` / `u>1` 非对称行的相位分离复误差界 |
| 连续覆盖有理扫描 | `lake build Fir.RatioCover` | 研究工程 Lean 证明 | Rust `best_ratio_above` / `pass_cover` / `stop_cover` 的精确整数公式、通带/阻带仿射余弦覆盖与整表聚合 `certificate_pass_rows_ratio` / `certificate_stop_rows_ratio` |
| 频带量化有理模型 | `lake build Fir.RatioQuantize` | 研究工程 Lean 证明 | `quantize_pass_ceil` / `quantize_stop_floor` 的精确有理网格模型、修正循环不动点与端到端频带证书 |
| 斜率误差界整数模型 | `lake build Fir.RatioSlope` | 研究工程 Lean 证明 | `error_bound_num` / `minimum_slope` 的整数模型、`minimumSlope` 与误差分子存在性等价、`errorBoundNum_sound` 实数关系、`minimumSlope_le_four` 上界与免斜率假设的端到端通带证书 |
| 斜率阈值二分搜索 | `lake build Fir.RatioSearch` | 研究工程 Lean 证明 | `searchMin` 带燃料二分搜索、`slopeOKB` 单调性与 `required_slope` 最小阈值，以及由搜索结果给出的端到端通带证书 |
| 纹波/阻带阈值二分 | `lake build Fir.RatioThreshold` | 研究工程 Lean 证明 | `RippleOK` / `StopOK` 的布尔判定与单调性、`required_ripple_den` / `required_stop_den` 带燃料二分的最小阈值，以及由模型输出给出的整表通带/阻带端到端证书 |
| binary64 位级比较模型 | `lake build Fir.F64Cmp` | 研究工程 Lean 证明 | `F64Bits` 非负有限位模式、`cmpNonnegF64_eq_exact` 逐分支证明 `cmp_nonneg_f64` 位级算法等于精确交叉相乘比较、`leF64_eq_true_iff` 给出 `le_f64` 布尔语义 |
| f64 容差阈值模型 | `lake build Fir.RatioFloatThreshold` | 研究工程 Lean 证明 | `rippleOKBF64` / `stopOKBF64` / `slopeOKBF64` 接入位模式容差，`requiredRippleDenF64Model_leastOK` / `requiredStopDenF64Model_leastOK` / `requiredSlopeF64Model_leastOK` 最小阈值，以及三条 `certificate_*_f64` 端到端整表通带/阻带证书 |
| `phases_can_meet_spec` 剪枝模型 | `lake build Fir.RatioPrune` | 研究工程 Lean 证明 | 建模 `phases_can_meet_spec` 的 `half_len` 剪枝：量化频带、f64 纹波/斜率/阻带阈值选择、对称行分支与逐相 `PreparedPower` 检查，证明可行证书必过剪枝 `phasesCanMeetSpecModel_true_of_feasible`，以及剪枝返回 `false` 排除所有可行证书的 `phasesCanMeetSpecModel_false_imp_not_feasible` |
| 驱动到剪枝桥接 | `lake build Fir.RatioPruneBridge` | 研究工程 Lean 证明 | 顶层 `certifyWithModeRowsEstimate` 成功且输出阈值满足请求容差时推出 `PruneFeasible` 与 `phasesCanMeetSpecModel = true`，并修正 `stop_b` 为 Rust 的 `r-d` 约定 |
| `covers_spec` 布尔镜像与剪枝闭包 | `lake build Fir.RatioCovers` | 研究工程 Lean 证明 | `SpecCheckModel`/`specCheckOK` 镜像 `ContinuousCertificate::check_spec` 五项比较；`pruneFeasible_of_specCheck` / `phasesCanMeetSpecModel_true_of_specCheck` 由覆盖检查推出可行与通过剪枝，量化覆盖引理自动填充频带覆盖字段 |
| `min_verified_half_len` 扫描循环 | `lake build Fir.RatioHalfSearch` | 研究工程 Lean 证明 | `halfSearchModel` / `minVerifiedHalfModel` 建模 `1..=128` 扫描，返回首个同时通过剪枝与验证的候选 `halfSearchModel_some_iff` / `minVerifiedHalfModel_some_spec`，失败刻画 `halfSearchModel_none_iff`，并证明剪枝可靠时与无剪枝扫描结果一致 `minVerifiedHalfModel_eq_unpruned_of_sound` 及具体实例化 `minVerifiedHalfModel_phasesCanMeetSpecModel_eq_unpruned` |
| `min_verified_half_len` 具体验收闭环 | `lake build Fir.RatioMinHalf` | 研究工程 Lean 证明 | `specAcceptModel` 把逐候选验收具体化为 `certifyWithModeRowsEstimate` 成功且 `specCheckOK` 五项全过；`specAcceptModel_true_imp_phasesCanMeetSpec` 证明验收必过剪枝，`minVerifiedHalfSpecModel_some_spec` / `minVerifiedHalfSpecModel_none_iff` 刻画具体扫描的首个接受候选与无候选分支，`minVerifiedHalfSpecModel_eq_unpruned` 证明剪枝不改变最小验证半长 |
| `ContinuousCertificate` 完整字段与 `check_spec` 位级比较 | `lake build Fir.RatioCertStruct` | 研究工程 Lean 证明 | `RatBound` / `ContinuousCertificateModel` / `CertifiedStopbandModel` / `DesignSpecModel` 建模证书与设计规格完整字段；`checkSpecModel` 镜像 `check_spec` 五项比较；`checkSpecModel_passbandCovered_eq_true_iff`、`checkSpecModel_rippleOk_eq_true_iff`、`checkSpecModel_complexOk_eq_true_iff`、`checkSpecModel_stopbandCovered_eq_true_iff`、`checkSpecModel_stopbandAmplitudeOk_eq_true_iff` 逐项接到 `leF64` / `geF64` 交叉相乘不等式，`checkSpecModel_allOk_eq_true_iff` 给出五项全过的完整刻画 |
| 无阻带路径与可选阻带驱动 | `lake build Fir.RatioOptionalStop` | 研究工程 Lean 证明 | `certifyWithModeRowsEstimateOptional` 建模 `stopband = None` 时跳过阻带量化/估计/准备/最大化，`certifyWithModeRowsEstimateOptional_some_eq` 证明 `some` 分支与旧驱动定义相等；`certifyWithModeCore_stopQ_none_of_none_ok` / `certifyWithModeRowsEstimateOptional_none_stopQ` 证明无阻带成功结果 `stopQ = none`；`certifyWithModeRowsEstimateOptional_certificate` 给出通带整表 `WithinPass` 及可选阻带幅度界 |
| 系数表生成与 `CoefficientsTooLarge` 跳过 | `lake build Fir.RatioBuild` | 研究工程 Lean 证明 | 建模 `validate_count` / `MAX_COEFFICIENTS` 与 `CoefficientsTooLarge` 跳过分支；`validateCountModel_eq_some_iff` / `coefficientsTooLarge_eq_true_iff` / `coeffCountModel_le_maxCoefficients`；`rowsOfFlat` 把扁平系数切成 `u` 个 `2*K+1` 相行（`rowsOfFlat_length` / `rowsOfFlat_rowAt` / `rowsOfFlat_row_length`）；`halfSearchWithSkip_eq_of_skip_false` 证明窗口内跳过永不触发时与原扫描一致，`minVerifiedHalfFlatModel_eq_minVerifiedHalfSpecModel` 与 `minVerifiedHalfFlatModel_some_spec` 推到成功首个候选的跳过/剪枝/验收/证书见证 |
| 证书实数语义与端到端声音性 | `lake build Fir.RatioSpecSound` | 研究工程 Lean 证明 | 定义 `F64Bits.valueReal` / `RatBound.valueReal` 与 `f64Bits_le_valueReal_iff` / `f64Bits_ge_valueReal_iff` / `ratBound_valueReal_le_f64_iff` / `f64Bits_le_valueReal_iff_rat`，由 `checkSpecModel_allOk_real_bounds` 把五项位比较化为规格实数值界；`certificateOfCore_wellFormed` 推出证书字段合法，`symmetricRow_eq_true_iff` 桥接布尔与解析对称行，`rippleBound_self_ok` 证纹波界多项式条件，`certifyWithModeCore_facts` / `certifyWithModeRowsEstimateOptional_facts` 提取驱动成功事实；`certificateOfCore_passband_sound` / `certificateOfCore_stopband_sound` 证解析通带与阻带响应界，`certificateOfCore_checkSpec_sound` 给出可选阻带驱动成功并通过 `checkSpecModel` 时整表响应满足 binary64 规格的端到端结论 |
| 子区间模式与 `certify_with_mode` 模式分派 | `lake build Fir.RatioSubset` | 研究工程 Lean 证明 | 定义 `quantizePassFloor` / `quantizeStopCeil`、`CoverModeModel`、`quantizePassMode` / `quantizeStopMode`、`passEstimateEnd` / `stopEstimateStart` 与 `certifyWithModeRowsEstimateMode`；证明 `gridCeil_le_bandHalf` / `gridFloor_le_bandHalf`、`quantizePassFloor_eq_some_iff` / `quantizeStopCeil_eq_some_iff`、`quantizePassFloor_sound` / `quantizeStopCeil_sound`；证明量化频带解析声音性 `certificateOfCore_quantized_passband_sound` / `certificateOfCore_quantized_stopband_sound`、子区间驱动声音性 `certifyWithModeRowsEstimateSubset_none_sound` / `certifyWithModeRowsEstimateSubset_some_sound`、`checkSpecModel` 升级定理 `certifyWithModeRowsEstimateSubset_checkSpec_sound`，以及 `requestCovering` 归约 `certifyWithModeRowsEstimateMode_requestCovering_none_driver` / `certifyWithModeRowsEstimateMode_requestCovering_some_driver` |
| binary64 频带桥接与模式证书端到端声音性 | `lake build Fir.RatioF64Mode` | 研究工程 Lean 证明 | 以 `F64Bits.bandPair` 把 `DesignSpecModel` 的 binary64 频带转成 `(scaled, 2^1074)` 有理频带，证明 `f64Band_passCeil_covers` / `f64Band_stopFloor_covers` 与最小/最大网格点 `f64Band_passCeil_least` / `f64Band_stopFloor_greatest`；定义返回 `(passN, stopN, res)` 的完整驱动 `certifyWithModeCertificate`，提取成功事实 `certifyWithModeCertificate_requestCovering_facts`，并把模式分派、`certificateOfCore` 与 `checkSpecModel` 组合为 `certificateOfMode_requestCovering_sound` / `certificateOfDesignSpec_f64_requestCovering_sound` / `certificateOfDesignSpec_f64_noStop_sound` 端到端整表频响界 |
| `design_verified` 标准档位候选与端到端声音性 | `lake build Fir.RatioDesign` | 研究工程 Lean 证明 | 建模 `QualityModel` / `defaultHalfModel` / `planQualityHalfModel` 与按 `half_len` 去重的 `qualityCandidatesModel`，证明合法比例域下 `plan_quality` 必有确定半长且四档半长单调（`qualityHalfModel_order` / `planQualityHalfModel_eq_some`）、候选有序并覆盖四档且半长在 `1..=128`（`qualityCandidatesModel_sorted` / `qualityCandidatesModel_mem_spec` / `qualityCandidatesModel_covers` / `qualityCandidatesModel_bounds`）；建模首个验收扫描 `searchFirstAccept` / `designVerifiedModel`，证明成功候选是首个被完整覆盖证书与 `checkSpecModel` 验收的档位且最小（`searchFirstAccept_none_iff` / `searchFirstAccept_some_min` / `designVerifiedModel_some_accept` / `designVerifiedModel_some_min` / `designVerifiedModel_none_iff` / `designVerifiedModel_some_iff_exists` / `designVerifiedModel_some_range`），成功返回的阻带网格不越界（`designVerifiedAcceptModel_stopN_le`），并端到端推出真实通带/阻带频响界（`designVerifiedModel_sound`） |
| `diagnose_verified` 与 `min_verified_half_len` 诊断/扫描闭环 | `lake build Fir.RatioDesignDiag` | 研究工程 Lean 证明 | 建模 `VerificationResultModel` / `verifySpecModel` 并证明 `accepted()` 等价于覆盖验收模型（`verifySpecModel_accepted_eq_true_iff` / `attemptOfCandidate_accepted_eq_true_iff`）；建模 `VerifiedAttemptModel` / `diagnoseAttemptsModel` / `diagnoseVerifiedModel`，证明诊断列表长度等于候选数且不超过四档、按半长有序覆盖四档（`diagnoseAttemptsModel_length` / `diagnoseAttemptsModel_length_le_four` / `diagnoseAttemptsModel_sorted` / `diagnoseAttemptsModel_bounds` / `diagnoseAttemptsModel_covers_half`），`diagnose_verified().accepted` 等价于 `design_verified` 存在成功选择且成功档位有被接受诊断记录（`diagnoseVerifiedModel_accepted_eq_true_iff` / `diagnoseVerifiedModel_accepted_iff_designVerifiedModel_some` / `diagnoseVerifiedModel_accepted_iff_designVerifiedModel_ne_none` / `diagnoseVerifiedModel_has_accepted_attempt` / `designVerifiedModel_some_imp_diagnose_attempt`）；定义 `designToPruneSpec`、`coverAcceptModel` 与 `minVerifiedHalfCoverModel` / `minVerifiedHalfCoverUnprunedModel` 建模 `min_verified_half_len` 扫描，证明成功首个性、无解刻画、剪枝可靠时与无剪枝一致、返回值不大于标准 `design_verified` 半长，以及成功扫描的完整覆盖驱动与真实频响界（`minVerifiedHalfCoverModel_some_spec` / `minVerifiedHalfCoverModel_none_iff` / `minVerifiedHalfCoverModel_eq_unpruned_of_sound` / `minVerifiedHalfCoverUnprunedModel_some_spec` / `minVerifiedHalfCoverUnprunedModel_none_iff` / `minVerifiedHalfCoverUnprunedModel_some_le_designVerified_some` / `minVerifiedHalfCoverModel_some_le_designVerified_some` / `minVerifiedHalfCoverModel_some_sound`） |
| 剪枝可行性与 `min_verified_half_len` 可靠性闭环 | `lake build Fir.RatioPruneCover` | 研究工程 Lean 证明 | 定义 `designToPruneSpec` 的容差 well-formedness 与合法通带转换 `designToPruneSpec_wellFormed` / `designToPruneSpec_validPass`；证明覆盖模式完整驱动成功、`checkSpecModel` 五项全过且行长度合法时直接构造 `PruneFeasible`（`pruneFeasible_of_designCheck`），并推出任意 `DesignVerifiedAcceptModel` 候选自动通过 `phasesCanMeetSpecModel`（`phasesCanMeetSpecModel_true_of_designAccept`）；由此在合法输入上证明剪枝扫描等于无剪枝扫描（`minVerifiedHalfCoverModel_eq_unpruned_of_legal`）、无解等价（`minVerifiedHalfCoverModel_none_iff_unpruned_of_legal`）、标准 `design_verified` 成功时自定义扫描成功且半长不超过标准半长（`minVerifiedHalfCoverModel_some_le_designVerified_some_of_legal`），以及剪枝无解推出标准设计无解（`designVerifiedModel_none_of_minVerifiedHalfCoverModel_none`） |
| 扁平系数表与 `min_verified_half_len` 完整扫描 | `lake build Fir.RatioFlatCover` | 研究工程 Lean 证明 | 证明长度满足 `u*(2K+1)` 的扁平表在 `with_half_len` 分配模型中切成 `rowsOfFlat` 相行（`withHalfLenRowsModel_flat_eq_some`）；定义含 `CoefficientsTooLarge` 跳过、`phasesCanMeetSpecModel` 剪枝与覆盖验收的 `minVerifiedHalfCoverFlatModel`，证明合法窗口内跳过永不触发并等于对切片相行的 `minVerifiedHalfCoverModel`（`minVerifiedHalfCoverFlatModel_eq_coverModel_of_bounds`）；推出合法输入上剪枝/无剪枝扫描相等（`minVerifiedHalfCoverFlatModel_eq_unpruned_of_legal`）、无解等价（`minVerifiedHalfCoverFlatModel_none_iff`）、标准 `design_verified` 成功时半长上界（`minVerifiedHalfCoverFlatModel_some_le_designVerified_some_of_legal`）、剪枝无解推出标准设计无解（`designVerifiedModel_none_of_minVerifiedHalfCoverFlatModel_none`）、成功候选跳过为假且为窗口最小覆盖验收候选（`minVerifiedHalfCoverFlatModel_some_spec`），以及从实际扁平行到真实频响界的端到端结论（`minVerifiedHalfCoverFlatModel_some_sound`） |
| Rust 自定义 BigInt 逐肢算术模型 | `lake build Fir.RatioBigInt` | 研究工程 Lean 证明 | 以 `limbVal` 建模小端 base-`2^32` 肢列表，证明 `digitsOf` 构造与 `trimZeros` 去零保值（`limbVal_digitsOf` / `limbVal_trimZeros`）；`addMagAux` / `subMagAux` 镜像 `add_mag` / `sub_mag` 的进位与借位循环，证明 `limbVal_addMagModel` / `limbVal_subMagModel` 与肢范围不变式 `limbsLtBase_addMagModel`；`mulOne` 与 `mulMagAcc` / `mulMagModel` 镜像 `mul_i64` 逐肢乘进位和 `mul_mag` 学校式偏移累加，证明 `limbVal_mulOne` / `limbVal_mulMagModel` 与 `limbsLtBase_mulMagModel`；建立带符号 `BigIntModel`，证明 `bigIntModel_value_fromNat` / `bigIntModel_value_fromInt` / `bigIntModel_value_negated` / `bigIntModel_value_abs` / `bigIntModel_value_mulI64` / `bigIntModel_value_mul` 的值语义 |
| Rust 自定义 BigInt 规范形与有符号加减法 | `lake build Fir.RatioBigIntSigned` | 研究工程 Lean 证明 | 定义 `limbsCanonical` 规范形并证明 `trimZeros` / `digitsOf` 均产生规范形（`limbsCanonical_trimZeros` / `limbsCanonical_digitsOf`）；证明 `limbVal_lt_pow_base` / `limbVal_ge_pow_pred`，由 `length_le_of_limbVal_le` 推出规范形上绝对值大者肢数不少于小者，并以 `subMagModel_value_of_le` 去除 `sub_mag` 的显式长度前提；定义 `BigIntModel.cmpAbs` / `BigIntModel.add` / `BigIntModel.sub`，证明 `bigIntModel_value_add` / `bigIntModel_value_sub` 覆盖同号相加、零特判、异号绝对值相等返回零、异号按绝对值大小用 `sub_mag` 相减并保留大者符号的完整值语义 |
| Rust 自定义 BigInt 结果规范形与肢范围闭包 | `lake build Fir.RatioBigIntCanonical` | 研究工程 Lean 证明 | 定义 `BigIntModel.WellFormed := limbsLtBase ∧ limbsCanonical`；证明 `limbsCanonical_addMagAux` / `limbsCanonical_addMagModel`（进位循环保持规范形）、`limbsLtBase_subMagAux` / `limbsLtBase_subMagModel` / `limbsCanonical_subMagModel`（借位循环保持 `u32` 肢范围且去零规范）、`limbsCanonical_mulMagAcc` / `limbsCanonical_mulMagModel`（乘累加规范）；证明 `bigIntModel_wellFormed_zero` / `_one` / `_fromNat` / `_fromInt` / `_negated` / `_abs` / `_mulI64` / `_mul` / `_add` / `_sub`，使有符号加减乘与构造器的结果可继续参与任意后续运算 |
| Rust 自定义 BigInt 比较与 `le` 控制流 | `lake build Fir.RatioBigIntCompare` | 研究工程 Lean 证明 | 定义逆序字典序 `cmpLexModel`、长度 + 逆序字典序 `cmpAbsRustModel`、符号分派与双零特判 `cmpSignedModel` 及 `leModel`；证明 `cmpLex_reverse_eq_compare_limbVal`、`cmpAbsRustModel_eq_compare_limbVal`、`cmpAbsRustModel_eq_cmpAbs` 把 `cmp_abs` 的逐迭代器比较接到 `limbVal` 数值比较；证明 `cmpSignedModel_eq_compare_value` 与 `leModel_eq_true_iff` 把带符号比较和 `le` 接到 `compare x.value y.value` 与 `x.value ≤ y.value`，并公开长度值界 `limbVal_lt_of_length_lt`、正整数界 `limbVal_pos_of_canonical_nonempty` 与整数比较换算引理 |
| Rust 自定义 BigInt 零/正判定与 `cmp_abs` 精确加减法 | `lake build Fir.RatioBigIntAddRust` | 研究工程 Lean 证明 | 建模 `isZeroModel` / `isPositiveModel` / `absRustModel` 与按 Rust `cert.rs` 分支的 `addRustModel` / `subRustModel`；证明 `isZeroModel_eq_true_iff`、`isPositiveModel_eq_true_iff`、`absRustModel_eq_abs`；证明同号走 `add_mag`、异号直接 `match cmpAbsRustModel` 按 `lt`/`gt`/`eq` 分派的 `addRustModel_value` / `addRustModel_wellFormed`，以及 `subRustModel_value` / `subRustModel_wellFormed` |
| Rust 自定义 BigInt 逐肢整数构造 | `lake build Fir.RatioBigIntFrom` | 研究工程 Lean 证明 | 定义 `u64Limbs`、`i128Raw`、`i128Limbs` 建模 `from_u64` / `from_i64` / `from_i128` 的逐肢分支；证明 `fromU64Rust_value`、`fromI64Rust_value`、`fromI128Rust_value` 的整数值语义与 `fromU64Rust_wellFormed`、`fromI64Rust_wellFormed`、`fromI128Rust_wellFormed` 良构闭包，以及四肢范围与值引理 `limbsLtBase_i128Raw`、`limbVal_i128Raw_eq_of_lt`、`limbVal_i128Limbs_eq_of_lt` |
| Rust 自定义 BigInt 系数流水线与谓词 | `lake build Fir.RatioBigIntPower` | 研究工程 Lean 证明 | 建模 Rust `BigInt` 系数流水线 `combine` / `times_i64` / `sweep` / `backward` / `PreparedPower::prepare` / `PreparedPower::ok`；证明 `combineBig_value` / `combineBig_wellFormed`、`timesI64Big_value` / `timesI64Big_wellFormed`、`sweepBig_value` / `sweepBig_wellFormed`、`backwardBig_value` / `backwardBig_wellFormed`、`preparePowerBig_value`、`preparePowerBig_preparePower`、`preparePowerBig_wellFormed`、`okBig_eq_preparedPower_ok`、`preparePowerBig_ok_eq` 的整数值语义、良构闭包与 `PreparedPower` 桥接 |
| Rust 自定义 BigInt 十进制 Display 模型 | `lake build Fir.RatioBigIntDisplay` | 研究工程 Lean 证明 | 建模 `10^9` 分组长除法 `divPassBig` / `divPassLittle`、分组循环 `displayParts`、十进制数字组装 `decDigits` / `pad9` / `formatChunks` 与最终输出 `displayNegPrefix` / `displayDecimalDigits` / `displayChars` / `displayString`；证明 `divPassBig_spec` / `divPassLittle_spec` 的商余关系与余数界、`displayParts_chunks` / `displayParts_bounded`、`decDigits_value`、`length_pad9` / `pad9_value`、`formatChunks_value`、`displayDecimalDigits_value`、`displayNegPrefix_eq_true_iff_value_neg` 与零值输出 `displayString_zero` / `displayString_of_limbs_nil` |
| Rust 自定义 BigInt 自相关滞后与能量模型 | `lake build Fir.RatioBigIntLags` | 研究工程 Lean 证明 | 建模 `autocorr_lags_i128` 的 lag 外层循环与内层点积累加、`energy0_i128` 平方和以及 `lags_to_big` 的 `from_i128` 转换；证明 `autocorrLagRust_eq_lagSum`、`autocorrLagsRust_eq_range_map`、`lagSum_eq_lags_getD`、`autocorrLagsRust_eq_lags`、`autocorrLagsRust_length`、`energy0Rust_eq_energy0`，证明 `lagsToBigRust_wellFormed`、`lagsToBigRust_value`、`energyToBigRust_wellFormed`、`energyToBigRust_value`、`lagsToBigRust_autocorr_value` 的良构与值语义，并端到端桥接 `preparePowerBig_autocorr_preparePower` 到 `Fir.preparePower` |
| Rust `prepare_stop_phase` / `prepare_pass_phase` 源码级入口 | `lake build Fir.RatioBigIntPhases` | 研究工程 Lean 证明 | 定义 `I32Fits` / `I128Fits`、`i32ToI128`、`passWeightStart`、`weightedI128`、`prepareStopPhaseRust`、`preparePassPhaseRust` 与 `BigPassPhase`；证明 `i128Fits_natAbs_lt_bigBase_pow4`、`i32Fits_toI128`、`i32RowFits_toI128`、`weightedI128_eq_weighted`、`weightedI128_map_i32ToI128`、`preparePowerBig_eq_none_iff`、`preparePowerBig_eq_some_pos`、`prepareStopPhaseRust_eq_none_iff`、`preparePassPhaseRust_eq_none_iff`、`preparePowerBig_i128Fits_preparePower`、`prepareStopPhaseRust_prepareStopPhase`、`preparePassPhaseRust_preparePassPhase`、`prepareStopPhaseRust_stopOKG`、`preparePassPhaseRust_passOKG` |
| `i32` 行与长度界推出 `i128` 无溢出前提 | `lake build Fir.RatioI128Bounds` | 研究工程 Lean 证明 | 证明 `i128Fits_of_natAbs_lt`、`i32Fits_natAbs_le`、`lagSum_natAbs_le`、`energy0Rust_natAbs_le`、`autocorrLagsRust_natAbs_le`、`autocorr_i128Fits_of_bound`、`energy_i128Fits_of_bound`；得到 `autocorr_i128Fits_of_i32_row` / `energy_i128Fits_of_i32_row`（长度 ≤257）与 `weighted_i128Fits_of_i32_row`（`half ≤128`、`u/phase ≤2^20`），以及无溢出前提的 `prepareStopPhaseRust_prepareStopPhase_of_i32_row` / `preparePassPhaseRust_preparePassPhase_of_i32_row` 与 `prepareStopPhaseRust_stopOKG_of_i32_row` / `preparePassPhaseRust_passOKG_of_i32_row` |
| 相位循环失败分支与 DC 和检查循环 | `lake build Fir.RatioDcLoop` | 研究工程 Lean 证明 | 定义 `I64Fits`、`i64AddRust`、`i64SumGo` / `i64SumRust`、`sumIntRust`、`dcRowCheckRust` / `dcRowsCheckRust`、`dcLoopRust` 与 `certifyRowsStageRust`，建模 `i64` 累加的 DC 和检查循环及与通带准备循环的串联控制流；证明 `phaseLoop_eq_none_iff` / `phaseLoopFromZero_eq_none_iff`，在 `up > 0` 时 `preparePassPhasesRust_eq_none_iff` / `prepareStopPhasesRust_eq_none_iff` 与 `preparePassPhasesRust_exists_some_iff` / `prepareStopPhasesRust_exists_some_iff`，`i64SumGo_eq_some_of_bound` / `i64SumRust_eq_some_of_bound` / `i64SumRust_eq_some_sum_of_i32_row` 的行和与无溢出结论，`dcRowsCheckRust_eq_true_iff` / `dcLoopRust_eq_none_iff_rows` / `dcLoopRust_eq_some_unit_iff_rows`，以及 `certifyRowsStageRust_some_iff` / `certifyRowsStageRust_eq_none_iff` |
| `certify_with_mode` 逐相准备循环 | `lake build Fir.RatioPhaseLoop` | 研究工程 Lean 证明 | 定义 `I32FlatFits`、通用 `phaseLoop` / `phaseLoopFromZero`、`preparePassPhaseAt` / `prepareStopPhaseAt` 与 `preparePassPhasesRust` / `prepareStopPhasesRust`，建模 `certify_with_mode` 的 `for phase in 0..up` 通带/阻带准备与早退循环；证明 `rowsOfFlat_row_i32Fits` 及未加权/加权 `i128` 前提 `rowsOfFlat_row_autocorr_i128Fits` / `rowsOfFlat_row_energy_i128Fits` / `rowsOfFlat_row_weighted_i128Fits`，循环结构 `phaseLoop_spec` / `phaseLoopFromZero_spec` 与全成功存在性 `phaseLoop_exists_some_of_forall`，相位成功存在 `preparePassPhaseRust_exists_some_of_pos` / `prepareStopPhaseRust_exists_some_of_pos`，逐相桥接 `preparePassPhasesRust_sound` / `prepareStopPhasesRust_sound`，并推出 `preparePassPhasesRust_passRippleRowsOK` / `preparePassPhasesRust_passSlopeRowsOK` / `prepareStopPhasesRust_stopQRowsOK` |
| 可行参数最大化搜索 | `lake build Fir.RatioMaximize` | 研究工程 Lean 证明 | `maximize_feasible` 的指数探针、下降探针与区间二分模型，返回可行域最大参数与 `none` 分支的完整刻画 |
| 准备期系数谓词 | `lake build Fir.RatioPreparedPower` | 研究工程 Lean 证明 | `PreparedPower::prepare` / `PreparedPower::ok` 与 `prepare_pass_phase` / `prepare_stop_phase` 的精确整数模型、`preparePower_ok_eq_powerOK` 与 `passOKG` / `stopOKG` 的衔接，以及不含 `hok` 假设的整表通带/阻带证书 |
| `certify_with_mode` 控制流 | `lake build Fir.RatioCertify` | 研究工程 Lean 证明 | `maximizeFeasible` 与 `errorBoundNum` 高层控制流模型、可行性与最大化规格、`none` 分支四段析取刻画 `certifyWithModeCore_none_iff`，以及组装通带 `WithinPass` 与阻带幅度界的端到端连续证书 |
| 具体行谓词与端到端实例化 | `lake build Fir.RatioRows` | 研究工程 Lean 证明 | 逐行 `passRippleRowsOK` / `passSlopeRowsOK` / `stopQRowsOK` 的精确 prepared 检查、正数域向下封闭、逐相抽取，从系数行直接到通带/阻带端到端证书 `certifyWithModeRows_certificate`，以及返回 `none` 的精确失败分支刻画 `certifyWithModeRows_none_iff` |
| `certify_with_mode` 顶层驱动 | `lake build Fir.RatioDriver` | 研究工程 Lean 证明 | `estimate_band` 初值、`minimumSlope`、三个 `maximize_feasible` 与具体行谓词组成的顶层驱动 `certifyWithModeRowsEstimate`，成功即给出整表连续证书的定理，以及量化频带输入下失败分支的精确刻画 `certifyWithModeRowsEstimate_none_iff` |
| 初值估计模型 | `lake build Fir.RatioEstimate` | 研究工程 Lean 证明 | `estimate_band` 理想实数网格模型与 `initial_ripple` / `initial_slope` 的 clamp 公式及区间界 |

## 一条可核验的输出结论

在本目录单独运行 `lake build`。主工程 `../../proofs` 继续只依赖 Lean 核心；两边没有导入关系。先看 [stream_result](Fir/Pipeline.lean) 与 [design_energy](Fir/Design.lean)。前者控制任意合法流，后者把误差传递到有限多频点的理想响应。

设 `u/d` 为约分后的输出率/输入率，`S=2³⁰`、`U=1/(2S)`、`1≤u≤2048`、`1≤d≤2³²−1`、`1≤K≤128`。`StreamOK` 要求含尾零的总输入数 `L+K` 和总输出数 `ceil(Lu/d)` 都小于 `2⁶⁴`。`InputOK` 是前 L 个整数样本绝对值 ≤ S。以实数 sinc × Blackman 的行 B 为基准，记 `B*` 为 `B` 在中心加上 `1−ΣB` 后的精确实数行。

- **已证**：从最近偶数生成器、定宽构表、全零状态的环形写入和年龄索引、`q+m` 窗口、相位选择、`i128` 乘加、右移及削波得到的输出列表有且仅有 `ceil(Lu/d)` 项。任意分块包含空块，补 K 个尾零，顺序和触发时刻不变。
- **已证**：每个输出与相同零延拓、相同输入和相同削波的 `B*` 点积相比，归一化绝对误差 ≤ **1/4800**；对任意输出索引集合 W，总平方误差 ≤ `card(W)/4800²`。相对未补偿的 B 必须再加 `|1−ΣB|`。两者都不是相对砖墙的全部误差。
- **带条件**：若目标为带内增益 1、带外 0，对整个频率单元还需加对 `B*` 的设计界 E。三套默认表另有完全基于整数的连续频带证书。频率必须落在对应区间内，不能用通带常数外推到截止点。
- **未证**：实际 Rust 源码、编译器、平台指令、分配失败、异常浮点与 Lean 模型的自动逐位精化。Lean 手写的函数和状态机之间有等式证明，Rust 与之独立对拍。没有形式化所有 API 错误分支或图执行器 PDC 队列。

### 为什么归一化中心不会触发 i32 夹取

[Side](Fir/Side.lean) 把左右距离写作 `x=j+1±a`，在 `βx=1` 分割。非负首瓣逐项 ≤ `2β max(0,1−βx)`，两列三角包络由 [Lobes](Fir/Lobes.lean) 的差分望远镜求和，合计 ≤2。[Tail](Fir/Tail.lean) 利用窗在正轴不增以及相邻半步余弦差，对每一侧**带符号**的有限尾和给出 `1/π`，不是绝对可和假设。

所以非中心系数和在 `[−2/π,2+2/π]` 内，`B*` 中心绝对值 ≤ `1+2/π≤5/3`。[Headroom](Fir/Headroom.lean) 证明同样中心补偿对行 ℓ¹ 误差的放大不超过 2。结合每项 `F≤1/2500000`、半 LSB 和最多 257 项，[NoClamp](Fir/NoClamp.lean) 推出 `|adjusted|≤1879048192=7S/4`、`loss=0`、整数表和为 S。不是仅从表和假设得到 DC 结论，也没有假定中心仍在 ±S 内。

### 定宽状态、分块与零延拓

[Machine](Fir/Machine.lean) 分别处理浮点最近偶数、系数半数远离零和出口半数向上，使用 `Int32`、`Int64`、`BitVec 128` 证明每次乘加、构表求和、偏置、算术右移及饱和。[Ring](Fir/Ring.lean) 从覆盖写归纳最近 `2K+1` 项；[Clock](Fir/Clock.lean) 证明第 n 项只在 `q+K+1` 次推入时发出。[Stream](Fir/Stream.lean) 中 `attempts_exact` 先证明每次读取都成功，才消去可选值；[Control](Fir/Control.lean) 的 `blocks_result` 证明分块列表按序拼接。

[Counter](Fir/Counter.lean) 核验两处 Rust 边界修复：先在 128 位上检查候选中心就绪，再窄化；实际读用 `end=q+K, back=2K−j`，不足时补零，否则读 `end−back`。已就绪则 `end<in_count`，不必先计算可能溢出的 `q+j`。最后一次终止检查的候选中心本身不必可装入 u64。假定目标平台 `usize` 至少 32 位、切片容量足够、分配成功。

### 有限宽带、折叠和相干叠加

[Wideband](Fir/Wideband.lean) 令 `x(l)=Σ Aᵢ exp(iωᵢl)`，目标为选择折叠代表后的理想输出之和。每音证书为 εᵢ，记 `Bmix=Σ‖Aᵢ‖ εᵢ`。任意输出集合 W 的线性误差能量 ≤ `card(W)·Bmix²`；全为阻带音时就是折回后的泄漏能量。`wide_down_alias` 在 48→44.1 kHz 的 23.625–24 kHz 上直接给 `card(W)·(Σ‖Aᵢ‖/100)²`。

`wide_gram` 保留全部交叉项。对长度 Nu 的连续输出窗，若各 `zᵢ=exp(i dωᵢ)` 的 N 次幂相等，则按 z 分组得界 `Nu Σ_z (Σ_{i:zᵢ=z} ‖Aᵢ‖ εᵢ)²`；只有 z 两两不同时才能改成 `Nu Σ (‖Aᵢ‖ εᵢ)²`。不同频率不自动意味着正交。

[WideStream](Fir/WideStream.lean) 与 [Design](Fir/Design.lean) 另处理最终非线性输出。取 `Re x` 在 `[0,L)` 内的幅度不超过 1，区间内量化、外部补零。相对**同样削波**的实理想输出，第 n 项的绝对误差 ≤ `Bmix+Pₙ+U`，其中 `Pₙ=Σ |qₙⱼ/S|η(q+j−K)`；区间内 `η=U`，区间外 `η=|Re x|`。实际误差能量上界是逐项平方后求和。任意合法比率可用 `design_rate` 取 `εᵢ=1/4800 + max相位 E(B*,bᵢ,vᵢ,rᵢ)`。连续谱、任意随机过程和削波后的线性频谱解释不在这些定理内。

## 连续频带证书：两张非对称多相表

下表是**逐相位、全区间**的线性上界，输入频率取绝对值，端点包含在内。`H` 去除了理想分数延迟，纹波指 `abs(‖H‖−1)`，复误差指 `‖H−1‖`，`D` 是对输入角频率的导数。

| 默认配置 | 已证通带 | 纹波 | 复误差 | ‖D‖ | 已证阻带幅度 |
| --- | --- | --- | --- | --- | --- |
| [48 → 44.1 kHz](Fir/Downsample.lean)；147 相 × 65 项 | 0–18 kHz | ≤1/3900 | ≤1/80 | ≤1/225 | 23.625–24 kHz，≤1/100 |
| [44.1 → 48 kHz](Fir/Upsample.lean)；160 相 × 33 项 | 0–18.375 kHz | ≤1/1100 | ≤1/24 | ≤1/70 | 输入 Nyquist 低于输出 Nyquist，按镜像分析 |

- `WithinPass` 还保证 `H≠0` 和残余对数相位斜率 `abs(Im(D/H)) ≤ Dmax/(1−复误差界)`，单位为输入样本。这不是输出时钟的固定延迟。
- [RateBound](Fir/Scheduled.lean) 把通带复误差和阻带泄漏传递到 `q+m` 的非因果稳态单音模型，对每个输出序号和任意整数折叠代表均成立。[实际镜像](Fir/Images.lean) 在去载波的一周期归一化 DFT 上，零号分量相对目标的偏差以及每个非零分量的绝对幅度都受该误差界控制。`rate_output` 把这些线性界加上输入误差 `η·Σ|qⱼ/S|` 和半个输出 LSB，比较同样削波的目标；流首尾 η 须计入补零。
- **不涵盖**：降采样输出 Nyquist 为 22.05 kHz，但 `down_folded_stop` 只断言 23.625–24 kHz；不可外推到 22.05–23.625 kHz。两张表的通带上缘也不等于设计截止频率。上述界不是宽带总混叠功率或所有比率的统一数值指标。

### 任意比率 / 任意请求频带的连续证书

[Certificate](Fir/Certificate.lean) 把上面的固定表专用判据推广为任意整数行可核验的证书，不依赖浮点近似：

- `passOKG` / `stopOKG` 用精确整数功率判据检查任意 `b,r,d` 的仿射余弦覆盖 `d cos x = b + r cos θ`；`pass_power_general`、`row_pass_general`、`row_stop_general` 把整数判据转成全相位连续通带/阻带界，`certificate_pass_rows` / `certificate_stop_rows` 对整张多相表聚合。`up=1` 且系数关于中心对称的行还满足 `row_symmetric_real`（中心化响应为实）与 `symmetric_complex_bound`（DC 连续性带来正性，复误差由纹波界直接控制），`row_pass_symmetric` / `certificate_pass_rows_symmetric` 把该结论接到整表证书。 `symmetric_complex_bound_of_ripple` 进一步只依赖纹波功率判据（不需要导数/斜率证书）：在 `ripple > 1`、`H(0)=1` 与余弦覆盖下，由连续性和 `ripple*|‖H‖²−1|≤1` 先证明实响应在覆盖区间为正，再直接得到 `‖H−1‖≤δ`（`1 ≤ ripple*(2δ−δ²)`），适用于没有 `passOKG` 斜率分量时的对称行复误差界。
- 覆盖选择 `pass_cover_from_ratio` / `stop_cover_from_ratio` 分别以 `1−2r/d ≤ c ≤ cos A` 和 `cos B ≤ c ≤ 2r/d−1` 为条件；四个余弦界定理使用 `π<63/20` 与 `sin x ≥ x−x³/6`，给出通带 `[0,1/4]`、`[1/4,1/2]` 的下界与阻带两段上界；`cos_lower_le_quarter_tight` 另用五阶 `sin` 上界与 `π ≤ 355/113` 给出 `1 − 2u(1−u/7)² ≤ cos(2πf)`（`u=(355/113)²f²`，`0≤f≤1/4`），对应 Rust `cert.rs::pass_cover` 的四阶覆盖界。
- [Prune](Fir/Prune.lean) 把主工程 `Yue.CertPrune` 的抽象阈值论证实例化到本目录的整数证书谓词：`powerOK_den_mono`（`powerOK` 对最终分母向下封闭）、`passOKG_mono` / `stopOKG_mono`（纹波/斜率/阻带阈值向下封闭）、`passOKG_eq_tests` / `stopOKG_eq_test`（布尔展开）、`passOKG_head` / `passOKG_imp_powerOK` / `stopOKG_imp_powerOK`（从成功证书抽取各分量检查）；`Fir.lean` 已导入该模块。
- Rust 的 `crates/yue-resample/src/cert.rs` 用自有无符号/有符号任意精度整数镜像同一套 `combine/times/adjacent/sweep/backward` 判据与有理覆盖公式，`Resampler::continuous_certificate(passband, stopband)` 输出 `ContinuousCertificate`（通带纹波 `1/(2·ripple−1)`、复误差、导数 `1/slope`、可选阻带幅度 `1/q`）。`up=1` 对称行在 Rust 侧同样把复误差界取为纹波界（`|H−1|=||H|−1|`），相位剪枝同步改用纹波阈值必要条件。`ResponseAudit::continuous_certificate` 与 `DesignChoice::continuous_certificate` 携带结果；`yue design` 区分 `status=verified`（精确连续证书）与 `status=audited`（仅有限网格测量）。Rust 到 Lean 的逐位精化仍未形式化，测试对具体设计做数值对拍。

### 如何从 14835 个整数得到全带证明

1. [Bank147](Fir/Bank147.lean) 与 [Bank160](Fir/Bank160.lean) 提供按余数索引的整数表。[Checked](Fir/BankDefs.lean) 将每行与其相位和顺序绑定。每行由 `decide +kernel` 验证长度、DC 和及 [整数功率判据](Fir/BankCheck.lean)。这些私有行引理不计入公开定理数。
2. [autocorrelation / power_sound](Fir/Power.lean) 将非对称抽头复频响的平方模写成非周期整数自相关的余弦和。用仿射余弦换元和整数 Clenshaw 递推重展开，取系数绝对和。无需假设一行关于中心对称。
3. [row_derivative](Fir/Row.lean) 把导数的平方模化为整数行 `(u(j−K)−p)qⱼ` 的同类问题，分母为 `(uS)²`。在 [Bands](Fir/Bands.lean) 中，通带 `cos ω` 分别落入 `[−3/4,1]` 与 `[−7/8,1]`，降采样保护阻带落入 `[−1,−511/512]`。精确 DC 加上均值不等式给出复误差，不把幅度纹波当作相位误差。

`python verify.py RATE` 对两组生产默认构造器逐相位比对全部整数、所有 9488 个流式输出，以及测试频率的 DFT 和单音界。`python bank_source.py --check` 从生产表重新生成两个 Lean 模块并比较源码；`python bank_source.py 147` 或 `160` 仅向标准输出写候选源。若表改变，须审查常数后重新运行完整构建和审计。首次核验可能明显慢于后续：本机已备好 Mathlib 缓存后，147 相与 160 相模块分别约 769 秒和 138 秒。内存有限时可按本次设置 `LEAN_NUM_THREADS=4` 逐模块构建，不要同时启动两个相同目标。

## 连续频带证书：48 kHz → 24 kHz

[Halfband](Fir/Halfband.lean) 固定默认 `K=32`、中心 `536870416` 及正向 32 个整数，负向按镜像还原。对这 65 个整数，下列结论**不依赖浮点预算，不假定频率网格足够密**：

| 定理 | 输入频率（含负频率） | 线性绝对误差 |
| --- | --- | --- |
| `halfband_pass` | 绝对值 0–9 kHz | `‖H−1‖ ≤ 1/3000` |
| `halfband_stop` | 绝对值 15–24 kHz | `‖H‖ ≤ 1/3000` |

`halfband_output` 还给出相对同样削波理想单音的解码输出误差：`‖A‖/3000 + η·1817563932/1073741824 + 1/2147483648`。A 是旋转到 `q=2n` 的复振幅，η 是该输出窗内每个输入样本的最大绝对误差。若输入只含半个 LSB 的舍入，附加两项小于 1.5 个输出 LSB。端点补零不一定满足此条件。

证明路径：[mirror_response](Fir/Mirror.lean) 从 M1 的 H 严格得到 `H=(c+2Σqⱼ cos(jω))/2³⁰`。对两个频带分别取 `σ=1,−1`，证明存在 θ 满足 `16 cos ω=σ(11+5 cos θ)`。用 [整数 Clenshaw 递推](Fir/Chebyshev.lean) 转换余弦基，`residual_identity` 证明没有近似，`checks_sound` 将整数系数绝对和限制转为全带界。`halfband_checks` 由 Lean 内核直接计算两个整数判据。这里没有对 9–15 kHz 过渡带或其他配置作同样承诺。

**与生产实现的接口**：`python verify.py CERT` 从 Lean 源解析常量，用 `Resampler::new(24000, 48000)` 检查默认比率、K、全部系数及 6 个单音的流式输出，包括 9 kHz、15 kHz 两条边缘。若表发生改变，必须重新认证，不能沿用旧表的结论。实测 2886 个稳态样本的最大误差约 `1.53776e−4`，该小数仅为对拍结果。

## 已证：严格界的使用方法

- **M1**：角频率以输入样本为基准。输入取 `exp(+iωl)`，偏移 `x=j−K−a`，频响 `H=Σh exp(iωx)` 去掉了理想分数相位。[模型](Fir/Model.lean) 直接定义连续 sinc 和有限抽头；`response_deriv` 证明 `D=H′`。`cell_bound` 对任意实系数和复目标 b，在 `(K+1)r≤1`、`|ω−v|≤r` 上给出

  `‖H(ω)−b‖ ≤ E = ‖H(v)−b‖ + r‖D(v)‖ + r²Σ|h|x²`。

  用的是复指数余项，不是把连续频率归约成若干未经控制的采样点。`b=1` 表示带内，`b=0` 表示带外，截止点除外。
- **零相位**：设 `c=πβ`、`0<β≤1`、`|ω|≤π` 且 `|ω|≠c`。`zero_phase_rate` 对矩形截断给出

  `2/[π(2K+1)] · (1/sin((c+|ω|)/2) + 1/sin(abs(c−|ω|)/2))`。

  `rect_formula` 成对剥离首末抽头，`sine_tail` 用有限 Dirichlet 恒等式和两个导数比较函数控制余项。不需假设无穷 sinc 绝对可和，也不把这个闭式衰减率外推至分数相位。
- **M2**：`0≤W≤1`，`|W′|≤33π/50`，零延拓两端导数也为零。窗后可直接使用 E，也可按 `shifted_bound` 对五个移频后的矩形界作凸组合（始终用原目标 b）。不得对移入过渡区的频率套用原通带指标。`blackman_band` 给出幅度纹波和阻带幅度上界，非 dB；`slope_cell` 在 `E<1` 时给出整个单元 `|Im(H′/H)|≤(‖D(v)‖+2rΣ|h|x²)/(1−E)`，单位为输入样本。这里定义的残余群延迟是对数导数虚部的绝对值，既不是 PDC 前瞻，也不宣称相位完全线性。
- **M3**：`tone_factor` 从 `q+m` 采样的和式证明载波为 `exp(i n(ωd/u−2πk))`，`k` 任意整数。`peak` 是所有相位 E 的有限最大值，`tone_bound` 及 `sideband_bound` 分别控制每个输出与去载波后一个周期中每个归一化 DFT 分量。`alias_stop` 覆盖 `u<d` 时折回的阻带单音。`band_bound` 只需验证单元覆盖目标带，再对单元取最大值。任意宽带混叠总功率和有限边界瞬态不是这一定理的结论。

## M4：哪些量已证，哪些必须另给

设 S=2³⁰、U=1/(2S)，B 是**未作中心补偿**的实数 Blackman 表。`quant_error` 和 `shift_error` 分别对应系数半数远离零、出口半数向正无穷；两者的归一化误差各至多 U。`dc_loss` 给出归一化后 DC 偏差正好等于中心 i32 夹取损失 L。对任意给定浮点预算仍保留此一般公式；对本工程最近偶数生成器，`no_center_loss` 已消掉 L。

最小输入接口 `table_error` / `output_error` 只需逐抽头 `|ρ−B|≤F`（B 值域已证）、以及输出定理的合法整数样本界。若从 `productF` 出发，`LocalErrors` 将 F 拆成三项预算（可外给，也可按下文从基础条件推出）：

1. `ep`：实际原型与理想 P 的绝对差，含截止、分数、自变量、阈值分支、正弦和除法。
2. `ew`：实际窗与理想 W 的绝对差，含窗自变量、常数、余弦的正弦实现与分支。
3. `em`：最后一次浮点乘法与两个已计算操作数的精确乘积之差。

`raw_error` 推出 `F=ep+(1+ep)ew+em`。实数正弦参考多项式定义为 24 阶复指数多项式的虚部，`sin23_error` 在 `|z|≤2` 时给出 `2|z|^25/25!`。`sinLoop_error` 保留可选的外部循环预算；下文的 `rounded_sine` 不再要求提供循环误差。

- 表与频响：`T=2(2K+1)(F+U)+|1−ΣB|+L`。`quantized_band` 控制复误差 `E+T`；`scheduled_band` 对相位取最大。
- 全幅合法输入（包括补零）：`generated_output` 相对同样削波的 B 点积误差 ≤ `T+U`。未削波参考要另加其超幅量。
- `tone_output_error`：若输入与 `Re(A exp(iω(q+m)))` 逐点相差 ≤η，最终值与同样削波的理想折叠单音相差 ≤ `T+U+ηΣ|B|+‖A‖·peak`。边界处的 η 不一定是半个 LSB。

### 具体预算只需三项基础算术条件

令 `e=2⁻⁴⁴`。对 `1≤u≤2048`、`1≤d≤2³²−1`、`K≤128`、`p<u`，可以用 [Arithmetic](Fir/Reduction.lean) 的三个条件代替上面三项系数误差前提：

1. `rounded`：每个 `|x|≤512` 的实数输入满足 `|fl(x)−x|≤e`。
2. `halves`：对 `|n|≤2048` 的整数，`fl(n/2)=n/2`。用于符号奇偶判定和构造截止频率。
3. `tiny`：阈值 `0<fl(10⁻¹⁵)≤10⁻¹⁴`。

[loop_exact / loop_roundoff](Fir/Roundoff.lean) 证明 11 次精确递推等于 `sin23`，并在 `|z|≤2` 时控制单次平方、11 次乘除和求和，循环误差 ≤ `77e`。再加实数多项式截断界、负数符号和折返误差，`sinPiF_error` 在 `|x|≤150` 时给出 `90e`。

[window_budget](Fir/WindowError.lean) 计入位置误差和跨越窗支撑边界的情况。[argument_gap / concrete_errors](Fir/PrototypeError.lean) 对非零 sinc 参数证明下界 `1/(2³²−1)`，精确零点单独处理，推得 `ep=7000000e`、`ew=100e`、`em=e`。因此 `concrete_raw` 给出量化前绝对误差 ≤ `1/2500000`；`concrete_output` 给出对同样削波、未补偿实数表的绝对误差 ≤ `|1−ΣB|+L+1/4800`。最后一个常数不含 DC 偏差或中心夹取损失。

`python verify.py ROUND` 对拍 17412 个表项，包含 2048 个相位和最大 u32 分母，最小非零参数约 `2.32831e−10`。这不是对上述三项算术条件的证明。

## 最近偶数舍入：有限实值模型已证

[Binary64](Fir/Binary64.lean) 定义了有限实值集合 `{m·2^k : |m|≤2^53−1, −1074≤k≤971}`，其中 m、k 是整数，允许冗余表示，包含次正规数。用有限集极小值证明最近值存在。对 `|x|≤512`，步长 `2⁻⁴³` 的格点提供距离至多 `2⁻⁴⁴` 的见证；保持半整数由精确可表示性推出；阈值用 `2⁻⁵⁰` 作正见证。`nearest64_arithmetic` 对任意最近值选择推出三条 `Arithmetic` 条件，不需要事先指定中点选边规则。

[Even](Fir/Even.lean) 进一步证明 `tie_parity`（若最近实值并列，恰有一个存在偶数有效数表示）与 `preferred_unique`（最近偶数选择唯一）。证明处理不同指数的公用格点、有效数进位和最小间距。`roundEven64` 是该唯一选择的非可执行实数模型；`even_arithmetic`、`even_raw`、`even_output` 不再要求外给 `Arithmetic`。原有 `1/2500000` 量化前界和 `DC 偏差 + L + 1/4800` 输出界均适用，`corrected_output` 进一步消掉夹取损失 L。

**仍未证明**：平台超范围时的无穷、NaN、异常标志和正负零的位表示。有限投影没有模拟 IEEE 溢出。已证的是上述定宽模型与数学模型的精确对应，不是 Rust 源文件自动抽取或编译后机器码的对应。

`python verify.py B64` 用整数比值和最近偶数规则复算每个运算步骤，π 从 binary64 常量的精确分数出发。对 5 组参数逐项比较原型、窗、乘积共 63903 个有限实值，以及 21301 项调整后的 Q31 表；另含次正规边界、正负中点与进位测试。对照的是中间结果的数值（合并有符号零），不是全部寄存器或平台位模式。

## 数值复核，不是区间证书

[脚本](verify.py) 在系统临时目录将[只读驱动](probe.rs)附到生产 `lib.rs` 原文，用实际 `yue-core` 编译；直接读私有 `coeffs` 并调用 `process_into`、`flush_into`。驱动另用生产私有函数重算原型与窗，Python 用标准三角函数作独立对照。M1 矩形不是生产表，比较时显式计入表差；M2 验证移频恒等式、导数、实表脉冲和小区间；M3 逐相位、逐边带、逐稳态样本核验；M4 对拍负数、饱和、边界、分块和极端比率。整数表、整数输出要求完全相等，浮点诊断通常用 `2e−12` 的附加容差（RATE 的长相位预测为 `1e−11`），乘积舍入用整数比值单独检查 `2⁻⁵²`。

本机一次运行：M4 比较 15,795 个系数、4,687 个输出，其中 368 个发生削波。M2 对 `1/2, K=32`，通带 `[0,0.37π]` 与阻带 `[0.63π,π]` 各 512 个单元，浮点评估最大 E 均约 `1.59042e−4`。**这些小数不是 Lean 给出的有向舍入证书**。压力例 `1/4294967295, K=128` 的 `|1−ΣB|≈0.999999975`，输出相对未补偿表的最大差约 `0.999999999`。量化前误差很小不代表中心补偿也小。

## 本机复核记录与最小复现

在仓库根目录运行 Rust 测试。若 Windows 上现有构建目录中的测试创建临时文件时报 `PermissionDenied`，可在**新建的临时目录**中同时隔离 Cargo 输出和临时文件（PowerShell 示例，不需要改系统权限）：

```powershell
$work = Join-Path ([IO.Path]::GetTempPath()) ("yue-check-" + [guid]::NewGuid())
$oldTemp, $oldTmp = $env:TEMP, $env:TMP
New-Item -ItemType Directory -Path $work | Out-Null
try {
    $env:TEMP = $env:TMP = $work
    cargo test --locked --target-dir (Join-Path $work "target") --all-features --workspace --no-fail-fast
    if ($LASTEXITCODE -ne 0) { throw "cargo test failed: $LASTEXITCODE" }
} finally {
    $env:TEMP, $env:TMP = $oldTemp, $oldTmp
}
```

本次独立构建目录运行 322 项通过、0 失败、0 忽略。原目录曾有临时文件读写失败；这个复核不解释权限原因。`cargo test --locked --release -p yue-resample` 的 18 项也通过。两个极值回归使用合法常值前缀可达的计数和槽位，不需要实际推入约 2⁶⁴ 个样本。

研究目录内的 `python verify.py` 包含 12 组。`CENTER` 检查 4546 行与 8583 个输出，对补偿参考的实测最大误差约 `2.535e−8`；`TRACE` 比较 28 种运行的 25256 个输出及不同分块的槽位；`WIDE` 对照四个相干/正交混合样例的 Gram 展开、分组和边界能量；`DESIGN` 覆盖 3/5、5/2、7/11 的通用构表路线。所有这些统计都是数值交叉检查，不用来替代全称定理。
