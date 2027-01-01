/-!
# 相位级证书剪枝的阈值与单调性模型

本模块把 `crates/yue-resample/src/cert.rs::phases_can_meet_spec` 的剪枝判据
抽象成核心 Lean 可检查的整数命题：

* `RippleOK r Ln Ld` 表示 ripple 分母 `r` 的证书界 `1/(2r-1) ≤ Ln/Ld`；
* `StopOK q Ln Ld` 表示 stopband 分母 `q` 的证书界 `1/q ≤ Ln/Ld`；
* `LeastOK P x` 记录“`x` 是满足 `P` 的最小自然数”，对应
  `required_ripple_den` / `required_slope` / `required_stop_den` 的二分搜索结果。

若实际证书参数满足对应界（因而不小于最小阈值），且证书整数谓词对参数单调
（参数变小更容易通过，抽象对应 `Fir.Certificate` 中 `powerOK`/`passOKG`/`stopOKG`
对分母的向下封闭性），则最小阈值上的剪枝谓词必为真。
因此剪枝谓词为假即可排除所有满足请求规格的证书，无需假设 `half_len` 单调。

对 `up = 1` 且系数关于中心对称的行，复误差请求并入纹波阈值并取两者最大值，
斜率必要条件取消；本模块新增 `SymmetricRow` 与 `Q : Nat → Nat → Prop` 的无斜率
相位谓词模型，证明合并阈值的最大性以及合并阈值剪枝失败排除所有可行证书。
-/

namespace Yue

namespace CertPrune

/-- 非负有理数比较 `a/b ≤ c/d` 的交叉相乘形式。 -/
def RatioLe (a b c d : Nat) : Prop :=
  a * d ≤ c * b

theorem RatioLe_refl (a b : Nat) : RatioLe a b a b := by
  unfold RatioLe
  exact Nat.le_refl _

/-- `r` 的纹波界 `1/(2r-1)` 不超过 `Ln/Ld`。 -/
def RippleOK (r Ln Ld : Nat) : Prop :=
  RatioLe 1 (2 * r - 1) Ln Ld

/-- `q` 的阻带界 `1/q` 不超过 `Ln/Ld`。 -/
def StopOK (q Ln Ld : Nat) : Prop :=
  RatioLe 1 q Ln Ld

/-- 纹波界随分母增大而单调不增：`1/(2R-1) ≤ 1/(2r-1)`（`r ≤ R`）。 -/
theorem ripple_bound_mono {r R : Nat} (hr : 1 ≤ r) (hle : r ≤ R) :
    RatioLe 1 (2 * R - 1) 1 (2 * r - 1) := by
  unfold RatioLe
  omega

/-- `RippleOK` 对分母向上封闭：分母越大界越小，原界限仍成立。 -/
theorem RippleOK_mono_up {r R Ln Ld : Nat} (hr : 1 ≤ r) (hle : r ≤ R)
    (h : RippleOK r Ln Ld) : RippleOK R Ln Ld := by
  unfold RippleOK RatioLe at h ⊢
  have hden : 2 * r - 1 ≤ 2 * R - 1 := by omega
  have hm := Nat.mul_le_mul_left Ln hden
  omega

/-- 阻带界随分母增大而单调不增：`1/Q ≤ 1/q`（`q ≤ Q`）。 -/
theorem stop_bound_mono {q Q : Nat} (hle : q ≤ Q) :
    RatioLe 1 Q 1 q := by
  unfold RatioLe
  omega

/-- `StopOK` 对分母向上封闭：更大的 `q` 界的更小，故达标后可推出更大 `q` 也达标。 -/
theorem StopOK_mono_up {q Q Ln Ld : Nat} (hle : q ≤ Q) (h : StopOK q Ln Ld) :
    StopOK Q Ln Ld := by
  unfold StopOK RatioLe at h ⊢
  have hm := Nat.mul_le_mul_left Ln hle
  omega

/-- 某个自然参数是满足性质 `P` 的最小值。 -/
structure LeastOK (P : Nat → Prop) (x : Nat) : Prop where
  ok : P x
  least : ∀ y, P y → x ≤ y

theorem LeastOK.le_of_ok {P : Nat → Prop} {x y : Nat} (h : LeastOK P x)
    (hy : P y) : x ≤ y :=
  h.least y hy

/-- 剪枝所依赖的三参数单调性：证书谓词在参数同时变小时保持成立。 -/
def DownClosed3 (P : Nat → Nat → Nat → Prop) : Prop :=
  ∀ r s q r' s' q', 0 < r' → r' ≤ r → 0 < s' → s' ≤ s → 0 < q' → q' ≤ q →
    P r s q → P r' s' q'

/-- 若最小阈值上的剪枝谓词为假，则不存在任何不少于阈值的证书参数元组。 -/
theorem prune_false_blocks
    {P : Nat → Nat → Nat → Prop} {rReq sReq qReq : Nat}
    (hdown : DownClosed3 P)
    (hrReq : 0 < rReq) (hsReq : 0 < sReq) (hqReq : 0 < qReq)
    (hfalse : ¬ P rReq sReq qReq) :
    ∀ r s q, rReq ≤ r → sReq ≤ s → qReq ≤ q → ¬ P r s q := by
  intro r s q hr hs hq hp
  exact hfalse (hdown r s q rReq sReq qReq hrReq hr hsReq hs hqReq hq hp)

/-- 把“最小阈值”与单调性合并：若证书参数满足请求界，则它在最小阈值上必能过剪枝。 -/
theorem certificate_passes_prune
    {P : Nat → Nat → Nat → Prop} {rReq sReq qReq r s q : Nat}
    (hdown : DownClosed3 P)
    (hrReq : 0 < rReq) (hsReq : 0 < sReq) (hqReq : 0 < qReq)
    (hrle : rReq ≤ r) (hsle : sReq ≤ s) (hqle : qReq ≤ q)
    (hcert : P r s q) : P rReq sReq qReq :=
  hdown r s q rReq sReq qReq hrReq hrle hsReq hsle hqReq hqle hcert

/-- `ripple` 的阈值选择正确性：若 `rReq` 是满足请求界的最小分母，且证书分母
`rCert` 也满足请求界，则 `rReq ≤ rCert`。 -/
theorem required_ripple_le_certificate {Ln Ld rReq rCert : Nat}
    (hmin : LeastOK (fun r => RippleOK r Ln Ld) rReq)
    (hcert : RippleOK rCert Ln Ld) : rReq ≤ rCert :=
  hmin.le_of_ok hcert

/-- `stop` 的阈值选择正确性。 -/
theorem required_stop_le_certificate {Ln Ld qReq qCert : Nat}
    (hmin : LeastOK (fun q => StopOK q Ln Ld) qReq)
    (hcert : StopOK qCert Ln Ld) : qReq ≤ qCert :=
  hmin.le_of_ok hcert

/-- 端到端剪枝正确性：最小纹波/阻带阈值上的谓词同时接受单调证书谓词 `P`，
则任何满足请求界的证书参数在剪枝阈值上也通过。 -/
theorem phase_prune_of_ripple_stop_thresholds
    {P : Nat → Nat → Nat → Prop} {LnR LdR LnQ LdQ rReq qReq rCert sCert qCert sReq : Nat}
    (hdown : DownClosed3 P)
    (hrReq : 0 < rReq) (hsReq : 0 < sReq) (hqReq : 0 < qReq)
    (hrmin : LeastOK (fun r => RippleOK r LnR LdR) rReq)
    (hqmin : LeastOK (fun q => StopOK q LnQ LdQ) qReq)
    (hrcert : RippleOK rCert LnR LdR)
    (hqcert : StopOK qCert LnQ LdQ)
    (hsle : sReq ≤ sCert)
    (hcert : P rCert sCert qCert) :
    P rReq sReq qReq := by
  have hrle : rReq ≤ rCert := required_ripple_le_certificate hrmin hrcert
  have hqle : qReq ≤ qCert := required_stop_le_certificate hqmin hqcert
  exact certificate_passes_prune hdown hrReq hsReq hqReq hrle hsle hqle hcert

/-- `up = 1` 且单行系数关于中心对称（对应 Rust 的 `symmetric_row` 判定）。 -/
def SymmetricRow (up half : Nat) (coeffs : Nat → Nat) : Prop :=
  up = 1 ∧ ∀ j, j ≤ half → coeffs j = coeffs (2 * half - j)

/-- 纹波与复误差两个请求界的合并最小阈值等于各自最小阈值的最大值。 -/
theorem least_ripple_max {Ln1 Ld1 Ln2 Ld2 r1 r2 : Nat}
    (hpos1 : 0 < r1) (hpos2 : 0 < r2)
    (h1 : LeastOK (fun r => RippleOK r Ln1 Ld1) r1)
    (h2 : LeastOK (fun r => RippleOK r Ln2 Ld2) r2) :
    LeastOK (fun r => RippleOK r Ln1 Ld1 ∧ RippleOK r Ln2 Ld2)
      (Nat.max r1 r2) := by
  refine ⟨?_, ?_⟩
  · constructor
    · exact RippleOK_mono_up (by omega : 1 ≤ r1) (Nat.le_max_left r1 r2) h1.ok
    · exact RippleOK_mono_up (by omega : 1 ≤ r2) (Nat.le_max_right r1 r2) h2.ok
  · intro y hy
    have h1y : r1 ≤ y := h1.least y hy.1
    have h2y : r2 ≤ y := h2.least y hy.2
    exact Nat.max_le_of_le_of_le h1y h2y

/-- 无斜率要求的相位谓词剪枝：参数 `r`/`q` 单调向下封闭，在最小阈值上为假
即排除所有更大的证书参数。 -/
theorem no_slope_prune_false_blocks
    {Q : Nat → Nat → Prop} {rReq qReq : Nat}
    (hdown : ∀ r q r' q', 0 < r' → r' ≤ r → 0 < q' → q' ≤ q → Q r q → Q r' q')
    (hrReq : 0 < rReq) (hqReq : 0 < qReq)
    (hfalse : ¬ Q rReq qReq) :
    ∀ r q, rReq ≤ r → qReq ≤ q → ¬ Q r q := by
  intro r q hr hq hQ
  exact hfalse (hdown r q rReq qReq hrReq hr hqReq hq hQ)

/-- 对称行剪枝的端到端正确性：合并纹波/复误差最小阈值与阻带最小阈值上的无斜率
相位谓词为假时，不存在同时满足两个请求界与阻带请求的证书。 -/
theorem symmetric_phase_prune_sound
    {Q : Nat → Nat → Prop}
    {LnR LdR LnC LdC LnQ LdQ : Nat}
    {rRipple rComplex qReq rCert qCert : Nat}
    (hdown : ∀ r q r' q', 0 < r' → r' ≤ r → 0 < q' → q' ≤ q → Q r q → Q r' q')
    (hrRipple : 0 < rRipple) (hrComplex : 0 < rComplex) (hqReq : 0 < qReq)
    (hminRipple : LeastOK (fun r => RippleOK r LnR LdR) rRipple)
    (hminComplex : LeastOK (fun r => RippleOK r LnC LdC) rComplex)
    (hminStop : LeastOK (fun q => StopOK q LnQ LdQ) qReq)
    (hcertRipple : RippleOK rCert LnR LdR)
    (hcertComplex : RippleOK rCert LnC LdC)
    (hcertStop : StopOK qCert LnQ LdQ)
    (hcertPhase : Q rCert qCert)
    (hfalse : ¬ Q (Nat.max rRipple rComplex) qReq) :
    False := by
  have hminBoth := least_ripple_max hrRipple hrComplex hminRipple hminComplex
  have hrLe : Nat.max rRipple rComplex ≤ rCert :=
    hminBoth.least rCert ⟨hcertRipple, hcertComplex⟩
  have hqLe : qReq ≤ qCert := required_stop_le_certificate hminStop hcertStop
  have hrReqPos : 0 < Nat.max rRipple rComplex :=
    Nat.lt_of_lt_of_le hrRipple (Nat.le_max_left rRipple rComplex)
  have hQ := hdown rCert qCert (Nat.max rRipple rComplex) qReq
    hrReqPos hrLe hqReq hqLe hcertPhase
  exact hfalse hQ

/-- 对称行入口：在 `SymmetricRow` 前提下，合并阈值剪枝失败可排除任何满足纹波、
复误差与阻带请求的相位证书参数。 -/
theorem symmetric_row_phase_prune_sound
    {up half : Nat} {coeffs : Nat → Nat} (_hrow : SymmetricRow up half coeffs)
    {Q : Nat → Nat → Prop}
    {LnR LdR LnC LdC LnQ LdQ : Nat}
    {rRipple rComplex qReq rCert qCert : Nat}
    (hdown : ∀ r q r' q', 0 < r' → r' ≤ r → 0 < q' → q' ≤ q → Q r q → Q r' q')
    (hrRipple : 0 < rRipple) (hrComplex : 0 < rComplex) (hqReq : 0 < qReq)
    (hminRipple : LeastOK (fun r => RippleOK r LnR LdR) rRipple)
    (hminComplex : LeastOK (fun r => RippleOK r LnC LdC) rComplex)
    (hminStop : LeastOK (fun q => StopOK q LnQ LdQ) qReq)
    (hcertRipple : RippleOK rCert LnR LdR)
    (hcertComplex : RippleOK rCert LnC LdC)
    (hcertStop : StopOK qCert LnQ LdQ)
    (hcertPhase : Q rCert qCert)
    (hfalse : ¬ Q (Nat.max rRipple rComplex) qReq) :
    False :=
  symmetric_phase_prune_sound hdown hrRipple hrComplex hqReq hminRipple hminComplex
    hminStop hcertRipple hcertComplex hcertStop hcertPhase hfalse

end CertPrune

end Yue
