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

end CertPrune

end Yue
