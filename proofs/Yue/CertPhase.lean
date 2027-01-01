import Yue.CertPrune
import Yue.CertSearch
import Yue.CertSlope
import Yue.CertQuantize

/-!
# `phases_can_meet_spec` 的相位谓词与多相循环模型

本模块推进 `crates/yue-resample/src/cert.rs::phases_can_meet_spec` 的整数语义：

* 用 `Int` 代数建模 `PreparedPower::ok`：`ds`、`first`、`tail_mass`、`energy`
  均为任意精度整数，`powerOK` 精确写出 Rust 中的
  `0 < ds ∧ 0 < den ∧ den * (|ds*(energy-goal)+first| + tail_mass) ≤ tolerance*ds`；
  给出对应的布尔判定 `powerOKB` 及其正确性；
* 建模每一相的纹波检查、导数（斜率）检查与阻带检查，以及
  `for phase in 0..up` 的全相循环 `phasesLoopAt` / 布尔版 `phasesLoopB`；
* 证明 `powerOK` 对分母单调（分母越小越容易通过），由此推出全相谓词对
  `(ripple, slope, q)` 三参数的 `DownClosed3` 单调性；
* 把全相谓词接到 `Yue.CertPrune.phase_prune_of_ripple_stop_thresholds`：
  若全相循环在请求最小阈值 `(rReq, sReq, qReq)` 上失败，则任何满足请求界且
  `ripple/slope/stop` 不小于阈值的实际证书参数都无法通过该全相循环。

不建模的部分（仍是接口前提）：
* `BigInt` 的小端 32 位肢表示与 `add/sub/mul/mul_i64/等` 的逐肢运算，这里以
  `Int` 值语义替代，只证明代数层的判定公式与单调性；
* `prepare_pass_phase` / `prepare_stop_phase` 中自相关、`backward`、`sweep`
  如何产生 `PreparedPower` 的数值字段；
* `pass_cover` / `stop_cover` 的 `best_ratio_above` 具体有理数计算；
* `coeffs` 切行、行和 `sum == ONE` 的求和实现及 `quantize_*` 之后的完整前置
  控制流（量化与阈值搜索本身已分别由 `Yue.CertQuantize`/`Yue.CertSearch`/
  `Yue.CertSlope` 建模）。
-/

namespace Yue

namespace CertPhase

open CertPrune CertSearch CertSlope CertQuantize

/-- Rust `ONE = 1 << 30`。 -/
def ONE : Nat := 1073741824

/-- `h^2 = ONE^2`，对应 Rust `h2`（`h = BigInt::from_i64(ONE)`）。 -/
def h2Int : Int := Int.ofNat (ONE * ONE)

/-- 导数容差 `(up*h)^2`，对应 `derivative_tolerance = u_h * u_h`。 -/
def derivTol (up : Nat) : Int := Int.ofNat ((up * ONE) * (up * ONE))

/-- 用于非负绝对值的整数函数；与 Rust `BigInt::abs` 的非负整数值对应。 -/
def intAbs (x : Int) : Int := if x < 0 then -x else x

theorem intAbs_nonneg (x : Int) : 0 ≤ intAbs x := by
  unfold intAbs
  by_cases h : x < 0 <;> simp [h] <;> omega

/-- `PreparedPower` 的四个整数字段，对应 Rust 结构体 `PreparedPower`。 -/
structure PreparedPower where
  ds : Int
  first : Int
  tailMass : Int
  energy : Int
deriving DecidableEq, Repr

/-- `tail_mass` 是若干 `BigInt::abs` 之和，因此非负。 -/
def PreparedPower.WellFormed (p : PreparedPower) : Prop :=
  0 ≤ p.tailMass

/-- Rust `PreparedPower::ok` 的精确整数谓词。 -/
def powerOK (p : PreparedPower) (goal tolerance den : Int) : Prop :=
  0 < p.ds ∧ 0 < den ∧
    den * (intAbs (p.ds * (p.energy - goal) + p.first) + p.tailMass) ≤
      tolerance * p.ds

/-- `PreparedPower::ok` 的布尔版本（所有比较与 `BigInt::is_positive` 的布尔组合）。 -/
def powerOKB (p : PreparedPower) (goal tolerance den : Int) : Bool :=
  decide (0 < p.ds) && decide (0 < den) &&
    decide (den * (intAbs (p.ds * (p.energy - goal) + p.first) + p.tailMass) ≤
      tolerance * p.ds)

theorem powerOKB_eq_true {p : PreparedPower} {goal tolerance den : Int} :
    powerOKB p goal tolerance den = true ↔ powerOK p goal tolerance den := by
  unfold powerOKB powerOK
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro h
    exact ⟨h.1.1, h.1.2, h.2⟩
  · intro h
    exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩

/-- 分母越小，`PreparedPower::ok` 越容易通过（在 `tail_mass ≥ 0` 前提下的向下封闭）。 -/
theorem powerOK_mono_den {p : PreparedPower} {goal tolerance den1 den2 : Int}
    (htail : p.WellFormed) (hden1 : 0 < den1) (hle : den1 ≤ den2)
    (hok : powerOK p goal tolerance den2) :
    powerOK p goal tolerance den1 := by
  unfold powerOK at hok ⊢
  obtain ⟨hds, _hden2, hineq⟩ := hok
  refine ⟨hds, hden1, ?_⟩
  have hmass : 0 ≤ intAbs (p.ds * (p.energy - goal) + p.first) + p.tailMass :=
    Int.add_nonneg (intAbs_nonneg _) htail
  have hstep : den1 * (intAbs (p.ds * (p.energy - goal) + p.first) + p.tailMass) ≤
      den2 * (intAbs (p.ds * (p.energy - goal) + p.first) + p.tailMass) :=
    Int.mul_le_mul_of_nonneg_right hle hmass
  exact Int.le_trans hstep hineq

/-- 通带单相的纹波与导数两个 `PreparedPower`。 -/
structure PassPhase where
  ripple : PreparedPower
  slope : PreparedPower
deriving DecidableEq, Repr

def PassPhase.WellFormed (pp : PassPhase) : Prop :=
  pp.ripple.WellFormed ∧ pp.slope.WellFormed

/-- 单相纹波检查：`ripple.ok(&h2, &h2, &r_big)`。 -/
def ripplePhaseOK (pp : PassPhase) (r : Nat) : Prop :=
  powerOK pp.ripple h2Int h2Int (Int.ofNat r)

/-- 单相导数检查：`slope.ok(&zero, &derivative_tolerance, &s^2)`。 -/
def slopePhaseOK (pp : PassPhase) (up s : Nat) : Prop :=
  powerOK pp.slope 0 (derivTol up) (Int.ofNat (s * s))

/-- 单相阻带检查：`stop.ok(&zero, &h2, &q^2)`。 -/
def stopPhaseOK (p : PreparedPower) (q : Nat) : Prop :=
  powerOK p 0 h2Int (Int.ofNat (q * q))

theorem ripplePhaseOK_mono {pp : PassPhase} {r r' : Nat}
    (htail : pp.ripple.WellFormed) (hr' : 0 < r') (hle : r' ≤ r)
    (hok : ripplePhaseOK pp r) : ripplePhaseOK pp r' :=
  powerOK_mono_den htail (Int.ofNat_lt.mpr hr') (Int.ofNat_le.mpr hle) hok

theorem slopePhaseOK_mono {pp : PassPhase} {up s s' : Nat}
    (htail : pp.slope.WellFormed) (hs' : 0 < s') (hle : s' ≤ s)
    (hok : slopePhaseOK pp up s) : slopePhaseOK pp up s' := by
  apply powerOK_mono_den htail
  · exact Int.ofNat_lt.mpr (Nat.mul_pos hs' hs')
  · exact Int.ofNat_le.mpr (Nat.mul_le_mul hle hle)
  · exact hok

theorem stopPhaseOK_mono {p : PreparedPower} {q q' : Nat}
    (htail : p.WellFormed) (hq' : 0 < q') (hle : q' ≤ q)
    (hok : stopPhaseOK p q) : stopPhaseOK p q' := by
  apply powerOK_mono_den htail
  · exact Int.ofNat_lt.mpr (Nat.mul_pos hq' hq')
  · exact Int.ofNat_le.mpr (Nat.mul_le_mul hle hle)
  · exact hok

/-- 单相检查命题：行和、纹波、可选导数、可选阻带。 -/
def phaseCheckAt (rowOK : Prop) (pp : PassPhase) (stop : PreparedPower)
    (needSlope needStop : Bool) (up r s q : Nat) : Prop :=
  rowOK ∧ ripplePhaseOK pp r ∧
    (needSlope = true → slopePhaseOK pp up s) ∧
    (needStop = true → stopPhaseOK stop q)

/-- 三个单相布尔判定，分别对应 Rust 中 ripple/slope/stop 的 `ok` 调用。 -/
def ripplePhaseB (pp : PassPhase) (r : Nat) : Bool :=
  powerOKB pp.ripple h2Int h2Int (Int.ofNat r)

def slopePhaseB (pp : PassPhase) (up s : Nat) : Bool :=
  powerOKB pp.slope 0 (derivTol up) (Int.ofNat (s * s))

def stopPhaseB (p : PreparedPower) (q : Nat) : Bool :=
  powerOKB p 0 h2Int (Int.ofNat (q * q))

/-- 单相检查的布尔版本，对应 `phases_can_meet_spec` 循环体中的合取。 -/
def phaseCheckB (rowOK : Bool) (pp : PassPhase) (stop : PreparedPower)
    (needSlope needStop : Bool) (up r s q : Nat) : Bool :=
  rowOK && ripplePhaseB pp r &&
    (!needSlope || slopePhaseB pp up s) &&
    (!needStop || stopPhaseB stop q)

theorem phaseCheckB_eq_true {rowOK : Bool} {pp : PassPhase} {stop : PreparedPower}
    {needSlope needStop : Bool} {up r s q : Nat} :
    phaseCheckB rowOK pp stop needSlope needStop up r s q = true ↔
      rowOK = true ∧ ripplePhaseOK pp r ∧
        (needSlope = true → slopePhaseOK pp up s) ∧
        (needStop = true → stopPhaseOK stop q) := by
  unfold phaseCheckB ripplePhaseB slopePhaseB stopPhaseB
  by_cases hs : needSlope = true <;> by_cases ht : needStop = true <;>
    simp [hs, ht, Bool.and_eq_true, powerOKB_eq_true,
      ripplePhaseOK, slopePhaseOK, stopPhaseOK, and_assoc]

/-- 全相循环谓词：对每个 `phase < up` 检查 `phaseCheckAt`。 -/
def phasesLoopAt (up : Nat) (rowOK : Nat → Prop) (pass : Nat → PassPhase)
    (stop : Nat → PreparedPower) (needSlope needStop : Bool)
    (r s q : Nat) : Prop :=
  ∀ p, p < up → phaseCheckAt (rowOK p) (pass p) (stop p)
    needSlope needStop up r s q

/-- 全相循环的布尔版本：`(List.range up).all` 对每相调用 `phaseCheckB`。 -/
def phasesLoopB (up : Nat) (rowOK : Nat → Bool) (pass : Nat → PassPhase)
    (stop : Nat → PreparedPower) (needSlope needStop : Bool)
    (r s q : Nat) : Bool :=
  (List.range up).all (fun p =>
    phaseCheckB (rowOK p) (pass p) (stop p) needSlope needStop up r s q)

theorem phasesLoopB_eq_true {up : Nat} {rowOK : Nat → Bool}
    {pass : Nat → PassPhase} {stop : Nat → PreparedPower}
    {needSlope needStop : Bool} {r s q : Nat} :
    phasesLoopB up rowOK pass stop needSlope needStop r s q = true ↔
      ∀ p, p < up →
        rowOK p = true ∧ ripplePhaseOK (pass p) r ∧
          (needSlope = true → slopePhaseOK (pass p) up s) ∧
          (needStop = true → stopPhaseOK (stop p) q) := by
  unfold phasesLoopB
  rw [List.all_eq_true]
  constructor
  · intro h p hp
    exact (phaseCheckB_eq_true (needSlope := needSlope) (needStop := needStop)).mp
      (h p (List.mem_range.mpr hp))
  · intro h p hp
    exact (phaseCheckB_eq_true (needSlope := needSlope) (needStop := needStop)).mpr
      (h p (List.mem_range.mp hp))

/-- 全相谓词对 `(r, s, q)` 的三参数向下封闭性：只要每相的两个
`PreparedPower.tailMass` 非负，分母同时变小时检查仍通过。 -/
theorem phasesLoopAt_downclosed {up : Nat} {rowOK : Nat → Prop}
    {pass : Nat → PassPhase} {stop : Nat → PreparedPower}
    {needSlope needStop : Bool}
    (hpass : ∀ p, p < up → (pass p).WellFormed)
    (hstop : ∀ p, p < up → (stop p).WellFormed) :
    DownClosed3 (fun r s q =>
      phasesLoopAt up rowOK pass stop needSlope needStop r s q) := by
  intro r s q r' s' q' hr' hr hs' hs hq' hq hloop p hp
  have h := hloop p hp
  refine ⟨h.1, ?_, ?_, ?_⟩
  · exact ripplePhaseOK_mono (hpass p hp).1 hr' hr h.2.1
  · intro hneed
    exact slopePhaseOK_mono (hpass p hp).2 hs' hs (h.2.2.1 hneed)
  · intro hneed
    exact stopPhaseOK_mono (hstop p hp) hq' hq (h.2.2.2 hneed)

/-- 相位剪枝的端到端正确性：若全相循环在请求最小阈值上失败，且实际证书的
`ripple`/`stop` 参数满足请求界、`slope` 不小于请求最小阈值、并且实际参数能
通过同一个全相循环，则矛盾。即：全相循环在最小阈值上为假时，任何满足请求
规格的证书都不可能通过该循环。 -/
theorem phasesLoopAt_prune_sound {up : Nat} {rowOK : Nat → Prop}
    {pass : Nat → PassPhase} {stop : Nat → PreparedPower}
    {needSlope needStop : Bool}
    (hpass : ∀ p, p < up → (pass p).WellFormed)
    (hstop : ∀ p, p < up → (stop p).WellFormed)
    {LnR LdR LnQ LdQ rReq sReq qReq rCert sCert qCert : Nat}
    (hrReq : 0 < rReq) (hsReq : 0 < sReq) (hqReq : 0 < qReq)
    (hrmin : LeastOK (fun r => RippleOK r LnR LdR) rReq)
    (hqmin : LeastOK (fun q => StopOK q LnQ LdQ) qReq)
    (hrcert : RippleOK rCert LnR LdR)
    (hqcert : StopOK qCert LnQ LdQ)
    (hsle : sReq ≤ sCert)
    (hcert : phasesLoopAt up rowOK pass stop needSlope needStop rCert sCert qCert)
    (hfalse : ¬ phasesLoopAt up rowOK pass stop needSlope needStop rReq sReq qReq) :
    False :=
  hfalse
    (CertPrune.phase_prune_of_ripple_stop_thresholds
      (P := fun r s q =>
        phasesLoopAt up rowOK pass stop needSlope needStop r s q)
      (phasesLoopAt_downclosed hpass hstop)
      hrReq hsReq hqReq hrmin hqmin hrcert hqcert hsle hcert)

end CertPhase

end Yue
