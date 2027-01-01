import Yue.CertPrune

/-!
# 阈值二分搜索的整数模型

`crates/yue-resample/src/cert.rs` 的 `required_ripple_den`/`required_stop_den`
（以及 `required_slope`）用同一个二分循环在单调布尔谓词上找最小可行参数：
`lo = 1`、`hi = MAX_GAIN_DEN`，每轮取 `mid = lo + (hi - lo) / 2`，
若 `ok mid` 则 `hi = mid`，否则 `lo = mid + 1`，循环结束后返回 `lo`（若 `hi`
处本身不满足则返回 `None`）。

本模块给出这个循环的纯函数模型 `searchMinAux`/`searchMin`，在 `ok` 对参数
向上单调且初值 `lo` 以下全为假的前提下，证明返回值是满足 `ok` 的最小自然数
（`LeastOK`）。随后把该模型实例化到 `Yue.CertPrune` 的 `RippleOK`/`StopOK`，
补上 `required_ripple_den`/`required_stop_den` 与阈值定理之间缺失的搜索算法环。
-/

namespace Yue

namespace CertSearch

open CertPrune

/-- 带燃料的二分搜索：燃料至少为 `hi - lo` 时每次递归都会严格缩短区间。 -/
def searchMinAux (ok : Nat → Bool) : Nat → Nat → Nat → Nat
  | 0, lo, _hi => lo
  | fuel + 1, lo, hi =>
      if lo < hi then
        let mid := lo + (hi - lo) / 2
        if ok mid then searchMinAux ok fuel lo mid
        else searchMinAux ok fuel (mid + 1) hi
      else lo

/-- 以区间长度 `hi - lo` 为燃料的最小可行参数二分搜索。 -/
def searchMin (ok : Nat → Bool) (lo hi : Nat) : Nat :=
  searchMinAux ok (hi - lo) lo hi

/-- 二分搜索的正确性：若 `ok` 向上单调、`lo` 以下全为假且 `ok hi` 为真，
则返回值是满足 `ok` 的最小自然数。 -/
theorem searchMinAux_spec (ok : Nat → Bool)
    (hmono : ∀ a b, a ≤ b → ok a = true → ok b = true) :
    ∀ (fuel lo hi : Nat), lo ≤ hi → hi - lo ≤ fuel → ok hi = true →
      (∀ y < lo, ok y = false) →
      ok (searchMinAux ok fuel lo hi) = true ∧
        ∀ y < searchMinAux ok fuel lo hi, ok y = false := by
  intro fuel
  induction fuel with
  | zero =>
      intro lo hi hle hdiff hhi hbelow
      have hlohi : lo = hi := by omega
      subst hlohi
      simp only [searchMinAux]
      exact ⟨hhi, hbelow⟩
  | succ fuel ih =>
      intro lo hi hle hdiff hhi hbelow
      by_cases hlt : lo < hi
      · have hstep : searchMinAux ok (fuel + 1) lo hi =
            (if ok (lo + (hi - lo) / 2) = true then
              searchMinAux ok fuel lo (lo + (hi - lo) / 2)
            else
              searchMinAux ok fuel (lo + (hi - lo) / 2 + 1) hi) := by
          simp only [searchMinAux, ite_eq_left hlt]
        rw [hstep]
        let mid := lo + (hi - lo) / 2
        have hmiddef : lo + (hi - lo) / 2 = mid := rfl
        have hmid_eq : mid = lo + (hi - lo) / 2 := rfl
        rw [hmiddef]
        have hdpos : 0 < hi - lo := by omega
        have hmid_ge : lo ≤ mid := by omega
        have hdiv_lt : (hi - lo) / 2 < hi - lo :=
          Nat.div_lt_self hdpos (by decide : 1 < 2)
        have hmid_lt : mid < hi := by omega
        cases hm : ok mid with
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hbelow' : ∀ y < mid + 1, ok y = false := by
              intro y hy
              have hyLe : y ≤ mid := by omega
              cases hyok : ok y with
              | false => rfl
              | true =>
                  have := hmono y mid hyLe hyok
                  rw [hm] at this
                  contradiction
            have hdiffsub : hi - (mid + 1) ≤ fuel := by omega
            exact ih (mid + 1) hi (by omega) hdiffsub hhi hbelow'
        | true =>
            simp only [↓reduceIte]
            have hdiffsub : mid - lo ≤ fuel := by omega
            exact ih lo mid hmid_ge hdiffsub hm hbelow
      · have hlohi : lo = hi := by omega
        subst hlohi
        simp only [searchMinAux, ite_eq_right hlt]
        exact ⟨hhi, hbelow⟩

/-- 无燃料版本：`searchMin` 返回 `ok` 的最小满足者。 -/
theorem searchMin_leastOK (ok : Nat → Bool)
    (hmono : ∀ a b, a ≤ b → ok a = true → ok b = true)
    {lo hi : Nat} (hle : lo ≤ hi) (hhi : ok hi = true)
    (hbelow : ∀ y < lo, ok y = false) :
    LeastOK (fun n => ok n = true) (searchMin ok lo hi) := by
  have h := searchMinAux_spec ok hmono (hi - lo) lo hi hle (Nat.le_refl _) hhi hbelow
  refine ⟨h.1, ?_⟩
  intro y hy
  by_cases hle' : searchMin ok lo hi ≤ y
  · exact hle'
  · exfalso
    have hyfalse := h.2 y (Nat.lt_of_not_le hle')
    rw [hyfalse] at hy
    contradiction

/-- `RippleOK` 的布尔判定版本（与 Rust `ok(mid)` 闭包对应）。 -/
def rippleOKB (r Ln Ld : Nat) : Bool :=
  decide (1 * Ld ≤ Ln * (2 * r - 1))

/-- `StopOK` 的布尔判定版本。 -/
def stopOKB (q Ln Ld : Nat) : Bool :=
  decide (1 * Ld ≤ Ln * q)

theorem rippleOKB_eq_true {r Ln Ld : Nat} :
    rippleOKB r Ln Ld = true ↔ RippleOK r Ln Ld := by
  simp only [rippleOKB, RippleOK, RatioLe]
  exact decide_eq_true_iff

theorem stopOKB_eq_true {q Ln Ld : Nat} :
    stopOKB q Ln Ld = true ↔ StopOK q Ln Ld := by
  simp only [stopOKB, StopOK, RatioLe]
  exact decide_eq_true_iff

/-- 正分母下 `0` 不满足纹波界。 -/
theorem rippleOKB_zero_false {Ln Ld : Nat} (hLd : 0 < Ld) :
    rippleOKB 0 Ln Ld = false := by
  apply decide_eq_false
  simp only [Nat.one_mul, Nat.mul_zero]
  omega

/-- 正分母下纹波布尔谓词对参数向上单调。 -/
theorem rippleOKB_mono {Ln Ld : Nat} (hLd : 0 < Ld) :
    ∀ a b, a ≤ b → rippleOKB a Ln Ld = true →
      rippleOKB b Ln Ld = true := by
  intro a b hab ha
  rw [rippleOKB_eq_true] at ha ⊢
  have ha1 : 1 ≤ a := by
    by_cases h1 : 1 ≤ a
    · exact h1
    · exfalso
      have ha0 : a = 0 := by omega
      subst ha0
      unfold RippleOK RatioLe at ha
      simp at ha
      omega
  exact RippleOK_mono_up ha1 hab ha

/-- 正分母下 `0` 不满足阻带界。 -/
theorem stopOKB_zero_false {Ln Ld : Nat} (hLd : 0 < Ld) :
    stopOKB 0 Ln Ld = false := by
  apply decide_eq_false
  simp only [Nat.one_mul, Nat.mul_zero]
  omega

/-- 正分母下阻带布尔谓词对参数向上单调。 -/
theorem stopOKB_mono {Ln Ld : Nat} (_hLd : 0 < Ld) :
    ∀ a b, a ≤ b → stopOKB a Ln Ld = true →
      stopOKB b Ln Ld = true := by
  intro a b hab ha
  rw [stopOKB_eq_true] at ha ⊢
  exact StopOK_mono_up hab ha

/-- `required_ripple_den` 的精确搜索模型：在 `[1, hi]` 上二分所得正是
`RippleOK` 的最小自然数阈值。 -/
theorem searchMin_ripple_leastOK {Ln Ld hi : Nat} (hLd : 0 < Ld)
    (hhiPos : 1 ≤ hi) (hhi : rippleOKB hi Ln Ld = true) :
    LeastOK (fun r => RippleOK r Ln Ld)
      (searchMin (rippleOKB · Ln Ld) 1 hi) := by
  have hleast := searchMin_leastOK (rippleOKB · Ln Ld)
    (rippleOKB_mono (Ln := Ln) (Ld := Ld) hLd) hhiPos hhi (by
      intro y hy
      have hy0 : y = 0 := by omega
      subst hy0
      exact rippleOKB_zero_false hLd)
  refine ⟨(rippleOKB_eq_true).mp hleast.ok, ?_⟩
  intro y hy
  exact hleast.least y ((rippleOKB_eq_true).mpr hy)

/-- `required_stop_den` 的精确搜索模型：在 `[1, hi]` 上二分所得正是
`StopOK` 的最小自然数阈值。 -/
theorem searchMin_stop_leastOK {Ln Ld hi : Nat} (hLd : 0 < Ld)
    (hhiPos : 1 ≤ hi) (hhi : stopOKB hi Ln Ld = true) :
    LeastOK (fun q => StopOK q Ln Ld)
      (searchMin (stopOKB · Ln Ld) 1 hi) := by
  have hleast := searchMin_leastOK (stopOKB · Ln Ld)
    (stopOKB_mono (Ln := Ln) (Ld := Ld) hLd) hhiPos hhi (by
      intro y hy
      have hy0 : y = 0 := by omega
      subst hy0
      exact stopOKB_zero_false hLd)
  refine ⟨(stopOKB_eq_true).mp hleast.ok, ?_⟩
  intro y hy
  exact hleast.least y ((stopOKB_eq_true).mpr hy)

end CertSearch

end Yue
