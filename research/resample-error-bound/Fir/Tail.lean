module

public import Fir.M2

/-!
# Blackman 加窗 sinc 的单侧有限尾和

设 `xⱼ = n + j + 1 + t`、`wⱼ = window (xⱼ / (K+1)) / xⱼ`，
`cⱼ = cos (π b (xⱼ − 1/2))`。对 `0 < b ≤ 1`、`b x₀ ≥ 1`，目标是证明
`|∑_{j < L} proto b xⱼ · window (xⱼ / (K+1))| ≤ 1/π`，不限制 `t` 的符号或 `L`。

乘以 `2π sin (π b/2)` 后每项等于 `wⱼ (cⱼ − cⱼ₊₁)`。对非负递减权重做有限分部求和，
总量绝对值至多 `2w₀`；再用 `w₀ ≤ b ≤ sin (π b/2)`。估计的是带符号的和，不是绝对值之和。
-/

@[expose] public section

noncomputable section
open Real Finset
namespace Fir

/-- 对任意 `0 ≤ x ≤ y`，Blackman 窗在非负半轴上不增，包括 `1` 处与以后的零延拓。 -/
theorem window_antitone_nonneg {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    window y ≤ window x := by
  by_cases hy : |y| < 1
  · have hx1 : |x| < 1 := by
      rw [abs_of_nonneg hx]
      exact hxy.trans_lt ((le_abs_self y).trans_lt hy)
    have hc := Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hx)
      (mul_le_of_le_one_right Real.pi_pos.le ((le_abs_self y).trans hy.le))
      (mul_le_mul_of_nonneg_left hxy Real.pi_pos.le)
    have hf : 0 ≤ 25 + 8 * (cos (π*x) + cos (π*y)) := by
      linarith [Real.neg_one_le_cos (π*x), Real.neg_one_le_cos (π*y)]
    simp only [window, ite_eq_left hx1, ite_eq_left hy, inside, mul_assoc 2 π, Real.cos_two_mul]
    linarith only [mul_nonneg (sub_nonneg.mpr hc) hf]
  · rw [window, ite_eq_right hy]
    exact (window_bounds x).1

-- 分部求和：两个端点和权重差贡献的界分别是 w₀、w_L 和 w₀ − w_L。
private theorem weighted_diff_bound (w c : ℕ → ℝ) (hw : ∀ j, 0 ≤ w j)
    (hd : ∀ j, w (j+1) ≤ w j) (hc : ∀ j, |c j| ≤ 1) (L : ℕ) :
    |∑ j ∈ range L, w j * (c j - c (j+1))| ≤ 2 * w 0 := by
  have hmul {a : ℝ} (ha : 0 ≤ a) (j : ℕ) : |a * c j| ≤ a := by
    rw [abs_mul, abs_of_nonneg ha]
    exact mul_le_of_le_one_right ha (hc j)
  have htel : (∑ j ∈ range L, w j * (c j - c (j+1))) =
      w 0 * c 0 - w L * c L - ∑ j ∈ range L, (w j - w (j+1)) * c (j+1) := by
    rw [← sum_range_sub' (fun j => w j * c j) L, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    ring
  have hdiff : |∑ j ∈ range L, (w j - w (j+1)) * c (j+1)| ≤ w 0 - w L := by
    rw [← sum_range_sub' w L]
    exact (abs_sum_le_sum_abs _ _).trans
      (sum_le_sum fun j _ => hmul (sub_nonneg.mpr (hd j)) (j+1))
  rw [htel]
  have hend := (abs_sub _ _).trans (add_le_add (hmul (hw 0) 0) (hmul (hw L) L))
  exact (abs_sub _ _).trans ((add_le_add hend hdiff).trans_eq (by ring))

-- 半步余弦差恰为 2 sin(π b/2) sin(π b x)；仅对正的 b、x 约分。
private theorem scaled_window_term {b x : ℝ} (hb : 0 < b) (hx : 0 < x) (v : ℝ) :
    2 * π * sin (π/2*b) * (proto b x * v) =
      v / x * (cos (π*b*(x - 1/2)) - cos (π*b*(x + 1 - 1/2))) := by
  have hc : cos (π*b*(x - 1/2)) - cos (π*b*(x + 1 - 1/2)) =
      2 * sin (π/2*b) * sin (π*b*x) := by
    rw [show π*b*(x - 1/2) = π*b*x - π/2*b by ring,
        show π*b*(x + 1 - 1/2) = π*b*x + π/2*b by ring, Real.cos_sub, Real.cos_add]
    ring
  rw [hc, proto, Real.sinc_of_ne_zero (by positivity)]
  field_simp

/-- `0 < b ≤ 1` 且首项已到达或越过 sinc 第一正零点时，任意 `L` 项的单侧加窗尾和
的绝对值至多 `1/π`。`t` 可以为负，`K` 和 `L` 无大小关系，包含空和及窗外项。 -/
theorem sinc_tail_bound (K n L : ℕ) {b t : ℝ} (hb : b ∈ Set.Ioc (0:ℝ) 1)
    (hstart : 1 ≤ b * ((n:ℝ)+1+t)) :
    |∑ j ∈ range L, (proto b (((n+j:ℕ):ℝ)+1+t) *
      window ((((n+j:ℕ):ℝ)+1+t) / (K+1:ℝ)))| ≤ 1 / π := by
  let x (j : ℕ) := ((n+j:ℕ):ℝ) + 1 + t
  let w (j : ℕ) := window (x j / (K+1:ℝ)) / x j
  let c (j : ℕ) := cos (π*b*(x j - 1/2))
  have hstep (j : ℕ) : x (j+1) = x j + 1 := by unfold x; push_cast; ring
  have hx (j : ℕ) : 0 < x j := by
    induction j with
    | zero => exact pos_of_mul_pos_right (zero_lt_one.trans_le hstart) hb.1.le
    | succ j ih => rw [hstep]; positivity
  have hK : 0 < (K+1:ℝ) := by positivity
  have hw (j : ℕ) : 0 ≤ w j := div_nonneg (window_bounds _).1 (hx j).le
  have hd (j : ℕ) : w (j+1) ≤ w j := by
    have hle : x j ≤ x (j+1) := by rw [hstep]; linarith
    exact div_le_div₀ (window_bounds _).1
      (window_antitone_nonneg (div_nonneg (hx j).le hK.le)
        (div_le_div_of_nonneg_right hle hK.le)) (hx j) hle
  have hw0 : w 0 ≤ b := (div_le_iff₀ (hx 0)).mpr ((window_bounds _).2.trans hstart)
  have hs := Real.le_sin_mul hb.1.le hb.2
  have hscale : 0 < 2 * π * sin (π/2*b) := mul_pos (by positivity) (hb.1.trans_le hs)
  apply (mul_le_mul_iff_right₀ hscale).mp
  calc
    _ = |∑ j ∈ range L, w j * (c j - c (j+1))| := by
      rw [← abs_of_pos hscale, ← abs_mul, mul_sum]
      congr 1
      refine sum_congr rfl fun j _ => ?_
      unfold w c
      rw [hstep]
      exact scaled_window_term hb.1 (hx j) _
    _ ≤ 2 * w 0 := weighted_diff_bound w c hw hd (fun _ => Real.abs_cos_le_one _) L
    _ ≤ 2 * sin (π/2*b) := mul_le_mul_of_nonneg_left (hw0.trans hs) (by norm_num)
    _ = _ := by field_simp

end Fir
