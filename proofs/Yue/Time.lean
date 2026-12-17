import Yue.Basic

namespace Yue

/-- 一小节（bar 边界）对应的有理拍格精确位置取上整后的样本号。

    `N = bpm.num`、`B = beats_per_bar`、`P = 60 * bpm.den * sample_rate`。
    这是 `Tempo::sample_at(rate, bar, 0, 0)` 的整数模型：先在有理栅格上求值，
    再向上取整。`ticks_per_beat` 在 bar 边界处约掉，模型里不出现。 -/
def sampleAtBar (N B P b : Nat) : Nat :=
  (b * (B * P) + N - 1) / N

/-- 样本号落回第几小节（向下取整），对应 `Tempo::bar_of_sample`。

    实现里分两步除以 `60*den*rate` 与 `beats_per_bar*ticks_per_beat`；
    对正数，两段整除合并为一次整除并约掉 `ticks_per_beat`，得到此式。 -/
def barOfSample (N B P s : Nat) : Nat :=
  (s * N) / (B * P)

/-- 样本号随小节单调不减。 -/
theorem sampleAtBar_mono (N B P : Nat) {b1 b2 : Nat} (h : b1 ≤ b2) :
    sampleAtBar N B P b1 ≤ sampleAtBar N B P b2 := by
  unfold sampleAtBar
  apply Nat.div_le_div_right
  have hm : b1 * (B * P) ≤ b2 * (B * P) := Nat.mul_le_mul_right (B * P) h
  omega

/-- 小节边界经过 `bar_of_sample` 后精确回到原小节。 -/
theorem barOfSample_sampleAtBar (N B P b : Nat)
    (hN : 0 < N) (hB : 0 < B) (hP : 0 < P) (hle : N ≤ B * P) :
    barOfSample N B P (sampleAtBar N B P b) = b := by
  unfold barOfSample sampleAtBar
  generalize hBP : B * P = n at hle ⊢
  have hnpos : 0 < n := by
    rw [← hBP]
    exact Nat.mul_pos hB hP
  generalize ha : b * n + N - 1 = a at ⊢
  have hdiv : N * (a / N) + a % N = a := Nat.div_add_mod a N
  have hmod : a % N < N := Nat.mod_lt a hN
  have hdiv' : (a / N) * N + a % N = a := by
    rw [Nat.mul_comm N (a / N)] at hdiv
    exact hdiv
  have hlow : b * n ≤ (a / N) * N := by
    omega
  have hhigh : (a / N) * N < (b + 1) * n := by
    rw [Nat.add_mul]
    omega
  exact Nat.div_eq_of_lt_le hlow hhigh

/-- 在「一小节至少占一个样本」（`N ≤ B*P`）时，小节边界严格递增。 -/
theorem sampleAtBar_strict (N B P b1 b2 : Nat)
    (hN : 0 < N) (hB : 0 < B) (hP : 0 < P) (hle : N ≤ B * P) (h : b1 < b2) :
    sampleAtBar N B P b1 < sampleAtBar N B P b2 := by
  have hmo := sampleAtBar_mono N B P (Nat.le_of_lt h)
  rcases Nat.lt_or_eq_of_le hmo with hlt | heq
  · exact hlt
  · exfalso
    have e1 := barOfSample_sampleAtBar N B P b1 hN hB hP hle
    have e2 := barOfSample_sampleAtBar N B P b2 hN hB hP hle
    have hb : b1 = b2 := by
      rw [← e1, ← e2, heq]
    omega

/-- 第 0 小节从样本 0 开始。 -/
theorem sampleAtBar_zero (N B P : Nat) (hN : 0 < N) :
    sampleAtBar N B P 0 = 0 := by
  unfold sampleAtBar
  rw [Nat.zero_mul, Nat.zero_add]
  exact Nat.div_eq_of_lt (by omega)

/-- `bar_of_sample` 也随样本号单调不减。 -/
theorem barOfSample_mono (N B P : Nat) {s1 s2 : Nat} (h : s1 ≤ s2) :
    barOfSample N B P s1 ≤ barOfSample N B P s2 := by
  unfold barOfSample
  apply Nat.div_le_div_right
  exact Nat.mul_le_mul_right N h

/-- 量化下界：把样本号向下归到小节后，该小节边界不会超过原样本号。 -/
theorem sampleAtBar_barOfSample_le (N B P s : Nat)
    (hN : 0 < N) (hB : 0 < B) (hP : 0 < P) :
    sampleAtBar N B P (barOfSample N B P s) ≤ s := by
  unfold sampleAtBar barOfSample
  generalize hBP : B * P = n at hN hB hP ⊢
  have hn : 0 < n := by
    rw [← hBP]
    exact Nat.mul_pos hB hP
  have hdiv : n * ((s * N) / n) + (s * N) % n = s * N :=
    Nat.div_add_mod (s * N) n
  have hmod : (s * N) % n < n := Nat.mod_lt (s * N) hn
  have hle : ((s * N) / n) * n ≤ s * N := by
    rw [Nat.mul_comm ((s * N) / n) n]
    omega
  have hlt : ((s * N) / n) * n + N - 1 < (s + 1) * N := by
    rw [Nat.add_mul]
    omega
  have hdivlt : (((s * N) / n) * n + N - 1) / N < s + 1 :=
    (Nat.div_lt_iff_lt_mul hN).mpr hlt
  exact Nat.le_of_lt_succ hdivlt

/-- 量化上界：`barOfSample s` 的下一小节边界严格大于原样本号。 -/
theorem lt_sampleAtBar_barOfSample_succ (N B P s : Nat)
    (hN : 0 < N) (hB : 0 < B) (hP : 0 < P) :
    s < sampleAtBar N B P (barOfSample N B P s + 1) := by
  unfold sampleAtBar barOfSample
  generalize hBP : B * P = n at hN hB hP ⊢
  have hn : 0 < n := by
    rw [← hBP]
    exact Nat.mul_pos hB hP
  have hdiv : n * ((s * N) / n) + (s * N) % n = s * N :=
    Nat.div_add_mod (s * N) n
  have hmod : (s * N) % n < n := Nat.mod_lt (s * N) hn
  have hlt : s * N < ((s * N) / n + 1) * n := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm ((s * N) / n) n]
    omega
  have hstep : (s + 1) * N ≤ ((s * N) / n + 1) * n + N - 1 := by
    rw [Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.one_mul,
      Nat.mul_comm ((s * N) / n) n]
    omega
  have hle : s + 1 ≤ (((s * N) / n + 1) * n + N - 1) / N :=
    (Nat.le_div_iff_mul_le hN).mpr hstep
  exact Nat.lt_of_succ_le hle

end Yue
