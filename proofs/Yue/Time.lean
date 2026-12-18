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

/-- 包含任意拍与分拍的样本号模型：`T = ticks_per_beat`、`P = 60 * bpm.den * sample_rate`。

    先算有理拍格位置 `units = (bar * B + beat) * T + tick`，再按
    `ceil(units * P / (N * T))` 取上整。Rust `Tempo::sample_at` 的数学值就是此式；
    `ticks_per_beat` 在分子与分母中同时出现，不能因为中间乘积超过 `i128` 就把结果
    误饱和到 `u64::MAX`。 -/
def sampleAtTick (N B T P bar beat tick : Nat) : Nat :=
  (((bar * B + beat) * T + tick) * P + N * T - 1) / (N * T)

/-- Rust 的 `u64::MAX`，用于上限饱和模型。 -/
def u64Max : Nat := 18446744073709551615

/-- `sample_at` 在真实结果超出 `u64` 时饱和到 `u64::MAX` 的模型。 -/
def sampleAtTickCapped (N B T P bar beat tick : Nat) : Nat :=
  min (sampleAtTick N B T P bar beat tick) u64Max

/-- 第 0 小节第 0 拍第 0 分拍对应样本 0。 -/
theorem sampleAtTick_zero (N B T P : Nat) (hN : 0 < N) (hT : 0 < T) :
    sampleAtTick N B T P 0 0 0 = 0 := by
  unfold sampleAtTick
  simp only [Nat.zero_mul, Nat.zero_add]
  have hD : 0 < N * T := Nat.mul_pos hN hT
  exact Nat.div_eq_of_lt (by omega)

/-- 去掉拍/分拍后，通用模型退化为原有的 `sampleAtBar`。 -/
theorem sampleAtTick_eq_sampleAtBar (N B T P bar : Nat) (hN : 0 < N) (hT : 0 < T) :
    sampleAtTick N B T P bar 0 0 = sampleAtBar N B P bar := by
  unfold sampleAtTick sampleAtBar
  simp only [Nat.add_zero]
  have hD : 0 < N * T := Nat.mul_pos hN hT
  generalize ha : bar * B * P = a
  have hunits : (bar * B * T) * P = a * T := by
    rw [← ha]
    ac_rfl
  have hbar : bar * (B * P) = a := by
    rw [← ha]
    ac_rfl
  rw [hunits, hbar]
  generalize hq : (a + N - 1) / N = q
  have hdiv : q * N + (a + N - 1) % N = a + N - 1 := by
    rw [← hq, Nat.mul_comm]
    exact Nat.div_add_mod (a + N - 1) N
  have hmod : (a + N - 1) % N < N := Nat.mod_lt _ hN
  have hge : a ≤ q * N := by omega
  have hle : q * N ≤ a + N - 1 := by omega
  have hNsub : (N - 1) * T + T = N * T := by
    have hN1 : N - 1 + 1 = N := by omega
    calc (N - 1) * T + T = ((N - 1) + 1) * T := by
          rw [Nat.add_mul, Nat.one_mul]
      _ = N * T := by rw [hN1]
  have hstep : (N - 1) * T ≤ N * T - 1 := by omega
  have hsplit : a + N - 1 = a + (N - 1) := by omega
  have hexp : (a + N - 1) * T = a * T + (N - 1) * T := by
    rw [hsplit, Nat.add_mul]
  have hlow : q * (N * T) ≤ a * T + N * T - 1 := by
    calc q * (N * T) = q * N * T := by ac_rfl
      _ ≤ (a + N - 1) * T := Nat.mul_le_mul_right T hle
      _ = a * T + (N - 1) * T := hexp
      _ ≤ a * T + N * T - 1 := by omega
  have hhigh : a * T + N * T - 1 < (q + 1) * (N * T) := by
    have hgeT : a * T ≤ q * N * T := Nat.mul_le_mul_right T hge
    have hqD : q * N * T = q * (N * T) := by ac_rfl
    have hexpand : (q + 1) * (N * T) = q * (N * T) + N * T := by
      rw [Nat.add_mul, Nat.one_mul]
    rw [hexpand]
    omega
  exact Nat.div_eq_of_lt_le hlow hhigh

/-- 样本号随小节单调不减。 -/
theorem sampleAtTick_mono_bar (N B T P : Nat) (bar1 bar2 beat tick : Nat)
    (h : bar1 ≤ bar2) :
    sampleAtTick N B T P bar1 beat tick ≤ sampleAtTick N B T P bar2 beat tick := by
  unfold sampleAtTick
  apply Nat.div_le_div_right
  have h1 : bar1 * B ≤ bar2 * B := Nat.mul_le_mul_right B h
  have h2 : bar1 * B + beat ≤ bar2 * B + beat := Nat.add_le_add_right h1 beat
  have h3 : (bar1 * B + beat) * T ≤ (bar2 * B + beat) * T := Nat.mul_le_mul_right T h2
  have h4 : (bar1 * B + beat) * T + tick ≤ (bar2 * B + beat) * T + tick :=
    Nat.add_le_add_right h3 tick
  have h5 := Nat.mul_le_mul_right P h4
  omega

/-- 同一小节内，样本号随拍单调不减。 -/
theorem sampleAtTick_mono_beat (N B T P : Nat) (bar beat1 beat2 tick : Nat)
    (h : beat1 ≤ beat2) :
    sampleAtTick N B T P bar beat1 tick ≤ sampleAtTick N B T P bar beat2 tick := by
  unfold sampleAtTick
  apply Nat.div_le_div_right
  have h1 : bar * B + beat1 ≤ bar * B + beat2 := Nat.add_le_add_left h (bar * B)
  have h2 : (bar * B + beat1) * T ≤ (bar * B + beat2) * T := Nat.mul_le_mul_right T h1
  have h3 : (bar * B + beat1) * T + tick ≤ (bar * B + beat2) * T + tick :=
    Nat.add_le_add_right h2 tick
  have h4 := Nat.mul_le_mul_right P h3
  omega

/-- 同一拍内，样本号随分拍单调不减。 -/
theorem sampleAtTick_mono_tick (N B T P : Nat) (bar beat tick1 tick2 : Nat)
    (h : tick1 ≤ tick2) :
    sampleAtTick N B T P bar beat tick1 ≤ sampleAtTick N B T P bar beat tick2 := by
  unfold sampleAtTick
  apply Nat.div_le_div_right
  have h1 := Nat.add_le_add_left h (((bar * B + beat) * T))
  have h2 := Nat.mul_le_mul_right P h1
  omega

/-- 三坐标同时不减时，样本号单调不减。 -/
theorem sampleAtTick_mono (N B T P : Nat) {bar1 bar2 beat1 beat2 tick1 tick2 : Nat}
    (hBar : bar1 ≤ bar2) (hBeat : beat1 ≤ beat2) (hTick : tick1 ≤ tick2) :
    sampleAtTick N B T P bar1 beat1 tick1 ≤ sampleAtTick N B T P bar2 beat2 tick2 :=
  Nat.le_trans (sampleAtTick_mono_tick N B T P bar1 beat1 tick1 tick2 hTick)
    (Nat.le_trans (sampleAtTick_mono_beat N B T P bar1 beat1 beat2 tick2 hBeat)
      (sampleAtTick_mono_bar N B T P bar1 bar2 beat2 tick2 hBar))

/-- 上取整下界：精确样本号乘以分母不小于分子的整数乘积。 -/
theorem sampleAtTick_lower (N B T P bar beat tick : Nat) (hN : 0 < N) (hT : 0 < T) :
    ((bar * B + beat) * T + tick) * P ≤
      sampleAtTick N B T P bar beat tick * (N * T) := by
  unfold sampleAtTick
  generalize ha : ((bar * B + beat) * T + tick) * P = a
  generalize hd : N * T = d
  have hD : 0 < d := by rw [← hd]; exact Nat.mul_pos hN hT
  have hdiv := Nat.div_add_mod (a + d - 1) d
  have hmod := Nat.mod_lt (a + d - 1) hD
  generalize hz : (a + d - 1) / d * d = z
  have hq : z + (a + d - 1) % d = a + d - 1 := by
    rw [← hz, Nat.mul_comm]
    exact hdiv
  omega

/-- 上取整上界：样本号乘以分母严格小于分子加一个分母。 -/
theorem sampleAtTick_upper (N B T P bar beat tick : Nat) (hN : 0 < N) (hT : 0 < T) :
    sampleAtTick N B T P bar beat tick * (N * T) <
      ((bar * B + beat) * T + tick) * P + N * T := by
  unfold sampleAtTick
  generalize ha : ((bar * B + beat) * T + tick) * P = a
  generalize hd : N * T = d
  have hD : 0 < d := by rw [← hd]; exact Nat.mul_pos hN hT
  have hdiv := Nat.div_add_mod (a + d - 1) d
  have hmod := Nat.mod_lt (a + d - 1) hD
  generalize hz : (a + d - 1) / d * d = z
  have hq : z + (a + d - 1) % d = a + d - 1 := by
    rw [← hz, Nat.mul_comm]
    exact hdiv
  omega

/-- 未超过 `u64::MAX` 时，饱和模型就是精确上取整值。 -/
theorem sampleAtTickCapped_eq_of_le (N B T P bar beat tick : Nat)
    (h : sampleAtTick N B T P bar beat tick ≤ u64Max) :
    sampleAtTickCapped N B T P bar beat tick = sampleAtTick N B T P bar beat tick := by
  unfold sampleAtTickCapped
  exact Nat.min_eq_left h

/-- 超过 `u64::MAX` 时才饱和到 `u64::MAX`。 -/
theorem sampleAtTickCapped_eq_max (N B T P bar beat tick : Nat)
    (h : u64Max ≤ sampleAtTick N B T P bar beat tick) :
    sampleAtTickCapped N B T P bar beat tick = u64Max := by
  unfold sampleAtTickCapped
  exact Nat.min_eq_right h

/-- 极端参数见证：旧实现的 `i128` 中间乘积会溢出，但精确上取整结果仍能放进 `u64`。 -/
theorem sampleAtTick_overflow_witness :
    let units := (2_000_000_000_000_000 * 4294967295 + 0) * 4294967295 + 0
    let expanded := units * 60 * 1 * 192000
    170141183460469231731687303715884105727 < expanded ∧
      sampleAtTick 1_000_000_000_000_000_000 4294967295 4294967295 11520000
        2_000_000_000_000_000 0 0 = 98956046476800 ∧
      sampleAtTickCapped 1_000_000_000_000_000_000 4294967295 4294967295 11520000
        2_000_000_000_000_000 0 0 = 98956046476800 := by
  decide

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


theorem sampleAtTick_le_nextBar (N B T P bar beat tick : Nat)
    (hD : 0 < N * T) (hBeat : beat < B) (hTick : tick < T) :
    sampleAtTick N B T P bar beat tick ≤ sampleAtTick N B T P (bar + 1) 0 0 := by
  unfold sampleAtTick
  apply Nat.div_le_div_right
  have h1 : bar * B + beat + 1 ≤ (bar + 1) * B := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have h2 : (bar * B + beat) * T + T ≤ (bar + 1) * B * T := by
    calc
      (bar * B + beat) * T + T = (bar * B + beat) * T + 1 * T := by rw [Nat.one_mul]
      _ = (bar * B + beat + 1) * T := (Nat.add_mul _ _ _).symm
      _ ≤ (bar + 1) * B * T := Nat.mul_le_mul_right T h1
  have hU : ((bar * B + beat) * T + tick) ≤ (bar + 1) * B * T := by omega
  have hmul : ((bar * B + beat) * T + tick) * P ≤ (bar + 1) * B * T * P :=
    Nat.mul_le_mul_right P hU
  have hR : ((bar + 1) * B + 0) * T + 0 = (bar + 1) * B * T := by
    rw [Nat.add_zero, Nat.add_zero]
  rw [hR]
  omega

theorem bar_le_barOfSample_sampleAtTick (N B T P bar beat tick : Nat)
    (hN : 0 < N) (hB : 0 < B) (hT : 0 < T) (hP : 0 < P) :
    bar ≤ barOfSample N B P (sampleAtTick N B T P bar beat tick) := by
  generalize hs : sampleAtTick N B T P bar beat tick = s
  have hlow := sampleAtTick_lower N B T P bar beat tick hN hT
  rw [hs] at hlow
  have hU : bar * B * T ≤ ((bar * B + beat) * T + tick) := by
    have hb : bar * B ≤ bar * B + beat := by omega
    have hm : (bar * B) * T ≤ (bar * B + beat) * T := Nat.mul_le_mul_right T hb
    have hma : bar * B * T = (bar * B) * T := by rw [Nat.mul_assoc]
    omega
  have h1 : bar * B * T * P ≤ ((bar * B + beat) * T + tick) * P :=
    Nat.mul_le_mul_right P hU
  have h2 : bar * B * T * P ≤ s * (N * T) := Nat.le_trans h1 hlow
  have h3 : bar * (B * P) * T ≤ s * N * T := by
    have e1 : bar * (B * P) * T = bar * B * T * P := by ac_rfl
    have e2 : s * N * T = s * (N * T) := by ac_rfl
    rw [e1, e2]
    exact h2
  have h4 : bar * (B * P) ≤ s * N := Nat.le_of_mul_le_mul_right h3 hT
  have hBP : 0 < B * P := Nat.mul_pos hB hP
  change bar ≤ barOfSample N B P s
  unfold barOfSample
  change bar ≤ s * N / (B * P)
  exact (Nat.le_div_iff_mul_le hBP).mpr h4

theorem barOfSample_sampleAtTick_le_succ (N B T P bar beat tick : Nat)
    (hN : 0 < N) (hB : 0 < B) (hT : 0 < T) (hP : 0 < P)
    (hNle : N ≤ B * P) (hBeat : beat < B) (hTick : tick < T) :
    barOfSample N B P (sampleAtTick N B T P bar beat tick) ≤ bar + 1 := by
  generalize hs : sampleAtTick N B T P bar beat tick = s
  have hupper := sampleAtTick_upper N B T P bar beat tick hN hT
  rw [hs] at hupper
  have hU : ((bar * B + beat) * T + tick) ≤ (bar + 1) * B * T := by
    have h1 : bar * B + beat + 1 ≤ (bar + 1) * B := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    have h2 : (bar * B + beat) * T + T ≤ (bar + 1) * B * T := by
      calc
        (bar * B + beat) * T + T = (bar * B + beat) * T + 1 * T := by rw [Nat.one_mul]
        _ = (bar * B + beat + 1) * T := (Nat.add_mul _ _ _).symm
        _ ≤ (bar + 1) * B * T := Nat.mul_le_mul_right T h1
    omega
  have hUP : ((bar * B + beat) * T + tick) * P ≤ (bar + 1) * B * T * P :=
    Nat.mul_le_mul_right P hU
  have hNs : N * T ≤ B * P * T := by
    calc
      N * T = T * N := Nat.mul_comm N T
      _ ≤ T * (B * P) := Nat.mul_le_mul_left T hNle
      _ = B * P * T := Nat.mul_comm T (B * P)
  have htarget : (bar + 1) * B * T * P + N * T ≤ (bar + 2) * (B * P) * T := by
    have heq1 : (bar + 1) * B * T * P = (bar + 1) * (B * P) * T := by ac_rfl
    have heq2 : (bar + 2) * (B * P) * T = (bar + 1) * (B * P) * T + B * P * T := by
      calc
        (bar + 2) * (B * P) * T = ((bar + 1 + 1) * (B * P)) * T := by rw [Nat.add_assoc]
        _ = ((bar + 1) * (B * P) + 1 * (B * P)) * T := by rw [Nat.add_mul]
        _ = ((bar + 1) * (B * P) + B * P) * T := by rw [Nat.one_mul]
        _ = (bar + 1) * (B * P) * T + B * P * T := by rw [Nat.add_mul]
    rw [heq1, heq2]
    exact Nat.add_le_add_left hNs _
  have hslt : s * (N * T) < (bar + 2) * (B * P) * T := by
    have hlt := hupper
    -- hupper : s * (N * T) < U * P + N * T
    refine Nat.lt_of_lt_of_le hlt ?_
    exact Nat.le_trans (Nat.add_le_add_right hUP (N * T)) htarget
  have hcancel : s * N < (bar + 2) * B * P := by
    have h' : (s * N) * T < ((bar + 2) * B * P) * T := by
      rw [Nat.mul_assoc s N T, Nat.mul_assoc (bar + 2) B P]
      exact hslt
    exact Nat.lt_of_mul_lt_mul_right h'
  have hBP : 0 < B * P := Nat.mul_pos hB hP
  change barOfSample N B P s ≤ bar + 1
  unfold barOfSample
  change s * N / (B * P) ≤ bar + 1
  have hdivlt : s * N / (B * P) < bar + 2 := by
    apply (Nat.div_lt_iff_lt_mul hBP).mpr
    have heq : (bar + 2) * (B * P) = (bar + 2) * B * P := by rw [Nat.mul_assoc]
    rw [heq]
    exact hcancel
  omega


theorem barOfSample_sampleAtTick_range (N B T P bar beat tick : Nat)
    (hN : 0 < N) (hB : 0 < B) (hT : 0 < T) (hP : 0 < P)
    (hNle : N ≤ B * P) (hBeat : beat < B) (hTick : tick < T) :
    bar ≤ barOfSample N B P (sampleAtTick N B T P bar beat tick) ∧
      barOfSample N B P (sampleAtTick N B T P bar beat tick) ≤ bar + 1 := by
  constructor
  · exact bar_le_barOfSample_sampleAtTick N B T P bar beat tick hN hB hT hP
  · exact barOfSample_sampleAtTick_le_succ N B T P bar beat tick hN hB hT hP hNle hBeat hTick

theorem barOfSample_sampleAtTick_eq_bar_of_lt_next (N B T P bar beat tick : Nat)
    (hN : 0 < N) (hB : 0 < B) (hT : 0 < T) (hP : 0 < P)
    (hNle : N ≤ B * P) (hBeat : beat < B) (hTick : tick < T)
    (hlt : sampleAtTick N B T P bar beat tick < sampleAtBar N B P (bar + 1)) :
    barOfSample N B P (sampleAtTick N B T P bar beat tick) = bar := by
  generalize hs : sampleAtTick N B T P bar beat tick = s
  have hr := barOfSample_sampleAtTick_range N B T P bar beat tick hN hB hT hP hNle hBeat hTick
  rw [hs] at hr hlt
  have hge := sampleAtBar_barOfSample_le N B P s hN hB hP
  by_cases heq : barOfSample N B P s = bar
  · exact heq
  · have hsucc : barOfSample N B P s = bar + 1 := by omega
    rw [hsucc] at hge
    omega

theorem barOfSample_sampleAtTick_eq_succ_of_eq_next (N B T P bar beat tick : Nat)
    (hN : 0 < N) (hB : 0 < B) (hP : 0 < P) (hNle : N ≤ B * P)
    (hEq : sampleAtTick N B T P bar beat tick = sampleAtBar N B P (bar + 1)) :
    barOfSample N B P (sampleAtTick N B T P bar beat tick) = bar + 1 := by
  rw [hEq]
  exact barOfSample_sampleAtBar N B P (bar + 1) hN hB hP hNle

theorem barOfSample_sampleAtTick_eq_succ_iff (N B T P bar beat tick : Nat)
    (hN : 0 < N) (hB : 0 < B) (hT : 0 < T) (hP : 0 < P)
    (hNle : N ≤ B * P) (hBeat : beat < B) (hTick : tick < T) :
    barOfSample N B P (sampleAtTick N B T P bar beat tick) = bar + 1 ↔
      sampleAtTick N B T P bar beat tick = sampleAtBar N B P (bar + 1) := by
  constructor
  · intro hb
    generalize hs : sampleAtTick N B T P bar beat tick = s
    have hb' : barOfSample N B P s = bar + 1 := by
      rwa [hs] at hb
    have hle := sampleAtTick_le_nextBar N B T P bar beat tick (Nat.mul_pos hN hT) hBeat hTick
    rw [hs] at hle
    rw [sampleAtTick_eq_sampleAtBar N B T P (bar + 1) hN hT] at hle
    have hge := sampleAtBar_barOfSample_le N B P s hN hB hP
    rw [hb'] at hge
    omega
  · intro heq
    exact barOfSample_sampleAtTick_eq_succ_of_eq_next N B T P bar beat tick
      hN hB hP hNle heq

theorem sampleAtTick_boundary_witness :
    sampleAtTick 1 1 2 1 0 0 1 = 1 ∧
      sampleAtBar 1 1 1 1 = 1 ∧ barOfSample 1 1 1 1 = 1 := by decide


end Yue
