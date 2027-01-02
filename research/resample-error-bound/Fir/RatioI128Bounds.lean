module

public import Fir.RatioBigIntPhases

set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false

/-!
`i32` 行系数与长度界推出 `i128` 无溢出前提 `I128AutocorrFits` / `I128EnergyFits`：

* 对任意 `List Int`，用 `lagSum_natAbs_le` / `energy0Rust_natAbs_le` 给出逐项
  绝对值上界 `length * B^2`；
* 转成 `I128Fits` 的通用充分条件 `autocorr_i128Fits_of_bound` /
  `energy_i128Fits_of_bound`；
* 对真实 `i32` 行（每项落在有符号 32 位范围，长度 ≤ 2*half+1 且 half ≤ 128），
  证明未加权行与加权行（`u, phase ≤ 2^20`）都落在 `i128` 范围内，从而去掉
  `prepareStopPhaseRust_prepareStopPhase` / `preparePassPhaseRust_preparePassPhase`
  调用处的溢出前提。
-/

@[expose] public section

noncomputable section

namespace Fir

private theorem natAbs_le_of_bounds {z : Int} {B : Nat}
    (hlo : -((B : Nat) : Int) ≤ z) (hhi : z ≤ ((B : Nat) : Int)) :
    z.natAbs ≤ B := by
  rcases Int.natAbs_eq z with h | h
  · have hzcast : ((z.natAbs : Nat) : Int) = z := h.symm
    exact Int.ofNat_le.mp (by rw [hzcast]; exact hhi)
  · have hzcast : ((z.natAbs : Nat) : Int) = -z := by
      rw [h]
      simp
    exact Int.ofNat_le.mp (by rw [hzcast]; omega)

private theorem cast_pow_two (n : Nat) :
    (((2 : Nat) ^ n : Nat) : Int) = (2 : Int) ^ n := by
  norm_num

theorem i128Fits_of_natAbs_lt {z : Int} (h : z.natAbs < 2 ^ 127) : I128Fits z := by
  unfold I128Fits
  have hcast : ((z.natAbs : Nat) : Int) < ((2 : Nat) ^ 127 : Int) := by
    exact_mod_cast h
  have hpow : ((2 : Nat) ^ 127 : Int) = (2 : Int) ^ 127 := cast_pow_two 127
  rw [hpow] at hcast
  rcases Int.natAbs_eq z with hz | hz
  · rw [hz]
    constructor <;> omega
  · rw [hz]
    constructor <;> omega

theorem i32Fits_natAbs_le {x : Int} (hx : I32Fits x) : x.natAbs ≤ 2 ^ 31 := by
  unfold I32Fits at hx
  have hp : ((2 : Nat) ^ 31 : Int) = (2 : Int) ^ 31 := cast_pow_two 31
  apply natAbs_le_of_bounds (B := 2 ^ 31)
  · simpa [hp] using hx.1
  · exact Int.le_of_lt (by simpa [hp] using hx.2)

private theorem getD_natAbs_le {xs : List Int} {j B : Nat}
    (hB : ∀ x ∈ xs, x.natAbs ≤ B) : (xs.getD j 0).natAbs ≤ B := by
  by_cases hj : j < xs.length
  · have hval : xs.getD j 0 = xs[j] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
      rfl
    rw [hval]
    exact hB _ (List.getElem_mem hj)
  · have hge : xs.length ≤ j := by omega
    have hnone : xs[j]? = none := List.getElem?_eq_none hge
    have hval : xs.getD j 0 = 0 := by
      rw [List.getD_eq_getElem?_getD, hnone]
      rfl
    rw [hval]
    simp

theorem lagSum_natAbs_le (xs : List Int) (j B : Nat)
    (hB : ∀ x ∈ xs, x.natAbs ≤ B) :
    (lagSum xs j).natAbs ≤ xs.length * B ^ 2 := by
  induction xs generalizing j with
  | nil => cases j <;> simp [lagSum]
  | cons a as ih =>
      cases j with
      | zero => simp [lagSum]
      | succ k =>
          have ha : a.natAbs ≤ B := hB a (by simp)
          have has : ∀ x ∈ as, x.natAbs ≤ B := fun x hx => hB x (by simp [hx])
          have hget : (as.getD k 0).natAbs ≤ B := getD_natAbs_le has
          have hrec := ih (k + 1) has
          have hstep : lagSum (a :: as) (k + 1) =
              a * as.getD k 0 + lagSum as (k + 1) := rfl
          rw [hstep]
          calc (a * as.getD k 0 + lagSum as (k + 1)).natAbs
            ≤ (a * as.getD k 0).natAbs + (lagSum as (k + 1)).natAbs :=
                Int.natAbs_add_le _ _
            _ = a.natAbs * (as.getD k 0).natAbs + (lagSum as (k + 1)).natAbs := by
                rw [Int.natAbs_mul]
            _ ≤ B * B + as.length * B ^ 2 :=
                Nat.add_le_add (Nat.mul_le_mul ha hget) hrec
            _ = (as.length + 1) * B ^ 2 := by ring
            _ = (a :: as).length * B ^ 2 := by simp

theorem energy0Rust_natAbs_le (xs : List Int) (B : Nat)
    (hB : ∀ x ∈ xs, x.natAbs ≤ B) :
    (energy0Rust xs).natAbs ≤ xs.length * B ^ 2 := by
  induction xs with
  | nil => simp [energy0Rust]
  | cons a as ih =>
      have ha : a.natAbs ≤ B := hB a (by simp)
      have has : ∀ x ∈ as, x.natAbs ≤ B := fun x hx => hB x (by simp [hx])
      have hstep : energy0Rust (a :: as) = a * a + energy0Rust as := rfl
      rw [hstep]
      calc (a * a + energy0Rust as).natAbs
        ≤ (a * a).natAbs + (energy0Rust as).natAbs := Int.natAbs_add_le _ _
        _ = a.natAbs * a.natAbs + (energy0Rust as).natAbs := by rw [Int.natAbs_mul]
        _ ≤ B * B + as.length * B ^ 2 :=
            Nat.add_le_add (Nat.mul_le_mul ha ha) (ih has)
        _ = (as.length + 1) * B ^ 2 := by ring
        _ = (a :: as).length * B ^ 2 := by simp

theorem autocorrLagsRust_natAbs_le (xs : List Int) (B : Nat)
    (hB : ∀ x ∈ xs, x.natAbs ≤ B) :
    ∀ z ∈ autocorrLagsRust xs, z.natAbs ≤ xs.length * B ^ 2 := by
  intro z hz
  rw [autocorrLagsRust_eq_range_map] at hz
  rw [List.mem_map] at hz
  rcases hz with ⟨k, _hk, rfl⟩
  exact lagSum_natAbs_le xs (k + 1) B hB

theorem autocorr_i128Fits_of_bound {xs : List Int} {N B : Nat}
    (hlen : xs.length ≤ N) (hB : ∀ x ∈ xs, x.natAbs ≤ B)
    (hN : N * B ^ 2 < 2 ^ 127) :
    I128AutocorrFits xs := by
  intro z hz
  apply i128Fits_of_natAbs_lt
  have h1 := autocorrLagsRust_natAbs_le xs B hB z hz
  have h2 : xs.length * B ^ 2 ≤ N * B ^ 2 :=
    Nat.mul_le_mul_right (B ^ 2) hlen
  omega

theorem energy_i128Fits_of_bound {xs : List Int} {N B : Nat}
    (hlen : xs.length ≤ N) (hB : ∀ x ∈ xs, x.natAbs ≤ B)
    (hN : N * B ^ 2 < 2 ^ 127) :
    I128EnergyFits xs := by
  apply i128Fits_of_natAbs_lt
  have h1 := energy0Rust_natAbs_le xs B hB
  have h2 : xs.length * B ^ 2 ≤ N * B ^ 2 :=
    Nat.mul_le_mul_right (B ^ 2) hlen
  omega

private theorem map_i32ToI128_eq (row : List Int) :
    row.map i32ToI128 = row := by
  change row.map id = row
  exact List.map_id row

theorem autocorr_i128Fits_of_i32_row {row : List Int}
    (hlen : row.length ≤ 257)
    (hrow : ∀ x ∈ row, I32Fits x) :
    I128AutocorrFits (row.map i32ToI128) := by
  rw [map_i32ToI128_eq]
  apply autocorr_i128Fits_of_bound (N := 257) (B := 2 ^ 31) hlen
  · intro x hx
    exact i32Fits_natAbs_le (hrow x hx)
  · norm_num

theorem energy_i128Fits_of_i32_row {row : List Int}
    (hlen : row.length ≤ 257)
    (hrow : ∀ x ∈ row, I32Fits x) :
    I128EnergyFits (row.map i32ToI128) := by
  rw [map_i32ToI128_eq]
  apply energy_i128Fits_of_bound (N := 257) (B := 2 ^ 31) hlen
  · intro x hx
    exact i32Fits_natAbs_le (hrow x hx)
  · norm_num

private theorem weightedI128_entry_natAbs_le (step start : Int) (row : List Int)
    (A K : Nat)
    (hrow : ∀ x ∈ row, x.natAbs ≤ A)
    (hweight : ∀ j < row.length,
      (start + step * (j : Int)).natAbs ≤ K) :
    ∀ y ∈ weightedI128 step start row, y.natAbs ≤ A * K := by
  induction row generalizing start with
  | nil =>
      intro y hy
      simp [weightedI128] at hy
  | cons x xs ih =>
      intro y hy
      have hx : x.natAbs ≤ A := hrow x (by simp)
      have hxs : ∀ z ∈ xs, z.natAbs ≤ A := fun z hz => hrow z (by simp [hz])
      have hw0 : start.natAbs ≤ K := by
        have := hweight 0 (by simp)
        simpa using this
      have hrest : ∀ j < xs.length,
          ((start + step) + step * (j : Int)).natAbs ≤ K := by
        intro j hj
        have hj' : j + 1 < (x :: xs).length := by simp; omega
        have hw := hweight (j + 1) hj'
        have heq : (start + step) + step * (j : Int) =
            start + step * ((j + 1 : Nat) : Int) := by
          simp [Nat.cast_add, Nat.cast_one]
          ring
        rw [heq]
        exact hw
      have hy' : y ∈ (x * start) :: weightedI128 step (start + step) xs := hy
      simp only [List.mem_cons] at hy'
      rcases hy' with rfl | htail
      · rw [Int.natAbs_mul]
        exact Nat.mul_le_mul hx hw0
      · exact ih (start + step) hxs hrest y htail

private theorem passWeight_natAbs_le {u half phase j : Nat}
    (hhalf : half ≤ 128) (hu : u ≤ 2 ^ 20) (hphase : phase ≤ 2 ^ 20)
    (hj : j ≤ 2 * half) :
    (passWeightStart u half phase + (u : Int) * (j : Int)).natAbs ≤ 2 ^ 28 := by
  have huI : (0 : Int) ≤ (u : Int) := by positivity
  have hjI : (0 : Int) ≤ (j : Int) := by positivity
  have hjle : (j : Int) ≤ 256 := by
    have : (j : Int) ≤ ((2 * half : Nat) : Int) := by exact_mod_cast hj
    have : ((2 * half : Nat) : Int) ≤ 256 := by exact_mod_cast (by omega : 2 * half ≤ 256)
    omega
  have huj : (u : Int) * (j : Int) ≤ (2 : Int) ^ 28 := by
    calc (u : Int) * (j : Int)
      ≤ (2 : Int) ^ 20 * 256 := by
          exact Int.mul_le_mul (by exact_mod_cast hu) hjle hjI (by norm_num)
      _ = (2 : Int) ^ 28 := by norm_num
  have hhalfI : (0 : Int) ≤ (half : Int) := by positivity
  have huh : (u : Int) * (half : Int) ≤ (2 : Int) ^ 27 := by
    calc (u : Int) * (half : Int)
      ≤ (2 : Int) ^ 20 * 128 := by
          exact Int.mul_le_mul (by exact_mod_cast hu)
            (by exact_mod_cast hhalf) hhalfI (by norm_num)
      _ = (2 : Int) ^ 27 := by norm_num
  have hp0 : (0 : Int) ≤ (phase : Int) := by positivity
  have hphaseI : (phase : Int) ≤ (2 : Int) ^ 20 := by exact_mod_cast hphase
  have huj0 : (0 : Int) ≤ (u : Int) * (j : Int) := mul_nonneg huI hjI
  have huh0 : (0 : Int) ≤ (u : Int) * (half : Int) := mul_nonneg huI hhalfI
  have hpow28 : (((2 : Nat) ^ 28 : Nat) : Int) = (2 : Int) ^ 28 := cast_pow_two 28
  apply natAbs_le_of_bounds (B := 2 ^ 28)
  · rw [hpow28]
    unfold passWeightStart
    omega
  · rw [hpow28]
    unfold passWeightStart
    omega

theorem weighted_i128Fits_of_i32_row {u half phase : Nat} {row : List Int}
    (hrow : ∀ x ∈ row, I32Fits x)
    (hlen : row.length ≤ 2 * half + 1)
    (hhalf : half ≤ 128)
    (hu : u ≤ 2 ^ 20)
    (hphase : phase ≤ 2 ^ 20) :
    I128AutocorrFits
        (weightedI128 (u : Int) (passWeightStart u half phase) (row.map i32ToI128)) ∧
      I128EnergyFits
        (weightedI128 (u : Int) (passWeightStart u half phase) (row.map i32ToI128)) := by
  have h257 : row.length ≤ 257 := by omega
  have hlenW : (weightedI128 (u : Int) (passWeightStart u half phase)
      (row.map i32ToI128)).length ≤ 257 := by
    rw [weightedI128_map_i32ToI128]
    -- 长度与 row 相同
    have hlenMap : ∀ (step start : Int) (xs : List Int),
        (weightedI128 step start xs).length = xs.length := by
      intro step start xs
      induction xs generalizing start with
      | nil => simp [weightedI128]
      | cons x xs ih => simp [weightedI128, ih]
    rw [hlenMap]
    exact h257
  have hbound : ∀ y ∈ weightedI128 (u : Int) (passWeightStart u half phase)
      (row.map i32ToI128), y.natAbs ≤ 2 ^ 59 := by
    intro y hy
    rw [weightedI128_map_i32ToI128] at hy
    have hrowA : ∀ x ∈ row, x.natAbs ≤ 2 ^ 31 := by
      intro x hx; exact i32Fits_natAbs_le (hrow x hx)
    have hweight : ∀ j < row.length,
        (passWeightStart u half phase + (u : Int) * (j : Int)).natAbs ≤ 2 ^ 28 := by
      intro j hj
      have hjle : j ≤ 2 * half := by omega
      exact passWeight_natAbs_le hhalf hu hphase hjle
    have hentry := weightedI128_entry_natAbs_le (u : Int)
      (passWeightStart u half phase) row (2 ^ 31) (2 ^ 28) hrowA hweight y hy
    norm_num at hentry ⊢
    exact hentry
  constructor
  · exact autocorr_i128Fits_of_bound (N := 257) (B := 2 ^ 59) hlenW hbound (by norm_num)
  · exact energy_i128Fits_of_bound (N := 257) (B := 2 ^ 59) hlenW hbound (by norm_num)

theorem prepareStopPhaseRust_prepareStopPhase_of_i32_row
    {row : List Int} {b r d : Int} {pp : BigPreparedPower}
    (hrow : ∀ x ∈ row, I32Fits x)
    (hlen : row.length ≤ 257)
    (h : prepareStopPhaseRust row b r d = some pp) :
    Fir.prepareStopPhase row b r d = some pp.toPreparedPower := by
  apply prepareStopPhaseRust_prepareStopPhase
  · exact autocorr_i128Fits_of_i32_row hlen hrow
  · exact energy_i128Fits_of_i32_row hlen hrow
  · exact h

theorem preparePassPhaseRust_preparePassPhase_of_i32_row
    {u half phase : Nat} {row : List Int} {b r d : Int} {pp : BigPassPhase}
    (hrow : ∀ x ∈ row, I32Fits x)
    (hlen : row.length ≤ 2 * half + 1)
    (hhalf : half ≤ 128)
    (hu : u ≤ 2 ^ 20)
    (hphase : phase ≤ 2 ^ 20)
    (h : preparePassPhaseRust u half phase row b r d = some pp) :
    Fir.preparePassPhase u half phase row b r d =
      some pp.toPreparedPassPhase := by
  have hripLags := autocorr_i128Fits_of_i32_row (by omega : row.length ≤ 257) hrow
  have hripEnergy := energy_i128Fits_of_i32_row (by omega : row.length ≤ 257) hrow
  have hw := weighted_i128Fits_of_i32_row hrow hlen hhalf hu hphase
  exact preparePassPhaseRust_preparePassPhase hripLags hripEnergy hw.1 hw.2 h

theorem prepareStopPhaseRust_stopOKG_of_i32_row
    {row : List Int} {b r d : Int} {q : Nat} {pp : BigPreparedPower}
    (hrow : ∀ x ∈ row, I32Fits x)
    (hlen : row.length ≤ 257)
    (h : prepareStopPhaseRust row b r d = some pp)
    (hok : pp.toPreparedPower.ok 0
      ((1073741824 : Int) * (1073741824 : Int))
      ((q : Int) * (q : Int)) = true) :
    stopOKG b r d q row = true := by
  exact prepareStopPhaseRust_stopOKG
    (autocorr_i128Fits_of_i32_row hlen hrow)
    (energy_i128Fits_of_i32_row hlen hrow) h hok

theorem preparePassPhaseRust_passOKG_of_i32_row
    {u half phase ripple slope : Nat} {row : List Int} {b r d : Int}
    {pp : BigPassPhase}
    (hrow : ∀ x ∈ row, I32Fits x)
    (hlen : row.length ≤ 2 * half + 1)
    (hhalf : half ≤ 128)
    (hu : u ≤ 2 ^ 20)
    (hphase : phase ≤ 2 ^ 20)
    (hlenEq : row.length = 2 * half + 1)
    (hsum : row.sum = (1073741824 : Int))
    (h : preparePassPhaseRust u half phase row b r d = some pp)
    (hrip : pp.ripple.toPreparedPower.ok
      ((1073741824 : Int) * (1073741824 : Int))
      ((1073741824 : Int) * (1073741824 : Int)) (ripple : Int) = true)
    (hslp : pp.slope.toPreparedPower.ok 0
      (((u : Int) * (1073741824 : Int)) * ((u : Int) * (1073741824 : Int)))
      ((slope : Int) * (slope : Int)) = true) :
    passOKG u half b r d ripple slope phase row = true := by
  have hripLags := autocorr_i128Fits_of_i32_row (by omega : row.length ≤ 257) hrow
  have hripEnergy := energy_i128Fits_of_i32_row (by omega : row.length ≤ 257) hrow
  have hw := weighted_i128Fits_of_i32_row hrow hlen hhalf hu hphase
  exact preparePassPhaseRust_passOKG hripLags hripEnergy hw.1 hw.2
    hlenEq hsum h hrip hslp
