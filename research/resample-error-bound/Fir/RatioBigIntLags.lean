module

public import Fir.RatioBigIntPower

set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false

/-!
Rust `cert.rs` 中从行系数生成 `BigInt` 自相关滞后项与能量的模型：

* `autocorr_lags_i128`：外层 `for lag in 1..n`，内层 `for i in 0..n-lag`
  累加 `xs[i] * xs[i+lag]`；
* `energy0_i128`：逐项累加 `x * x`；
* `lags_to_big`：把 `i128` 滞后列表逐项经 `BigInt::from_i128` 转成 `BigInt`。

模型以 `List Int` 表示 `Vec<i128>` 的数学值。证明内层循环等于结构递归的
`lagSum`，外层循环等于 `List.range` 映射，再把滞后列表与 `Fir.lags` / `Fir.energy0`
对齐，并接到 `lagsToBig` 的 `BigIntModel.value` 与 `WellFormed`。
-/

@[expose] public section

noncomputable section

namespace Fir

/-- Rust `autocorr_lags_i128` 内层循环：从 `i` 开始执行 `steps` 次，
    累加 `xs[i] * xs[i + lag]`。 -/
def autocorrInner (xs : List Int) (lag : Nat) :
    Nat → Nat → Int → Int
  | 0, _, acc => acc
  | steps + 1, i, acc =>
      autocorrInner xs lag steps (i + 1)
        (acc + xs.getD i 0 * xs.getD (i + lag) 0)

/-- Rust `autocorr_lags_i128` 中对应单个 `lag` 的内层循环结果。 -/
def autocorrLagRust (xs : List Int) (lag : Nat) : Int :=
  autocorrInner xs lag (xs.length - lag) 0 0

/-- Rust `autocorr_lags_i128` 外层循环：从 `lag` 开始执行 `steps` 次，
    每次计算当前 `lag` 并压入结果。 -/
def autocorrOuter (xs : List Int) :
    Nat → Nat → List Int → List Int
  | 0, _, acc => acc
  | steps + 1, lag, acc =>
      autocorrOuter xs steps (lag + 1) (acc ++ [autocorrLagRust xs lag])

/-- Rust `autocorr_lags_i128` 的完整模型。 -/
def autocorrLagsRust (xs : List Int) : List Int :=
  autocorrOuter xs (xs.length - 1) 1 []

/-- 结构递归的滞后项：`lagSum [a0, a1, ...] (j+1)` 等于
    `a0 * xs[j] + lagSum (tail xs) (j+1)`。 -/
def lagSum : List Int → Nat → Int
  | [], _ => 0
  | _ :: _, 0 => 0
  | a :: as, j + 1 => a * as.getD j 0 + lagSum as (j + 1)

/-- Rust `energy0_i128` 的逐项平方累加模型。 -/
def energy0Rust : List Int → Int
  | [] => 0
  | x :: xs => x * x + energy0Rust xs

/-- Rust `lags_to_big`：把每个 `i128` 滞后值经 `BigInt::from_i128` 转为 `BigInt`。 -/
def lagsToBigRust (lags : List Int) : List BigIntModel :=
  lags.map fromI128Rust

/-- Rust `BigInt::from_i128(energy0_i128(row))`。 -/
def energyToBigRust (row : List Int) : BigIntModel :=
  fromI128Rust (energy0Rust row)

private theorem getD_eq_zero_of_length_le {xs : List Int} {i : Nat}
    (h : xs.length ≤ i) : xs.getD i 0 = 0 := by
  induction xs generalizing i with
  | nil => simp
  | cons x xs ih =>
      cases i with
      | zero => simp at h
      | succ k =>
          rw [List.getD_cons_succ]
          apply ih
          simp at h
          omega

private theorem lagSum_eq_zero_of_length_le (xs : List Int) :
    ∀ lag, xs.length ≤ lag → lagSum xs lag = 0 := by
  induction xs with
  | nil =>
      intro lag _
      simp [lagSum]
  | cons a as ih =>
      intro lag h
      cases lag with
      | zero =>
          simp [lagSum]
      | succ j =>
          have hlen : as.length ≤ j := by
            simp at h
            omega
          unfold lagSum
          have hget : as.getD j 0 = 0 := getD_eq_zero_of_length_le (by omega)
          have hrec : lagSum as (j + 1) = 0 := ih (j + 1) (by omega)
          rw [hget, hrec]
          simp

private theorem getD_drop (xs : List Int) (i j : Nat) :
    (xs.drop i).getD j 0 = xs.getD (i + j) 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]

private theorem autocorrInner_spec (xs : List Int) (j steps i : Nat) (acc : Int)
    (h : i + steps = xs.length - (j + 1)) :
    autocorrInner xs (j + 1) steps i acc =
      acc + lagSum (xs.drop i) (j + 1) := by
  induction steps generalizing i acc with
  | zero =>
      have hlen : (xs.drop i).length ≤ j + 1 := by
        rw [List.length_drop]
        omega
      rw [show autocorrInner xs (j + 1) 0 i acc = acc from rfl]
      rw [lagSum_eq_zero_of_length_le (xs.drop i) (j + 1) hlen, add_zero]
  | succ steps ih =>
      have h' : (i + 1) + steps = xs.length - (j + 1) := by omega
      have hi : i < xs.length := by
        have hle : i + (steps + 1) ≤ xs.length := by
          have : i + (steps + 1) = xs.length - (j + 1) := h
          omega
        omega
      rw [show autocorrInner xs (j + 1) (steps + 1) i acc =
          autocorrInner xs (j + 1) steps (i + 1)
            (acc + xs.getD i 0 * xs.getD (i + (j + 1)) 0) from rfl]
      rw [ih (i + 1) _ h']
      have hdrop := List.drop_eq_getElem_cons (l := xs) hi
      have hget_elem : xs[i] = xs.getD i 0 := by
        exact List.getElem_eq_getD (l := xs) (i := i) (h := hi) 0
      rw [hdrop, hget_elem]
      simp only [lagSum]
      rw [getD_drop]
      have hidx : i + 1 + j = i + (j + 1) := by omega
      rw [hidx]
      omega

theorem autocorrLagRust_eq_lagSum (xs : List Int) (j : Nat) :
    autocorrLagRust xs (j + 1) = lagSum xs (j + 1) := by
  unfold autocorrLagRust
  have h : 0 + (xs.length - (j + 1)) = xs.length - (j + 1) := by omega
  have hspec := autocorrInner_spec xs j (xs.length - (j + 1)) 0 0 h
  simpa using hspec

private def rangeFrom (start count : Nat) : List Nat :=
  (List.range count).map (fun k => start + k)

private theorem rangeFrom_succ (start count : Nat) :
    rangeFrom start (count + 1) = start :: rangeFrom (start + 1) count := by
  unfold rangeFrom
  rw [List.range_succ_eq_map]
  simp only [List.map_cons, List.map_map]
  congr 1
  apply List.map_congr_left
  intro k _hk
  simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

private theorem autocorrOuter_spec (xs : List Int) :
    ∀ steps lag acc,
      autocorrOuter xs steps lag acc =
        acc ++ (rangeFrom lag steps).map (fun l => autocorrLagRust xs l) := by
  intro steps
  induction steps with
  | zero =>
      intro lag acc
      simp [autocorrOuter, rangeFrom]
  | succ steps ih =>
      intro lag acc
      rw [autocorrOuter]
      rw [ih (lag + 1) (acc ++ [autocorrLagRust xs lag])]
      rw [rangeFrom_succ]
      simp only [List.map_cons, List.append_assoc, List.singleton_append]

theorem autocorrLagsRust_eq_range_map (xs : List Int) :
    autocorrLagsRust xs =
      (List.range (xs.length - 1)).map (fun k => lagSum xs (k + 1)) := by
  unfold autocorrLagsRust
  have hspec := autocorrOuter_spec xs (xs.length - 1) 1 []
  simp only [List.nil_append] at hspec
  rw [hspec]
  unfold rangeFrom
  rw [List.map_map]
  apply List.map_congr_left
  intro k _hk
  simp only [Function.comp_apply]
  have : 1 + k = k + 1 := by omega
  rw [this]
  rw [autocorrLagRust_eq_lagSum xs k]

private theorem combine_getD (a b : List Int) (i : Nat) :
    (Fir.combine a b).getD i 0 = a.getD i 0 + b.getD i 0 := by
  induction a generalizing b i with
  | nil => simp [Fir.combine, List.getD_eq_getElem?_getD]
  | cons a as ih =>
      cases b with
      | nil =>
          cases i <;> simp [Fir.combine, List.getD_eq_getElem?_getD]
      | cons b bs =>
          cases i with
          | zero => simp [Fir.combine, List.getD_eq_getElem?_getD]
          | succ i =>
              simpa [Fir.combine, List.getD_eq_getElem?_getD] using ih bs i

private theorem times_getD (k : Int) (xs : List Int) (i : Nat) :
    (Fir.times k xs).getD i 0 = k * xs.getD i 0 := by
  induction xs generalizing i with
  | nil => simp [Fir.times, List.getD_eq_getElem?_getD]
  | cons x xs ih =>
      cases i with
      | zero => simp [Fir.times, List.getD_eq_getElem?_getD]
      | succ i =>
          simpa [Fir.times, List.getD_eq_getElem?_getD] using ih i

private theorem lags_getD_cons (a : Int) (xs : List Int) (k : Nat) :
    (Fir.lags (a :: xs)).getD k 0 =
      a * xs.getD k 0 + (Fir.lags xs).getD k 0 := by
  simp only [Fir.lags]
  rw [combine_getD, times_getD]

theorem lagSum_eq_lags_getD (xs : List Int) (k : Nat) :
    lagSum xs (k + 1) = (Fir.lags xs).getD k 0 := by
  induction xs generalizing k with
  | nil => simp [lagSum, Fir.lags]
  | cons a as ih =>
      simp only [lagSum]
      rw [lags_getD_cons]
      rw [← ih k]

private theorem combine_length (a b : List Int) :
    (Fir.combine a b).length = max a.length b.length := by
  induction a generalizing b with
  | nil => simp [Fir.combine]
  | cons x xs ih =>
      cases b with
      | nil => simp [Fir.combine]
      | cons y ys =>
          simp only [Fir.combine, List.length_cons]
          rw [ih]
          omega

private theorem times_length (k : Int) (xs : List Int) :
    (Fir.times k xs).length = xs.length := by
  induction xs with
  | nil => simp [Fir.times]
  | cons x xs ih => simp [Fir.times, ih]

private theorem lags_length (xs : List Int) :
    (Fir.lags xs).length = xs.length - 1 := by
  induction xs with
  | nil => simp [Fir.lags]
  | cons a as ih =>
      cases as with
      | nil => simp [Fir.lags, Fir.times, Fir.combine]
      | cons b bs =>
          have ih' : (Fir.lags (b :: bs)).length = bs.length := by
            simpa using ih
          rw [Fir.lags, combine_length, times_length, ih']
          simp

private theorem map_range_getD (l : List Int) :
    (List.range l.length).map (fun k => l.getD k 0) = l := by
  induction l with
  | nil => simp
  | cons a as ih =>
      rw [List.length_cons, List.range_succ_eq_map]
      simp only [List.map_cons, List.map_map]
      congr 1

theorem autocorrLagsRust_eq_lags (xs : List Int) :
    autocorrLagsRust xs = Fir.lags xs := by
  rw [autocorrLagsRust_eq_range_map]
  have hlen : (Fir.lags xs).length = xs.length - 1 := lags_length xs
  have hmap :
      (List.range (xs.length - 1)).map (fun k => lagSum xs (k + 1)) =
        (List.range (Fir.lags xs).length).map (fun k => (Fir.lags xs).getD k 0) := by
    rw [hlen]
    apply List.map_congr_left
    intro k _hk
    exact lagSum_eq_lags_getD xs k
  rw [hmap, map_range_getD]

theorem autocorrLagsRust_length (xs : List Int) :
    (autocorrLagsRust xs).length = xs.length - 1 := by
  rw [autocorrLagsRust_eq_lags]
  exact lags_length xs

theorem energy0Rust_eq_energy0 (row : List Int) :
    energy0Rust row = Fir.energy0 row := by
  induction row with
  | nil => rfl
  | cons x xs ih => simp [energy0Rust, Fir.energy0, ih]

theorem lagsToBigRust_wellFormed (lags : List Int) :
    ∀ x ∈ lagsToBigRust lags, x.WellFormed := by
  intro x hx
  unfold lagsToBigRust at hx
  rw [List.mem_map] at hx
  rcases hx with ⟨z, _hz, rfl⟩
  exact fromI128Rust_wellFormed z

theorem lagsToBigRust_value (lags : List Int)
    (hbound : ∀ z ∈ lags, z.natAbs < bigBase ^ 4) :
    (lagsToBigRust lags).map BigIntModel.value = lags := by
  unfold lagsToBigRust
  rw [List.map_map]
  change List.map (fun z => BigIntModel.value (fromI128Rust z)) lags = lags
  trans lags.map id
  · apply List.map_congr_left
    intro z hz
    simpa using fromI128Rust_value (hbound z hz)
  · simp

theorem energyToBigRust_wellFormed (row : List Int) :
    (energyToBigRust row).WellFormed :=
  fromI128Rust_wellFormed (energy0Rust row)

theorem energyToBigRust_value (row : List Int)
    (hbound : (energy0Rust row).natAbs < bigBase ^ 4) :
    (energyToBigRust row).value = Fir.energy0 row := by
  unfold energyToBigRust
  rw [fromI128Rust_value hbound, energy0Rust_eq_energy0]

theorem lagsToBigRust_autocorr_value (row : List Int)
    (hbound : ∀ z ∈ autocorrLagsRust row, z.natAbs < bigBase ^ 4) :
    (lagsToBigRust (autocorrLagsRust row)).map BigIntModel.value = Fir.lags row := by
  rw [lagsToBigRust_value _ hbound, autocorrLagsRust_eq_lags]

theorem preparePowerBig_autocorr_preparePower
    {b r d : Int} {row : List Int} {pp : BigPreparedPower}
    (hlagsBound : ∀ z ∈ autocorrLagsRust row, z.natAbs < bigBase ^ 4)
    (henergyBound : (energy0Rust row).natAbs < bigBase ^ 4)
    (h : preparePowerBig b r d (lagsToBigRust (autocorrLagsRust row))
          (energyToBigRust row) = some pp) :
    Fir.preparePower b r d row = some pp.toPreparedPower := by
  apply preparePowerBig_preparePower
    (lags := lagsToBigRust (autocorrLagsRust row))
    (energy := energyToBigRust row)
  · exact lagsToBigRust_wellFormed _
  · exact lagsToBigRust_autocorr_value row hlagsBound
  · exact energyToBigRust_value row henergyBound
  · exact h
