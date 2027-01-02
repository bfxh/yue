module

public import Fir.RatioBigIntAddRust
public import Fir.RatioBigIntFrom

set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false

/-!
Rust `cert.rs` 中 BigInt 系数流水线的模型：`combine`、`times_i64`、`sweep`、
`backward`、`PreparedPower::prepare` 与 `PreparedPower::ok`。

本文件以 `List BigIntModel` 表示 Rust 的 `Vec<BigInt>`，逐分支镜像这些函数的
控制流，并把 `.value` 映射回 `Fir.BankCheck` / `Fir.RatioPreparedPower` 的整数
系数语义。
-/

@[expose] public section

noncomputable section

namespace Fir

/-- Rust `combine`: 位置对齐的 BigInt 向量和，较长列表的剩余部分直接克隆。 -/
def combineBig : List BigIntModel → List BigIntModel → List BigIntModel
  | [], bs => bs
  | a :: as, [] => a :: as
  | a :: as, b :: bs => addRustModel a b :: combineBig as bs

/-- Rust `times_i64`: 逐项 `BigInt::mul_i64`。 -/
def timesI64Big (p : List BigIntModel) (factor : Int) : List BigIntModel :=
  p.map (fun x => x.mulI64 factor)

/-- Rust `sweep` 中 `match i` 的相邻项分支（已经乘上公共因子 `r`）。 -/
def adjacentTermBig (r : Int) (p : List BigIntModel) (i : Nat) : BigIntModel :=
  match i with
  | 0 =>
      if 2 ≤ p.length then (p.getD 1 BigIntModel.zero).mulI64 r
      else BigIntModel.zero
  | 1 =>
      let term := (p.getD 0 BigIntModel.zero).mulI64 (2 * r)
      if 3 ≤ p.length then addRustModel term ((p.getD 2 BigIntModel.zero).mulI64 r)
      else term
  | _ =>
      let term := (p.getD (i - 1) BigIntModel.zero).mulI64 r
      if i + 1 < p.length then
        addRustModel term ((p.getD (i + 1) BigIntModel.zero).mulI64 r)
      else term

/-- Rust `sweep` 的单索引循环体：`p[i] * 2b` 加上 `adjacent_term`。 -/
def sweepTermBig (b r : Int) (p : List BigIntModel) (i : Nat) : BigIntModel :=
  let n := p.length
  let value :=
    if i < n then (p.getD i BigIntModel.zero).mulI64 (2 * b)
    else BigIntModel.zero
  addRustModel value (adjacentTermBig r p i)

/-- Rust `sweep`: 对 `i = 0..=n` 逐项计算 `p[i] * 2b` 加上相邻项，精确镜像
    `match i` 的 `0` / `1` / `_` 分支与 `n >= 2` / `n >= 3` / `i + 1 < n` 判断。 -/
def sweepBig (b r : Int) (p : List BigIntModel) : List BigIntModel :=
  if p.length = 0 then []
  else (List.range (p.length + 1)).map (fun i => sweepTermBig b r p i)

/-- Rust `backward`: 递归构造 `(s, p, q)`，从尾到头处理 `lags`。 -/
def backwardBig (b r d : Int) : List BigIntModel → BigIntModel × List BigIntModel × List BigIntModel
  | [] => (BigIntModel.one, [], [])
  | a :: xs =>
      let (s, p, q) := backwardBig b r d xs
      let ds := s.mulI64 d
      let coeff := ds.mul a
      let swept := sweepBig b r p
      let negQ := timesI64Big q (-d)
      let inner := combineBig swept negQ
      let nextP := combineBig [coeff] inner
      let nextQ := timesI64Big p d
      (ds, nextP, nextQ)

/-- Rust `PreparedPower` 的 BigInt 字段模型。 -/
structure BigPreparedPower where
  ds : BigIntModel
  first : BigIntModel
  tailMass : BigIntModel
  energy : BigIntModel

/-- Rust `PreparedPower::prepare` 的 BigInt 模型。 -/
def preparePowerBig (b r d : Int) (lags : List BigIntModel) (energy : BigIntModel) :
    Option BigPreparedPower :=
  if d ≤ 0 then none
  else
    let (s, p, q) := backwardBig b r d lags
    let ds := s.mulI64 d
    let swept := sweepBig b r p
    let negQ := timesI64Big q (-2 * d)
    let inner := combineBig swept negQ
    let first := inner.headD BigIntModel.zero
    let tailMass := inner.tail.foldl
      (fun acc value => addRustModel acc (absRustModel value)) BigIntModel.zero
    some ⟨ds, first, tailMass, energy⟩

/-- 把 BigInt 步骤按 `.value` 投影后的整数 `prepare` 辅助函数：输入为已算好的
    `lags` 与 `energy`，输出与 `Fir.preparePower` 同一结构。 -/
def preparePowerFromLags (b r d : ℤ) (lags : List ℤ) (energy : ℤ) : Option PreparedPower :=
  if 0 < d then
    let (s, p, q) := Fir.backward b r d lags
    let inner := Fir.combine (Fir.sweep b r p) (Fir.times (-2 * d) q)
    some ⟨s * d, inner.headD 0, mass inner.tail, energy⟩
  else none

/-- Rust `PreparedPower::ok` 的 BigInt 模型。 -/
def okBig (pp : BigPreparedPower) (goal tolerance den : BigIntModel) : Bool :=
  if isPositiveModel pp.ds && isPositiveModel den then
    let term0 := pp.ds.mul (subRustModel pp.energy goal)
    let firstTotal := addRustModel term0 pp.first
    let mass := addRustModel (absRustModel firstTotal) pp.tailMass
    let lhs := den.mul mass
    let rhs := tolerance.mul pp.ds
    leModel lhs rhs
  else false

/-- 把 BigInt 状态按 `.value` 投影到整数证书模型 `PreparedPower`。 -/
def BigPreparedPower.toPreparedPower (pp : BigPreparedPower) : PreparedPower :=
  ⟨pp.ds.value, pp.first.value, pp.tailMass.value, pp.energy.value⟩


private theorem getD_combine (a b : List ℤ) (i : Nat) :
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

private theorem getD_times (k : ℤ) (xs : List ℤ) (i : Nat) :
    (Fir.times k xs).getD i 0 = k * xs.getD i 0 := by
  induction xs generalizing i with
  | nil => simp [Fir.times, List.getD_eq_getElem?_getD]
  | cons a as ih =>
      cases i with
      | zero => simp [Fir.times, List.getD_eq_getElem?_getD]
      | succ i =>
          simpa [Fir.times, List.getD_eq_getElem?_getD] using ih i

private theorem getD_eq_zero_of_length_le (l : List ℤ) (i : Nat) (h : l.length ≤ i) :
    l.getD i 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none_iff.mpr h]
  rfl

private theorem getD_cons_zero (a : ℤ) (l : List ℤ) : (a :: l).getD 0 0 = a := by
  simp [List.getD_eq_getElem?_getD]

private theorem getD_cons_succ (a : ℤ) (l : List ℤ) (i : Nat) :
    (a :: l).getD (i + 1) 0 = l.getD i 0 := by
  simp [List.getD_eq_getElem?_getD]

private theorem getD_nil_zero (i : Nat) : (([].getD i 0) : ℤ) = 0 := by
  simp [List.getD_eq_getElem?_getD]

private theorem getD_adjacent (xs : List ℤ) (i : Nat) :
    (Fir.adjacent xs).getD i 0 =
      match i with
      | 0 => if 2 ≤ xs.length then xs.getD 1 0 else 0
      | 1 => 2 * xs.getD 0 0 + (if 2 < xs.length then xs.getD 2 0 else 0)
      | _ => xs.getD (i - 1) 0 + (if i + 1 < xs.length then xs.getD (i + 1) 0 else 0) := by
  cases xs with
  | nil =>
      cases i with
      | zero => simp [Fir.adjacent]
      | succ i =>
          cases i with
          | zero => simp [Fir.adjacent]
          | succ i => simp [Fir.adjacent]
  | cons a as =>
      rw [Fir.adjacent, getD_combine, getD_combine]
      cases i with
      | zero =>
          simp only [getD_cons_zero, zero_add]
          by_cases hnil : as = []
          · subst hnil
            simp [Fir.adjacent]
          · have hlen : 1 ≤ as.length := List.length_pos_of_ne_nil hnil
            have hcond : 2 ≤ (a :: as).length := by simp; omega
            rw [if_pos hcond, getD_cons_succ]
      | succ i =>
          cases i with
          | zero =>
              simp only [getD_cons_zero, getD_cons_succ]
              by_cases hcond : 2 < (a :: as).length
              · rw [if_pos hcond]
                simp only [Nat.zero_add]
                ring
              · rw [if_neg hcond]
                have hle : as.length ≤ 1 := by simp at hcond; omega
                have hz : as.getD 1 0 = 0 := getD_eq_zero_of_length_le as 1 hle
                rw [hz]
                ring
          | succ m =>
              simp only [getD_cons_zero, getD_cons_succ]
              rw [getD_nil_zero m, zero_add]
              have hsub : m + 1 + 1 - 1 = m + 1 := by omega
              rw [hsub, getD_cons_succ]
              by_cases hcond : m + 2 < as.length
              · have hcond' : m + 1 + 1 + 1 < (a :: as).length := by simp; omega
                rw [if_pos hcond']
              · have hcond' : ¬ (m + 1 + 1 + 1 < (a :: as).length) := by simp; omega
                rw [if_neg hcond']
                have hle : as.length ≤ m + 2 := by omega
                have hz : as.getD (m + 2) 0 = 0 := getD_eq_zero_of_length_le as (m + 2) hle
                rw [hz]

private theorem getD_map_value (p : List BigIntModel) (i : Nat) :
    (p.map BigIntModel.value).getD i 0 = (p.getD i BigIntModel.zero).value := by
  by_cases h : i < p.length
  · have h1 : i < (p.map BigIntModel.value).length := by simpa using h
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h,
      List.getElem?_eq_getElem h1, List.getElem_map]
  · have hle : p.length ≤ i := Nat.le_of_not_gt h
    have hle' : (p.map BigIntModel.value).length ≤ i := by simpa using hle
    have hz : p.getD i BigIntModel.zero = BigIntModel.zero := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none_iff.mpr hle]
      rfl
    rw [hz, List.getD_eq_getElem?_getD, List.getElem?_eq_none_iff.mpr hle']
    simp [BigIntModel.zero, BigIntModel.value, limbVal]

private theorem getD_wellFormed {p : List BigIntModel}
    (hp : ∀ x ∈ p, x.WellFormed) (i : Nat) :
    (p.getD i BigIntModel.zero).WellFormed := by
  by_cases h : i < p.length
  · have hget : p.getD i BigIntModel.zero = p[i] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
    rw [hget]
    exact hp p[i] (List.getElem_mem h)
  · have hle : p.length ≤ i := Nat.le_of_not_gt h
    have hget : p.getD i BigIntModel.zero = BigIntModel.zero := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none_iff.mpr hle]
      rfl
    rw [hget]
    exact bigIntModel_wellFormed_zero

private theorem getD_wellFormed_map {p : List BigIntModel}
    (hp : ∀ x ∈ p, x.WellFormed) (i : Nat) :
    (p.map BigIntModel.value).getD i 0 = (p.getD i BigIntModel.zero).value :=
  getD_map_value p i

theorem combineBig_value {a b : List BigIntModel}
    (ha : ∀ x ∈ a, x.WellFormed) (hb : ∀ x ∈ b, x.WellFormed) :
    (combineBig a b).map BigIntModel.value =
      Fir.combine (a.map BigIntModel.value) (b.map BigIntModel.value) := by
  induction a generalizing b with
  | nil => simp [combineBig, Fir.combine]
  | cons x xs ih =>
      cases b with
      | nil => simp [combineBig, Fir.combine]
      | cons y ys =>
          simp only [combineBig, List.map_cons, Fir.combine]
          rw [addRustModel_value (ha x (by simp)) (hb y (by simp))]
          congr 1
          exact ih (b := ys)
            (fun z hz => ha z (by simp [hz]))
            (fun z hz => hb z (by simp [hz]))

theorem combineBig_wellFormed {a b : List BigIntModel}
    (ha : ∀ x ∈ a, x.WellFormed) (hb : ∀ x ∈ b, x.WellFormed) :
    ∀ z ∈ combineBig a b, z.WellFormed := by
  induction a generalizing b with
  | nil =>
      intro z hz
      exact hb z (by simpa [combineBig] using hz)
  | cons x xs ih =>
      cases b with
      | nil =>
          intro z hz
          exact ha z (by simpa [combineBig] using hz)
      | cons y ys =>
          intro z hz
          simp only [combineBig, List.mem_cons] at hz
          rcases hz with rfl | hz
          · exact addRustModel_wellFormed (ha x (by simp)) (hb y (by simp))
          · exact ih (fun w hw => ha w (by simp [hw]))
              (fun w hw => hb w (by simp [hw])) z hz

theorem timesI64Big_value (p : List BigIntModel) (factor : Int) :
    (timesI64Big p factor).map BigIntModel.value =
      Fir.times factor (p.map BigIntModel.value) := by
  induction p with
  | nil => simp [timesI64Big, Fir.times]
  | cons x xs ih =>
      change (x.mulI64 factor).value :: (timesI64Big xs factor).map BigIntModel.value =
        factor * x.value :: Fir.times factor (xs.map BigIntModel.value)
      rw [bigIntModel_value_mulI64, ih]
      congr 1
      ring

theorem timesI64Big_wellFormed {p : List BigIntModel}
    (hp : ∀ x ∈ p, x.WellFormed) (factor : Int) :
    ∀ y ∈ timesI64Big p factor, y.WellFormed := by
  intro y hy
  simp only [timesI64Big, List.mem_map] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  exact bigIntModel_wellFormed_mulI64 factor (hp x hx)

private theorem adjacentTermBig_wellFormed (r : Int) (p : List BigIntModel)
    (hp : ∀ x ∈ p, x.WellFormed) (i : Nat) :
    (adjacentTermBig r p i).WellFormed := by
  cases i with
  | zero =>
      simp only [adjacentTermBig]
      split_ifs with h
      · exact bigIntModel_wellFormed_mulI64 r (getD_wellFormed hp 1)
      · exact bigIntModel_wellFormed_zero
  | succ i =>
      cases i with
      | zero =>
          simp only [adjacentTermBig]
          split_ifs with h
          · exact addRustModel_wellFormed
              (bigIntModel_wellFormed_mulI64 _ (getD_wellFormed hp 0))
              (bigIntModel_wellFormed_mulI64 _ (getD_wellFormed hp 2))
          · exact bigIntModel_wellFormed_mulI64 _ (getD_wellFormed hp 0)
      | succ m =>
          simp only [adjacentTermBig]
          split_ifs with h
          · exact addRustModel_wellFormed
              (bigIntModel_wellFormed_mulI64 _ (getD_wellFormed hp (Nat.succ (Nat.succ m) - 1)))
              (bigIntModel_wellFormed_mulI64 _ (getD_wellFormed hp (Nat.succ (Nat.succ m) + 1)))
          · exact bigIntModel_wellFormed_mulI64 _ (getD_wellFormed hp (Nat.succ (Nat.succ m) - 1))

private theorem adjacentTermBig_value (r : Int) (p : List BigIntModel)
    (hp : ∀ x ∈ p, x.WellFormed) (i : Nat) :
    (adjacentTermBig r p i).value =
      r * (Fir.adjacent (p.map BigIntModel.value)).getD i 0 := by
  cases i with
  | zero =>
      rw [getD_adjacent]
      simp only [List.length_map]
      simp only [adjacentTermBig]
      by_cases h : 2 ≤ p.length
      · simp only [if_pos h, getD_map_value]
        rw [bigIntModel_value_mulI64]
        ring
      · simp only [if_neg h]
        simp [BigIntModel.zero, BigIntModel.value, limbVal]
  | succ i =>
      cases i with
      | zero =>
          rw [getD_adjacent]
          simp only [List.length_map]
          simp only [adjacentTermBig]
          by_cases h : 3 ≤ p.length
          · have h2 : 2 < p.length := by omega
            rw [if_pos h]
            simp only [h2, if_pos]
            rw [addRustModel_value
              (bigIntModel_wellFormed_mulI64 _ (getD_wellFormed hp 0))
              (bigIntModel_wellFormed_mulI64 _ (getD_wellFormed hp 2))]
            rw [bigIntModel_value_mulI64, bigIntModel_value_mulI64]
            rw [getD_map_value p 0, getD_map_value p 2]
            ring
          · have h2 : ¬ 2 < p.length := by omega
            rw [if_neg h]
            simp only [h2, if_false]
            rw [bigIntModel_value_mulI64, getD_map_value p 0]
            ring
      | succ m =>
          rw [getD_adjacent]
          simp only [List.length_map]
          simp only [adjacentTermBig]
          have hsub : Nat.succ (Nat.succ m) - 1 = Nat.succ m := by omega
          rw [hsub]
          have hidx : m + 1 + 1 + 1 = 3 + m := by omega
          rw [hidx]
          by_cases h : 3 + m < p.length
          · simp only [if_pos h]
            rw [addRustModel_value
              (bigIntModel_wellFormed_mulI64 _ (getD_wellFormed hp (Nat.succ m)))
              (bigIntModel_wellFormed_mulI64 _ (getD_wellFormed hp (3 + m)))]
            rw [bigIntModel_value_mulI64, bigIntModel_value_mulI64]
            rw [getD_map_value p (Nat.succ m), getD_map_value p (3 + m)]
            ring
          · simp only [if_neg h]
            rw [bigIntModel_value_mulI64, getD_map_value p (Nat.succ m)]
            ring

private theorem sweepTermBig_wellFormed (b r : Int) (p : List BigIntModel)
    (hp : ∀ x ∈ p, x.WellFormed) (i : Nat) :
    (sweepTermBig b r p i).WellFormed := by
  unfold sweepTermBig
  apply addRustModel_wellFormed
  · by_cases h : i < p.length
    · simp only [h, if_pos]
      exact bigIntModel_wellFormed_mulI64 _ (getD_wellFormed hp i)
    · simp only [h, if_neg]
      exact bigIntModel_wellFormed_zero
  · exact adjacentTermBig_wellFormed r p hp i

private theorem sweepTermBig_value (b r : Int) (p : List BigIntModel)
    (hp : ∀ x ∈ p, x.WellFormed) (i : Nat) :
    (sweepTermBig b r p i).value =
      (2 * b) * (p.map BigIntModel.value).getD i 0 +
        r * (Fir.adjacent (p.map BigIntModel.value)).getD i 0 := by
  unfold sweepTermBig
  rw [addRustModel_value]
  · have hval : (if i < p.length then
        (p.getD i BigIntModel.zero).mulI64 (2 * b) else BigIntModel.zero).value =
        (2 * b) * (p.map BigIntModel.value).getD i 0 := by
      by_cases h : i < p.length
      · simp only [h, if_pos, bigIntModel_value_mulI64]
        rw [getD_map_value p i]
        ring
      · simp only [h, if_neg]
        have hle : p.length ≤ i := Nat.le_of_not_gt h
        have hz : (p.map BigIntModel.value).getD i 0 = 0 := by
          apply getD_eq_zero_of_length_le
          simpa using hle
        rw [hz]
        simp [BigIntModel.zero, BigIntModel.value, limbVal]
    rw [hval, adjacentTermBig_value r p hp i]
  · by_cases h : i < p.length
    · simp only [h, if_pos]
      exact bigIntModel_wellFormed_mulI64 _ (getD_wellFormed hp i)
    · simp only [h, if_neg]
      exact bigIntModel_wellFormed_zero
  · exact adjacentTermBig_wellFormed r p hp i

private theorem getD_sweep (b r : ℤ) (xs : List ℤ) (i : Nat) :
    (Fir.sweep b r xs).getD i 0 =
      (2 * b) * xs.getD i 0 + r * (Fir.adjacent xs).getD i 0 := by
  rw [Fir.sweep, getD_combine, getD_times, getD_times]

private theorem length_combine (a b : List ℤ) :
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

private theorem length_times (k : ℤ) (xs : List ℤ) :
    (Fir.times k xs).length = xs.length := by
  induction xs with
  | nil => simp [Fir.times]
  | cons a as ih => simp [Fir.times, ih]

private theorem length_adjacent (xs : List ℤ) :
    (Fir.adjacent xs).length = if xs = [] then 0 else xs.length + 1 := by
  induction xs with
  | nil => simp [Fir.adjacent]
  | cons a as ih =>
      rw [Fir.adjacent, length_combine, length_combine]
      simp only [List.cons_ne_nil, if_false, List.length_cons, List.length_nil]
      clear ih
      omega

private theorem length_sweep_of_ne_nil {b r : ℤ} {xs : List ℤ} (hne : xs ≠ []) :
    (Fir.sweep b r xs).length = xs.length + 1 := by
  rw [Fir.sweep, length_combine, length_times, length_times, length_adjacent]
  simp [hne]

private theorem range_map_getD (l : List ℤ) (n : Nat) (hlen : l.length = n) :
    (List.range n).map (fun i => l.getD i 0) = l := by
  apply List.ext_getElem
  · simp [hlen]
  · intro i h1 h2
    have hi : i < n := by simpa using h1
    have hil : i < l.length := by omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hil]

theorem sweepBig_value {b r : Int} {p : List BigIntModel}
    (hp : ∀ x ∈ p, x.WellFormed) :
    (sweepBig b r p).map BigIntModel.value =
      Fir.sweep b r (p.map BigIntModel.value) := by
  cases p with
  | nil => simp [sweepBig, Fir.sweep, Fir.adjacent, Fir.times, Fir.combine]
  | cons a as =>
      have hpne' : ((a :: as).map BigIntModel.value) ≠ [] := by simp
      have hrange : (List.range ((a :: as).length + 1)).map
          (fun i => (Fir.sweep b r ((a :: as).map BigIntModel.value)).getD i 0) =
          Fir.sweep b r ((a :: as).map BigIntModel.value) := by
        apply range_map_getD
        rw [length_sweep_of_ne_nil hpne']
        simp
      simp only [sweepBig, List.length_cons, Nat.succ_ne_zero, if_false, List.map_map]
      trans (List.range ((a :: as).length + 1)).map
          (fun i => (Fir.sweep b r ((a :: as).map BigIntModel.value)).getD i 0)
      · apply List.map_congr_left
        intro i hi
        simp only [Function.comp_def]
        rw [sweepTermBig_value b r (a :: as) hp i]
        rw [getD_sweep]
      · exact hrange

theorem sweepBig_wellFormed {b r : Int} {p : List BigIntModel}
    (hp : ∀ x ∈ p, x.WellFormed) :
    ∀ z ∈ sweepBig b r p, z.WellFormed := by
  intro z hz
  by_cases hzero : p.length = 0
  · simp [sweepBig, hzero] at hz
  · simp only [sweepBig, hzero, if_false, List.mem_map] at hz
    obtain ⟨i, hi, rfl⟩ := hz
    exact sweepTermBig_wellFormed b r p hp i

theorem backwardBig_wellFormed {b r d : Int} {xs : List BigIntModel}
    (hx : ∀ x ∈ xs, x.WellFormed) :
    (backwardBig b r d xs).1.WellFormed ∧
    (∀ y ∈ (backwardBig b r d xs).2.1, y.WellFormed) ∧
    (∀ y ∈ (backwardBig b r d xs).2.2, y.WellFormed) := by
  induction xs with
  | nil =>
      simp [backwardBig, bigIntModel_wellFormed_one]
  | cons a as ih =>
      have htail : ∀ x ∈ as, x.WellFormed := fun x hxx => hx x (by simp [hxx])
      have ha : a.WellFormed := hx a (by simp)
      have hrec := ih htail
      rcases hback : backwardBig b r d as with ⟨s, p, q⟩
      rw [hback] at hrec
      obtain ⟨hs, hp, hq⟩ := hrec
      simp only [backwardBig, hback]
      refine ⟨?_, ?_, ?_⟩
      · exact bigIntModel_wellFormed_mulI64 d hs
      · intro y hy
        exact combineBig_wellFormed
          (by
            intro z hz
            rw [List.mem_singleton] at hz
            subst z
            exact bigIntModel_wellFormed_mul (bigIntModel_wellFormed_mulI64 d hs) ha)
          (combineBig_wellFormed (sweepBig_wellFormed hp)
            (timesI64Big_wellFormed hq (-d)))
          y hy
      · intro y hy
        exact timesI64Big_wellFormed hp d y hy

theorem backwardBig_value {b r d : Int} {xs : List BigIntModel}
    (hx : ∀ x ∈ xs, x.WellFormed) :
    (backwardBig b r d xs).1.value = (Fir.backward b r d (xs.map BigIntModel.value)).1 ∧
    (backwardBig b r d xs).2.1.map BigIntModel.value =
      (Fir.backward b r d (xs.map BigIntModel.value)).2.1 ∧
    (backwardBig b r d xs).2.2.map BigIntModel.value =
      (Fir.backward b r d (xs.map BigIntModel.value)).2.2 := by
  induction xs with
  | nil =>
      simp [backwardBig, Fir.backward, BigIntModel.one, BigIntModel.value, limbVal]
  | cons a as ih =>
      have htail : ∀ x ∈ as, x.WellFormed := fun x hxx => hx x (by simp [hxx])
      have ha : a.WellFormed := hx a (by simp)
      have hrec := ih htail
      have hWF := backwardBig_wellFormed (b := b) (r := r) (d := d) htail
      rcases hback : backwardBig b r d as with ⟨s, p, q⟩
      rw [hback] at hrec hWF
      dsimp only at hrec hWF
      obtain ⟨hsval, hpval, hqval⟩ := hrec
      obtain ⟨hsWF, hpWF, hqWF⟩ := hWF
      rcases hfb : Fir.backward b r d (as.map BigIntModel.value) with ⟨s', p', q'⟩
      rw [hfb] at hsval hpval hqval
      dsimp only at hsval hpval hqval
      simp only [backwardBig, hback, Fir.backward, hfb, List.map_cons]
      refine ⟨?_, ?_, ?_⟩
      · simp only [bigIntModel_value_mulI64, hsval]
        ring
      · set coeff : BigIntModel := (s.mulI64 d).mul a
        have hcoeffWF : coeff.WellFormed :=
          bigIntModel_wellFormed_mul (bigIntModel_wellFormed_mulI64 d hsWF) ha
        have hsweepWF : ∀ z ∈ sweepBig b r p, z.WellFormed := sweepBig_wellFormed hpWF
        have hnegWF : ∀ z ∈ timesI64Big q (-d), z.WellFormed :=
          timesI64Big_wellFormed hqWF (-d)
        have hinnerWF : ∀ z ∈ combineBig (sweepBig b r p) (timesI64Big q (-d)), z.WellFormed :=
          combineBig_wellFormed hsweepWF hnegWF
        have hinnerVal : (combineBig (sweepBig b r p) (timesI64Big q (-d))).map
            BigIntModel.value =
            Fir.combine (Fir.sweep b r p') (Fir.times (-d) q') := by
          rw [combineBig_value hsweepWF hnegWF, sweepBig_value hpWF, hpval, timesI64Big_value, hqval]
        have hP := combineBig_value (a := [coeff])
          (b := combineBig (sweepBig b r p) (timesI64Big q (-d)))
          (by
            intro z hz
            rw [List.mem_singleton] at hz
            subst z
            exact hcoeffWF) hinnerWF
        change (combineBig [coeff] (combineBig (sweepBig b r p) (timesI64Big q (-d)))).map
            BigIntModel.value =
          Fir.combine [d * s' * a.value] (Fir.combine (Fir.sweep b r p') (Fir.times (-d) q'))
        rw [hP, hinnerVal]
        simp only [List.map_cons, List.map_nil]
        have hcoeffVal : coeff.value = d * s' * a.value := by
          simp only [coeff, bigIntModel_value_mul, bigIntModel_value_mulI64, hsval]
          ring
        rw [hcoeffVal]
      · change (timesI64Big p d).map BigIntModel.value = Fir.times d p'
        rw [timesI64Big_value, hpval]

private theorem absRustModel_wellFormed {x : BigIntModel} (hx : x.WellFormed) :
    (absRustModel x).WellFormed := by
  rw [absRustModel_eq_abs]
  exact bigIntModel_wellFormed_abs hx

private theorem absRustModel_value (x : BigIntModel) :
    (absRustModel x).value = |x.value| := by
  rw [absRustModel_eq_abs, bigIntModel_value_abs]
  by_cases h : x.value < 0
  · rw [if_pos h, abs_of_neg h]
  · rw [if_neg h, abs_of_nonneg (by omega)]

private theorem foldl_absAdd_value (l : List BigIntModel) (acc : BigIntModel)
    (hacc : acc.WellFormed) (hl : ∀ x ∈ l, x.WellFormed) :
    (l.foldl (fun a v => addRustModel a (absRustModel v)) acc).value =
      acc.value + mass (l.map BigIntModel.value) := by
  induction l generalizing acc with
  | nil => simp [mass]
  | cons x xs ih =>
      have hx : x.WellFormed := hl x (by simp)
      have htail : ∀ y ∈ xs, y.WellFormed := fun y hy => hl y (by simp [hy])
      have hacc' : (addRustModel acc (absRustModel x)).WellFormed :=
        addRustModel_wellFormed hacc (absRustModel_wellFormed hx)
      have hstep := ih (addRustModel acc (absRustModel x)) hacc' htail
      change (List.foldl (fun a v => addRustModel a (absRustModel v))
          (addRustModel acc (absRustModel x)) xs).value =
        acc.value + mass (BigIntModel.value x :: List.map BigIntModel.value xs)
      rw [hstep]
      rw [addRustModel_value hacc (absRustModel_wellFormed hx), absRustModel_value]
      simp [mass]
      ring

private theorem value_headD_zero (l : List BigIntModel) :
    (l.headD BigIntModel.zero).value = (l.map BigIntModel.value).headD 0 := by
  cases l with
  | nil => simp [List.headD, BigIntModel.zero, BigIntModel.value, limbVal]
  | cons x xs => simp [List.headD]

private theorem map_tail_value (l : List BigIntModel) :
    (l.tail.map BigIntModel.value) = (l.map BigIntModel.value).tail := by
  cases l <;> simp

private theorem preparePowerFromLags_eq_preparePower (b r d : ℤ) (row : List ℤ) :
    preparePowerFromLags b r d (Fir.lags row) (Fir.energy0 row) =
      Fir.preparePower b r d row := by
  rfl

theorem preparePowerBig_value {b r d : Int} {lags : List BigIntModel}
    {energy : BigIntModel}
    (hWF : ∀ x ∈ lags, x.WellFormed) :
    (preparePowerBig b r d lags energy).map BigPreparedPower.toPreparedPower =
      preparePowerFromLags b r d (lags.map BigIntModel.value) energy.value := by
  unfold preparePowerBig preparePowerFromLags
  by_cases hd : d ≤ 0
  · have hnot : ¬ 0 < d := by omega
    simp only [hd, if_true, hnot, if_false]
    rfl
  · have hdpos : 0 < d := by omega
    rw [if_neg (show ¬ d ≤ 0 by omega), if_pos hdpos]
    rcases hback : backwardBig b r d lags with ⟨s, p, q⟩
    have hrec := backwardBig_value (b := b) (r := r) (d := d) hWF
    rw [hback] at hrec
    dsimp only at hrec
    obtain ⟨hsval, hpval, hqval⟩ := hrec
    have hWFback := backwardBig_wellFormed (b := b) (r := r) (d := d) hWF
    rw [hback] at hWFback
    dsimp only at hWFback
    obtain ⟨hsWF, hpWF, hqWF⟩ := hWFback
    rcases hfb : Fir.backward b r d (lags.map BigIntModel.value) with ⟨s', p', q'⟩
    rw [hfb] at hsval hpval hqval
    dsimp only at hsval hpval hqval
    simp only [hback, hfb, Option.map_some, Option.some.injEq,
      BigPreparedPower.toPreparedPower, PreparedPower.mk.injEq]
    have hpWF' : ∀ z ∈ p, z.WellFormed := hpWF
    have hqWF' : ∀ z ∈ q, z.WellFormed := hqWF
    have hsweepWF : ∀ z ∈ sweepBig b r p, z.WellFormed := sweepBig_wellFormed hpWF'
    have hnegWF : ∀ z ∈ timesI64Big q (-2 * d), z.WellFormed :=
      timesI64Big_wellFormed hqWF' (-2 * d)
    have hinnerWF : ∀ z ∈ combineBig (sweepBig b r p) (timesI64Big q (-2 * d)), z.WellFormed :=
      combineBig_wellFormed hsweepWF hnegWF
    have hinnerVal : (combineBig (sweepBig b r p) (timesI64Big q (-2 * d))).map
        BigIntModel.value =
        Fir.combine (Fir.sweep b r p') (Fir.times (-2 * d) q') := by
      rw [combineBig_value hsweepWF hnegWF, sweepBig_value hpWF', hpval,
        timesI64Big_value, hqval]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [bigIntModel_value_mulI64, hsval]
    · have htailWF : ∀ z ∈ (combineBig (sweepBig b r p)
          (timesI64Big q (-2 * d))).tail, z.WellFormed := by
        intro z hz
        exact hinnerWF z (List.mem_of_mem_tail hz)
      rw [value_headD_zero, hinnerVal]
    · have htailWF : ∀ z ∈ (combineBig (sweepBig b r p)
          (timesI64Big q (-2 * d))).tail, z.WellFormed := by
        intro z hz
        exact hinnerWF z (List.mem_of_mem_tail hz)
      rw [foldl_absAdd_value _ BigIntModel.zero bigIntModel_wellFormed_zero htailWF]
      rw [map_tail_value, hinnerVal]
      simp [bigIntModel_value_zero]
    · trivial

private theorem foldl_absAdd_wellFormed (l : List BigIntModel) (acc : BigIntModel)
    (hacc : acc.WellFormed) (hl : ∀ x ∈ l, x.WellFormed) :
    (l.foldl (fun a v => addRustModel a (absRustModel v)) acc).WellFormed := by
  induction l generalizing acc with
  | nil => exact hacc
  | cons x xs ih =>
      have hx : x.WellFormed := hl x (by simp)
      have htail : ∀ y ∈ xs, y.WellFormed := fun y hy => hl y (by simp [hy])
      have hacc' : (addRustModel acc (absRustModel x)).WellFormed :=
        addRustModel_wellFormed hacc (absRustModel_wellFormed hx)
      exact ih _ hacc' htail

private theorem headD_wellFormed (l : List BigIntModel)
    (hl : ∀ x ∈ l, x.WellFormed) :
    (l.headD BigIntModel.zero).WellFormed := by
  cases l with
  | nil => simp [List.headD, bigIntModel_wellFormed_zero]
  | cons x xs => simp [List.headD, hl x (by simp)]

theorem preparePowerBig_preparePower
    {b r d : Int} {row : List ℤ} {lags : List BigIntModel} {energy : BigIntModel}
    {pp : BigPreparedPower}
    (hWF : ∀ x ∈ lags, x.WellFormed)
    (hlags : lags.map BigIntModel.value = Fir.lags row)
    (henergy : energy.value = Fir.energy0 row)
    (h : preparePowerBig b r d lags energy = some pp) :
    Fir.preparePower b r d row = some pp.toPreparedPower := by
  have hval := preparePowerBig_value (b := b) (r := r) (d := d) (lags := lags)
    (energy := energy) hWF
  rw [h] at hval
  simp only [Option.map_some] at hval
  rw [hlags, henergy, preparePowerFromLags_eq_preparePower] at hval
  exact hval.symm

theorem preparePowerBig_wellFormed
    {b r d : Int} {lags : List BigIntModel} {energy : BigIntModel}
    {pp : BigPreparedPower}
    (hWF : ∀ x ∈ lags, x.WellFormed) (henergy : energy.WellFormed)
    (h : preparePowerBig b r d lags energy = some pp) :
    pp.ds.WellFormed ∧ pp.first.WellFormed ∧
      pp.tailMass.WellFormed ∧ pp.energy.WellFormed := by
  unfold preparePowerBig at h
  split_ifs at h with hd
  have hbackWF := backwardBig_wellFormed (b := b) (r := r) (d := d) hWF
  rcases hback : backwardBig b r d lags with ⟨s, p, q⟩
  rw [hback] at hbackWF
  dsimp only at hbackWF
  obtain ⟨hsWF, hpWF, hqWF⟩ := hbackWF
  simp only [hback, Option.some.injEq] at h
  subst h
  have hsweepWF : ∀ z ∈ sweepBig b r p, z.WellFormed := sweepBig_wellFormed hpWF
  have hnegWF : ∀ z ∈ timesI64Big q (-2 * d), z.WellFormed :=
    timesI64Big_wellFormed hqWF (-2 * d)
  have hinnerWF : ∀ z ∈ combineBig (sweepBig b r p) (timesI64Big q (-2 * d)),
      z.WellFormed := combineBig_wellFormed hsweepWF hnegWF
  refine ⟨bigIntModel_wellFormed_mulI64 d hsWF, ?_, ?_, henergy⟩
  · exact headD_wellFormed _ hinnerWF
  · apply foldl_absAdd_wellFormed
    · exact bigIntModel_wellFormed_zero
    · intro z hz
      exact hinnerWF z (List.mem_of_mem_tail hz)

private theorem bool_eq_decide_of_iff (b : Bool) (P : Prop) [Decidable P]
    (h : b = true ↔ P) : b = decide P := by
  by_cases hp : P
  · have hb : b = true := h.mpr hp
    simp [hb, hp]
  · have hb : b ≠ true := fun hbt => hp (h.mp hbt)
    cases b with
    | false => simp [hp]
    | true => exact absurd rfl hb

theorem okBig_eq_preparedPower_ok (pp : BigPreparedPower)
    (goal tolerance den : BigIntModel)
    (hds : pp.ds.WellFormed) (hfirst : pp.first.WellFormed)
    (htail : pp.tailMass.WellFormed) (henergy : pp.energy.WellFormed)
    (hgoal : goal.WellFormed) (htol : tolerance.WellFormed) (hden : den.WellFormed) :
    okBig pp goal tolerance den =
      pp.toPreparedPower.ok goal.value tolerance.value den.value := by
  have hsubWF : (subRustModel pp.energy goal).WellFormed :=
    subRustModel_wellFormed henergy hgoal
  have hterm0WF : (pp.ds.mul (subRustModel pp.energy goal)).WellFormed :=
    bigIntModel_wellFormed_mul hds hsubWF
  have hterm0Val : (pp.ds.mul (subRustModel pp.energy goal)).value =
      pp.ds.value * (pp.energy.value - goal.value) := by
    rw [bigIntModel_value_mul, subRustModel_value henergy hgoal]
  have hfirstTotalWF :
      (addRustModel (pp.ds.mul (subRustModel pp.energy goal)) pp.first).WellFormed :=
    addRustModel_wellFormed hterm0WF hfirst
  have hfirstTotalVal :
      (addRustModel (pp.ds.mul (subRustModel pp.energy goal)) pp.first).value =
        pp.ds.value * (pp.energy.value - goal.value) + pp.first.value := by
    rw [addRustModel_value hterm0WF hfirst, hterm0Val]
  have habsWF : (absRustModel
      (addRustModel (pp.ds.mul (subRustModel pp.energy goal)) pp.first)).WellFormed :=
    absRustModel_wellFormed hfirstTotalWF
  have htailMassWF : (addRustModel (absRustModel
      (addRustModel (pp.ds.mul (subRustModel pp.energy goal)) pp.first))
      pp.tailMass).WellFormed :=
    addRustModel_wellFormed habsWF htail
  have htailMassVal : (addRustModel (absRustModel
      (addRustModel (pp.ds.mul (subRustModel pp.energy goal)) pp.first))
      pp.tailMass).value =
        |pp.ds.value * (pp.energy.value - goal.value) + pp.first.value| +
          pp.tailMass.value := by
    rw [addRustModel_value habsWF htail, absRustModel_value, hfirstTotalVal]
  have hlhsWF : (den.mul (addRustModel (absRustModel
      (addRustModel (pp.ds.mul (subRustModel pp.energy goal)) pp.first))
      pp.tailMass)).WellFormed :=
    bigIntModel_wellFormed_mul hden htailMassWF
  have hlhsVal : (den.mul (addRustModel (absRustModel
      (addRustModel (pp.ds.mul (subRustModel pp.energy goal)) pp.first))
      pp.tailMass)).value =
        den.value * (|pp.ds.value * (pp.energy.value - goal.value) + pp.first.value| +
          pp.tailMass.value) := by
    rw [bigIntModel_value_mul, htailMassVal]
  have hrhsWF : (tolerance.mul pp.ds).WellFormed :=
    bigIntModel_wellFormed_mul htol hds
  have hrhsVal : (tolerance.mul pp.ds).value = tolerance.value * pp.ds.value :=
    bigIntModel_value_mul tolerance pp.ds
  let Q : Prop := tolerance.value * pp.ds.value ≥
    den.value * (|pp.ds.value * (pp.energy.value - goal.value) + pp.first.value| +
      pp.tailMass.value)
  have hQdec : (leModel
      (den.mul (addRustModel (absRustModel
        (addRustModel (pp.ds.mul (subRustModel pp.energy goal)) pp.first))
        pp.tailMass))
      (tolerance.mul pp.ds) = true) ↔ Q := by
    rw [leModel_eq_true_iff hlhsWF hrhsWF, hlhsVal, hrhsVal]
  unfold okBig
  by_cases hpos : (isPositiveModel pp.ds && isPositiveModel den) = true
  · rw [if_pos hpos]
    have hdsBool : isPositiveModel pp.ds = true := by
      cases hb : isPositiveModel pp.ds <;> simp [hb] at hpos ⊢
    have hdenBool : isPositiveModel den = true := by
      cases hb : isPositiveModel den <;> simp [hb] at hpos ⊢
    have hdsPos : 0 < pp.ds.value := (isPositiveModel_eq_true_iff hds).mp hdsBool
    have hdenPos : 0 < den.value := (isPositiveModel_eq_true_iff hden).mp hdenBool
    have hleEq : leModel
        (den.mul (addRustModel (absRustModel
          (addRustModel (pp.ds.mul (subRustModel pp.energy goal)) pp.first))
          pp.tailMass))
        (tolerance.mul pp.ds) = decide Q :=
      bool_eq_decide_of_iff _ Q hQdec
    rw [hleEq]
    dsimp only [PreparedPower.ok, BigPreparedPower.toPreparedPower]
    have hPiffQ : (0 < pp.ds.value ∧ 0 < den.value ∧
        den.value * (|pp.ds.value * (pp.energy.value - goal.value) + pp.first.value| +
          pp.tailMass.value) ≤ tolerance.value * pp.ds.value) ↔ Q := by
      constructor
      · intro h
        exact h.2.2
      · intro h
        exact ⟨hdsPos, hdenPos, h⟩
    by_cases hq : Q
    · have hp : 0 < pp.ds.value ∧ 0 < den.value ∧
          den.value * (|pp.ds.value * (pp.energy.value - goal.value) + pp.first.value| +
            pp.tailMass.value) ≤ tolerance.value * pp.ds.value := hPiffQ.mpr hq
      simp [hq, hp]
    · have hp : ¬ (0 < pp.ds.value ∧ 0 < den.value ∧
          den.value * (|pp.ds.value * (pp.energy.value - goal.value) + pp.first.value| +
            pp.tailMass.value) ≤ tolerance.value * pp.ds.value) := fun h => hq (hPiffQ.mp h)
      simp [hq, hp]
  · rw [if_neg hpos]
    have hPfalse : ¬ (0 < pp.ds.value ∧ 0 < den.value ∧ Q) := by
      intro hcon
      have hdsBool : isPositiveModel pp.ds = true :=
        (isPositiveModel_eq_true_iff hds).mpr hcon.1
      have hdenBool : isPositiveModel den = true :=
        (isPositiveModel_eq_true_iff hden).mpr hcon.2.1
      have hboth : (isPositiveModel pp.ds && isPositiveModel den) = true := by
        simp [hdsBool, hdenBool]
      exact hpos hboth
    dsimp only [PreparedPower.ok, BigPreparedPower.toPreparedPower]
    exact (decide_eq_false hPfalse).symm

theorem preparePowerBig_ok_eq
    {b r d : Int} {lags : List BigIntModel}
    {energy goal tolerance den : BigIntModel} {pp : BigPreparedPower}
    (hWF : ∀ x ∈ lags, x.WellFormed) (henergy : energy.WellFormed)
    (hgoal : goal.WellFormed) (htol : tolerance.WellFormed) (hden : den.WellFormed)
    (h : preparePowerBig b r d lags energy = some pp) :
    okBig pp goal tolerance den =
      pp.toPreparedPower.ok goal.value tolerance.value den.value := by
  obtain ⟨hds, hfirst, htail, henergyPart⟩ :=
    preparePowerBig_wellFormed (energy := energy) hWF henergy h
  exact okBig_eq_preparedPower_ok pp goal tolerance den
    hds hfirst htail henergyPart hgoal htol hden

end Fir
