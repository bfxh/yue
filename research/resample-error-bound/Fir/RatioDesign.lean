module

public import Fir.RatioBuild
public import Fir.RatioF64Mode

set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false

/-!
`DesignSpec::design_verified` 的标准质量档位候选生成、去重排序与首个通过验收
档位的端到端声音性。

Rust 的 `candidates()` 按 `Draft → Standard → High → Ultra` 顺序对每个档位调用
`plan_quality`，跳过 `CoefficientsTooLarge`，按实际 `half_len` 保留首次出现的档位
并排序。合法比例域 `0 < u ≤ 2048`、`0 < down` 下默认/档位半长均在 `1..=128`，
系数表不会触发过大分支，且 `Draft/Standard/High/Ultra` 的半长序列单调不减，
因此去重后已经按 `half_len` 升序。本文件建模该候选列表与顺序扫描
`designVerifiedModel`，并证明成功候选是首个通过完整覆盖证书与 `checkSpecModel`
验收的档位、其 `half_len` 在标准档位中最小，最终把 `RatioF64Mode` 的 binary64
频带端到端频响界接到 `design_verified` 的成功返回上。
-/

@[expose] public section

noncomputable section

namespace Fir

/-- Lean mirror of Rust `ResampleQuality`. -/
inductive QualityModel where
  | draft
  | standard
  | high
  | ultra
  deriving DecidableEq, Repr, Inhabited

/-- Rust `ResampleQuality::ALL` order. -/
def qualityOrder : List QualityModel :=
  [.draft, .standard, .high, .ultra]

/-- `quality_half`: `Draft` halves the base (at least one), `Standard` keeps
    it, `High`/`Ultra` double/quadruple it and cap at `MAX_HALF_LEN = 128`. -/
def qualityHalfModel (base : Nat) : QualityModel → Nat
  | .draft => max (base / 2) 1
  | .standard => base
  | .high => min 128 (2 * base)
  | .ultra => min 128 (4 * base)

/-- `default_half(up, down) = min(128, 16 * max(1, ceil(down/up)))`.
    Since `down > 0` and `up > 0`, `ceil(down/up)` already equals
    `max(1, ceil(down/up))`, and `(down + up - 1) / up` is exact integer
    division ceiling. -/
def defaultHalfModel (u d : Nat) : Nat :=
  min 128 (16 * ((d + u - 1) / u))

/-- Model of `Resampler::plan_quality`'s half-length result: validate the
    default half first (as `validate_default_plan` does), then validate the
    quality-scaled half and return it. -/
def planQualityHalfModel (u d : Nat) (q : QualityModel) : Option Nat :=
  let base := defaultHalfModel u d
  match validateCountModel u base with
  | none => none
  | some _ =>
      let half := qualityHalfModel base q
      match validateCountModel u half with
      | none => none
      | some _ => some half

private theorem defaultHalfModel_pos {u d : Nat} (hu : 0 < u) (hd : 0 < d) :
    1 ≤ defaultHalfModel u d := by
  unfold defaultHalfModel
  have hq : 1 ≤ (d + u - 1) / u := by
    rw [Nat.le_div_iff_mul_le hu]
    omega
  have hmul : 16 ≤ 16 * ((d + u - 1) / u) := by
    have := Nat.mul_le_mul_left 16 hq
    simpa using this
  exact le_min (by omega) (by omega)

private theorem defaultHalfModel_le_max (u d : Nat) :
    defaultHalfModel u d ≤ 128 := by
  unfold defaultHalfModel
  exact min_le_left _ _

private theorem qualityHalfModel_pos {base : Nat} (hbase : 1 ≤ base)
    (q : QualityModel) : 1 ≤ qualityHalfModel base q := by
  cases q with
  | draft => exact le_max_right _ _
  | standard => exact hbase
  | high => exact le_min (by omega) (by omega)
  | ultra => exact le_min (by omega) (by omega)

private theorem qualityHalfModel_le_max {base : Nat} (hbase : base ≤ 128)
    (q : QualityModel) : qualityHalfModel base q ≤ 128 := by
  cases q with
  | draft =>
      unfold qualityHalfModel
      exact max_le (le_trans (Nat.div_le_self base 2) hbase) (by omega)
  | standard => exact hbase
  | high => simp [qualityHalfModel]
  | ultra => simp [qualityHalfModel]

/-- The quality half lengths are nondecreasing in `Draft → Standard → High →
    Ultra` order whenever `1 ≤ base ≤ 128`. -/
theorem qualityHalfModel_order {base : Nat} (hpos : 1 ≤ base) (hmax : base ≤ 128) :
    qualityHalfModel base .draft ≤ qualityHalfModel base .standard ∧
    qualityHalfModel base .standard ≤ qualityHalfModel base .high ∧
    qualityHalfModel base .high ≤ qualityHalfModel base .ultra := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [qualityHalfModel]
    exact max_le (Nat.div_le_self base 2) hpos
  · simp only [qualityHalfModel]
    exact le_min hmax (by omega)
  · simp only [qualityHalfModel]
    exact min_le_min_left 128 (by omega)

/-- Under the legal ratio domain `0 < u ≤ 2048`, `0 < down`, every standard
    quality plan succeeds and returns the deterministic quality-scaled half. -/
theorem planQualityHalfModel_eq_some {u d : Nat} {q : QualityModel}
    (hu0 : 0 < u) (huMax : u ≤ 2048) (hd0 : 0 < d) :
    planQualityHalfModel u d q =
      some (qualityHalfModel (defaultHalfModel u d) q) := by
  unfold planQualityHalfModel
  have hbasePos := defaultHalfModel_pos hu0 hd0
  have hbaseMax := defaultHalfModel_le_max u d
  have hbaseVal :
      validateCountModel u (defaultHalfModel u d) =
        some (coeffCountModel u (defaultHalfModel u d)) :=
    (validateCountModel_eq_some_iff u (defaultHalfModel u d)).mpr
      (coeffCountModel_le_maxCoefficients huMax hbaseMax)
  have hqMax := qualityHalfModel_le_max hbaseMax q
  have hqVal :
      validateCountModel u (qualityHalfModel (defaultHalfModel u d) q) =
        some (coeffCountModel u (qualityHalfModel (defaultHalfModel u d) q)) :=
    (validateCountModel_eq_some_iff u
      (qualityHalfModel (defaultHalfModel u d) q)).mpr
      (coeffCountModel_le_maxCoefficients huMax hqMax)
  simp only [hbaseVal, hqVal]

/-- Insert a candidate `(half q, q)` only when no existing candidate has the
    same `half`, mirroring the `candidates.iter().any(|&(h, _)| h == half)` guard. -/
def candidateInsert (base : Nat) (acc : List (Nat × QualityModel))
    (q : QualityModel) : List (Nat × QualityModel) :=
  let K := qualityHalfModel base q
  if acc.any (fun x => decide (x.1 = K)) then acc else acc ++ [(K, q)]

/-- Candidate list before Rust's sort: all four qualities de-duplicated by
    actual `half_len`, keeping the lower (earlier) quality on ties. -/
def qualityCandidatesModel (u d : Nat) : List (Nat × QualityModel) :=
  let base := defaultHalfModel u d
  let a1 := candidateInsert base [] .draft
  let a2 := candidateInsert base a1 .standard
  let a3 := candidateInsert base a2 .high
  candidateInsert base a3 .ultra

/-- Sortedness predicate for candidate lists: `half_len` is nondecreasing. -/
def SortedByFirst : List (Nat × QualityModel) → Prop
  | [] => True
  | [_] => True
  | x :: y :: rest => x.1 ≤ y.1 ∧ SortedByFirst (y :: rest)

private theorem sortedByFirst_tail {a : Nat × QualityModel}
    {rest : List (Nat × QualityModel)} (hs : SortedByFirst (a :: rest)) :
    SortedByFirst rest := by
  cases rest with
  | nil => trivial
  | cons b r => exact hs.2

/-- The head of a sorted candidate list has `half_len` no larger than any
    member of the list. -/
private theorem sortedByFirst_cons_le :
    ∀ {a : Nat × QualityModel} {rest : List (Nat × QualityModel)}
      {y : Nat × QualityModel},
      SortedByFirst (a :: rest) → y ∈ a :: rest → a.1 ≤ y.1
  | a, [], y, _, hy => by
      simp only [List.mem_singleton] at hy
      subst hy
      exact le_rfl
  | a, b :: rest, y, hs, hy => by
      cases hy with
      | head => exact le_rfl
      | tail _ hyTail =>
          cases hyTail with
          | head => exact hs.1
          | tail _ hyRest =>
              exact le_trans hs.1
                (sortedByFirst_cons_le (a := b) (rest := rest) hs.2
                  (List.mem_cons_of_mem b hyRest))

private theorem sortedByFirst_append_last :
    ∀ (acc : List (Nat × QualityModel)) (x : Nat × QualityModel),
      SortedByFirst acc → (∀ y ∈ acc, y.1 ≤ x.1) →
      SortedByFirst (acc ++ [x])
  | [], x, _, _ => trivial
  | [a], x, _, hle => by
      have h : a.1 ≤ x.1 := hle a (by simp)
      change SortedByFirst [a, x]
      exact ⟨h, trivial⟩
  | a :: b :: rest, x, hs, hle => by
      change SortedByFirst (a :: ((b :: rest) ++ [x]))
      refine ⟨hs.1, ?_⟩
      apply sortedByFirst_append_last (b :: rest) x hs.2
      intro y hy
      exact hle y (List.mem_cons_of_mem a hy)

private theorem candidateInsert_mem_mono {base : Nat}
    {acc : List (Nat × QualityModel)} {q : QualityModel}
    {x : Nat × QualityModel} (hx : x ∈ acc) :
    x ∈ candidateInsert base acc q := by
  unfold candidateInsert
  dsimp only
  by_cases h : acc.any (fun y => decide (y.1 = qualityHalfModel base q)) = true
  · simp only [h, ↓reduceIte]
    exact hx
  · have hf : acc.any (fun y => decide (y.1 = qualityHalfModel base q)) = false := by
      cases hb : acc.any (fun y => decide (y.1 = qualityHalfModel base q)) <;> simp_all
    simp only [hf, Bool.false_eq_true, ↓reduceIte, List.mem_append]
    exact Or.inl hx

private theorem candidateInsert_mem_cases {base : Nat}
    {acc : List (Nat × QualityModel)} {q : QualityModel}
    {x : Nat × QualityModel} (hx : x ∈ candidateInsert base acc q) :
    x ∈ acc ∨ (x.1 = qualityHalfModel base q ∧ x.2 = q) := by
  unfold candidateInsert at hx
  dsimp only at hx
  by_cases h : acc.any (fun y => decide (y.1 = qualityHalfModel base q)) = true
  · simp only [h, ↓reduceIte] at hx
    exact Or.inl hx
  · have hf : acc.any (fun y => decide (y.1 = qualityHalfModel base q)) = false := by
      cases hb : acc.any (fun y => decide (y.1 = qualityHalfModel base q)) <;> simp_all
    simp only [hf, Bool.false_eq_true, ↓reduceIte, List.mem_append,
      List.mem_singleton] at hx
    rcases hx with hx | hx
    · exact Or.inl hx
    · rcases x with ⟨K, q'⟩
      simp only [Prod.mk.injEq] at hx
      rcases hx with ⟨hK, hq⟩
      subst hK
      subst hq
      exact Or.inr ⟨rfl, rfl⟩

private theorem candidateInsert_witness (base : Nat)
    (acc : List (Nat × QualityModel)) (q : QualityModel) :
    ∃ x ∈ candidateInsert base acc q, x.1 = qualityHalfModel base q := by
  unfold candidateInsert
  dsimp only
  by_cases h : acc.any (fun y => decide (y.1 = qualityHalfModel base q)) = true
  · obtain ⟨x, hx, hdec⟩ := List.any_eq_true.mp h
    simp only [decide_eq_true_eq] at hdec
    refine ⟨x, ?_, hdec⟩
    simp only [h, ↓reduceIte]
    exact hx
  · have hf : acc.any (fun y => decide (y.1 = qualityHalfModel base q)) = false := by
      cases hb : acc.any (fun y => decide (y.1 = qualityHalfModel base q)) <;> simp_all
    refine ⟨(qualityHalfModel base q, q), ?_, rfl⟩
    simp only [hf, Bool.false_eq_true, ↓reduceIte, List.mem_append]
    exact Or.inr (by simp)

private theorem candidateInsert_sorted_bound {base : Nat}
    {acc : List (Nat × QualityModel)} {q : QualityModel}
    (hs : SortedByFirst acc)
    (hb : ∀ x ∈ acc, x.1 ≤ qualityHalfModel base q) :
    SortedByFirst (candidateInsert base acc q) ∧
    ∀ x ∈ candidateInsert base acc q, x.1 ≤ qualityHalfModel base q := by
  unfold candidateInsert
  dsimp only
  by_cases h : acc.any (fun y => decide (y.1 = qualityHalfModel base q)) = true
  · simp only [h, ↓reduceIte]
    exact ⟨hs, hb⟩
  · have hf : acc.any (fun y => decide (y.1 = qualityHalfModel base q)) = false := by
      cases hb' : acc.any (fun y => decide (y.1 = qualityHalfModel base q)) <;> simp_all
    simp only [hf, Bool.false_eq_true, ↓reduceIte]
    constructor
    · apply sortedByFirst_append_last acc
      · exact hs
      · intro y hy
        exact hb y hy
    · intro x hx
      rw [List.mem_append] at hx
      rcases hx with hx | hx
      · exact hb x hx
      · simp only [List.mem_singleton] at hx
        subst hx
        exact le_rfl

/-- The de-duplicated standard candidates have nondecreasing `half_len`. -/
theorem qualityCandidatesModel_sorted {u d : Nat}
    (hu0 : 0 < u) (hd0 : 0 < d) :
    SortedByFirst (qualityCandidatesModel u d) := by
  unfold qualityCandidatesModel
  dsimp only
  let base := defaultHalfModel u d
  have hbasePos : 1 ≤ base := defaultHalfModel_pos hu0 hd0
  have hbaseMax : base ≤ 128 := defaultHalfModel_le_max u d
  obtain ⟨hDS, hSH, hHU⟩ := qualityHalfModel_order hbasePos hbaseMax
  have h0 : SortedByFirst ([] : List (Nat × QualityModel)) := trivial
  have b0 : ∀ x ∈ ([] : List (Nat × QualityModel)),
      x.1 ≤ qualityHalfModel base .draft := by simp
  have s1 := candidateInsert_sorted_bound (base := base) (acc := []) (q := .draft) h0 b0
  have b1 : ∀ x ∈ candidateInsert base [] .draft,
      x.1 ≤ qualityHalfModel base .standard := by
    intro x hx
    exact le_trans (s1.2 x hx) hDS
  have s2 := candidateInsert_sorted_bound (base := base)
    (acc := candidateInsert base [] .draft) (q := .standard) s1.1 b1
  have b2 : ∀ x ∈ candidateInsert base (candidateInsert base [] .draft) .standard,
      x.1 ≤ qualityHalfModel base .high := by
    intro x hx
    exact le_trans (s2.2 x hx) hSH
  have s3 := candidateInsert_sorted_bound (base := base)
    (acc := candidateInsert base (candidateInsert base [] .draft) .standard)
    (q := .high) s2.1 b2
  have b3 : ∀ x ∈ candidateInsert base
      (candidateInsert base (candidateInsert base [] .draft) .standard) .high,
      x.1 ≤ qualityHalfModel base .ultra := by
    intro x hx
    exact le_trans (s3.2 x hx) hHU
  have s4 := candidateInsert_sorted_bound (base := base)
    (acc := candidateInsert base
      (candidateInsert base (candidateInsert base [] .draft) .standard) .high)
    (q := .ultra) s3.1 b3
  exact s4.1

/-- Every candidate in the model list comes from one of the four qualities and
    carries that quality's exact half length. -/
theorem qualityCandidatesModel_mem_spec {u d : Nat} {x : Nat × QualityModel}
    (hx : x ∈ qualityCandidatesModel u d) :
    (x.2 = .draft ∨ x.2 = .standard ∨ x.2 = .high ∨ x.2 = .ultra) ∧
    x.1 = qualityHalfModel (defaultHalfModel u d) x.2 := by
  unfold qualityCandidatesModel at hx
  dsimp only at hx
  rcases candidateInsert_mem_cases hx with hx | h4
  · rcases candidateInsert_mem_cases hx with hx | h3
    · rcases candidateInsert_mem_cases hx with hx | h2
      · rcases candidateInsert_mem_cases hx with hx | h1
        · simp at hx
        · rcases h1 with ⟨hK, hq⟩
          rw [hq]
          exact ⟨Or.inl rfl, hK⟩
      · rcases h2 with ⟨hK, hq⟩
        rw [hq]
        exact ⟨Or.inr (Or.inl rfl), hK⟩
    · rcases h3 with ⟨hK, hq⟩
      rw [hq]
      exact ⟨Or.inr (Or.inr (Or.inl rfl)), hK⟩
  · rcases h4 with ⟨hK, hq⟩
    rw [hq]
    exact ⟨Or.inr (Or.inr (Or.inr rfl)), hK⟩

/-- Every standard quality has a modelled candidate carrying its exact half
    length (duplicates on ties are represented by the lower quality). -/
theorem qualityCandidatesModel_covers (u d : Nat) (q : QualityModel) :
    ∃ x ∈ qualityCandidatesModel u d,
      x.1 = qualityHalfModel (defaultHalfModel u d) q := by
  let base := defaultHalfModel u d
  unfold qualityCandidatesModel
  dsimp only
  cases q with
  | draft =>
      obtain ⟨x, hx, hK⟩ := candidateInsert_witness base [] .draft
      have hx2 := candidateInsert_mem_mono (base := base) (acc := candidateInsert base [] .draft)
        (q := .standard) hx
      have hx3 := candidateInsert_mem_mono (base := base)
        (acc := candidateInsert base (candidateInsert base [] .draft) .standard)
        (q := .high) hx2
      have hx4 := candidateInsert_mem_mono (base := base)
        (acc := candidateInsert base
          (candidateInsert base (candidateInsert base [] .draft) .standard) .high)
        (q := .ultra) hx3
      exact ⟨x, hx4, hK⟩
  | standard =>
      obtain ⟨x, hx, hK⟩ :=
        candidateInsert_witness base (candidateInsert base [] .draft) .standard
      have hx3 := candidateInsert_mem_mono (base := base)
        (acc := candidateInsert base (candidateInsert base [] .draft) .standard)
        (q := .high) hx
      have hx4 := candidateInsert_mem_mono (base := base)
        (acc := candidateInsert base
          (candidateInsert base (candidateInsert base [] .draft) .standard) .high)
        (q := .ultra) hx3
      exact ⟨x, hx4, hK⟩
  | high =>
      obtain ⟨x, hx, hK⟩ := candidateInsert_witness base
        (candidateInsert base (candidateInsert base [] .draft) .standard) .high
      have hx4 := candidateInsert_mem_mono (base := base)
        (acc := candidateInsert base
          (candidateInsert base (candidateInsert base [] .draft) .standard) .high)
        (q := .ultra) hx
      exact ⟨x, hx4, hK⟩
  | ultra =>
      exact candidateInsert_witness base
        (candidateInsert base
          (candidateInsert base (candidateInsert base [] .draft) .standard) .high) .ultra

/-- Every modelled candidate half length lies in `1..=128`. -/
theorem qualityCandidatesModel_bounds {u d : Nat} {x : Nat × QualityModel}
    (hu0 : 0 < u) (hd0 : 0 < d) (hx : x ∈ qualityCandidatesModel u d) :
    1 ≤ x.1 ∧ x.1 ≤ 128 := by
  obtain ⟨_, hK⟩ := qualityCandidatesModel_mem_spec hx
  have hpos := defaultHalfModel_pos hu0 hd0
  have hmax := defaultHalfModel_le_max u d
  rw [hK]
  exact ⟨qualityHalfModel_pos hpos x.2, qualityHalfModel_le_max hmax x.2⟩

/-- First-accepting scan over a candidate list. -/
def searchFirstAccept (P : Nat → Prop) [DecidablePred P] :
    List (Nat × QualityModel) → Option (Nat × QualityModel)
  | [] => none
  | x :: rest => if P x.1 then some x else searchFirstAccept P rest

private theorem searchFirstAccept_some_mem {P : Nat → Prop} [DecidablePred P] :
    ∀ {l : List (Nat × QualityModel)} {x : Nat × QualityModel},
      searchFirstAccept P l = some x → x ∈ l ∧ P x.1
  | [], x, h => by
      simp [searchFirstAccept] at h
  | a :: rest, x, h => by
      unfold searchFirstAccept at h
      by_cases hp : P a.1
      · simp only [hp, ↓reduceIte, Option.some.injEq] at h
        subst h
        exact ⟨by simp, hp⟩
      · simp only [hp, ↓reduceIte] at h
        obtain ⟨hx, hpx⟩ := searchFirstAccept_some_mem h
        exact ⟨List.mem_cons_of_mem a hx, hpx⟩

/-- `none` from the first-accepting scan means every candidate fails the
    acceptance predicate. -/
theorem searchFirstAccept_none_iff {P : Nat → Prop} [DecidablePred P]
    (l : List (Nat × QualityModel)) :
    searchFirstAccept P l = none ↔ ∀ x ∈ l, ¬ P x.1 := by
  induction l with
  | nil => simp [searchFirstAccept]
  | cons a rest ih =>
      unfold searchFirstAccept
      by_cases hp : P a.1
      · simp only [hp, ↓reduceIte]
        constructor
        · intro h
          cases h
        · intro hall
          exact absurd hp (hall a (by simp))
      · simp only [hp, ↓reduceIte, ih]
        constructor
        · intro hall x hx
          simp only [List.mem_cons] at hx
          rcases hx with hxa | hxrest
          · cases hxa
            exact hp
          · exact hall x hxrest
        · intro hall x hx
          exact hall x (List.mem_cons_of_mem a hx)

/-- A successful first-accepting scan returns an accepted candidate whose half
    length is no larger than any accepted candidate in the sorted list. -/
theorem searchFirstAccept_some_min {P : Nat → Prop} [DecidablePred P]
    {l : List (Nat × QualityModel)} {x : Nat × QualityModel}
    (hs : SortedByFirst l) (h : searchFirstAccept P l = some x) :
    x ∈ l ∧ P x.1 ∧ ∀ y ∈ l, P y.1 → x.1 ≤ y.1 := by
  induction l with
  | nil => simp [searchFirstAccept] at h
  | cons a rest ih =>
      unfold searchFirstAccept at h
      by_cases hp : P a.1
      · simp only [hp, ↓reduceIte, Option.some.injEq] at h
        subst h
        refine ⟨by simp, hp, ?_⟩
        intro y hy hyP
        exact sortedByFirst_cons_le hs hy
      · simp only [hp, ↓reduceIte] at h
        obtain ⟨hxrest, hpx, hmin⟩ := ih (sortedByFirst_tail hs) h
        refine ⟨List.mem_cons_of_mem a hxrest, hpx, ?_⟩
        intro y hy hyP
        simp only [List.mem_cons] at hy
        rcases hy with hya | hyTail
        · cases hya
          exact False.elim (hp hyP)
        · exact hmin y hyTail hyP

/-- Lean model of the accepted branch of `Resampler::verify_spec` on a standard
    quality candidate: the covering-mode full driver returns `(n, stopN, res)`
    and the generated `ContinuousCertificate` passes all `checkSpecModel`
    fields. -/
def DesignVerifiedAcceptModel
    (u down : Nat) (spec : DesignSpecModel)
    (rowsOf : Nat → List (List ℤ)) (grid : Nat) (K : Nat) : Prop :=
  ∃ n stopN : Nat, ∃ res : CoreResult,
    certifyWithModeCertificate .requestCovering u K
      spec.passbandCycles.scaled f64BandDen spec.f64StopBand (rowsOf K) grid =
      some (n, stopN, res) ∧
    (checkSpecModel (certificateOfCore u down K n stopN (rowsOf K) res) spec).allOk = true

/-- Lean model of `DesignSpec::design_verified`: generate the de-duplicated
    standard candidate list, then scan in order and stop at the first accepted
    candidate. -/
def designVerifiedModel (u down : Nat) (spec : DesignSpecModel)
    (rowsOf : Nat → List (List ℤ)) (grid : Nat) :
    Option (Nat × QualityModel) :=
  @searchFirstAccept (fun K => DesignVerifiedAcceptModel u down spec rowsOf grid K)
    (fun _ => Classical.propDecidable _)
    (qualityCandidatesModel u down)

/-- Success of `designVerifiedModel` exposes an accepted covering certificate
    witness. -/
theorem designVerifiedModel_some_accept
    {u down : Nat} {spec : DesignSpecModel}
    {rowsOf : Nat → List (List ℤ)} {grid K : Nat} {q : QualityModel}
    (hres : designVerifiedModel u down spec rowsOf grid = some (K, q)) :
    DesignVerifiedAcceptModel u down spec rowsOf grid K := by
  unfold designVerifiedModel at hres
  exact (@searchFirstAccept_some_mem
    (fun K => DesignVerifiedAcceptModel u down spec rowsOf grid K)
    (fun _ => Classical.propDecidable _) _ _ hres).2

/-- Success of `designVerifiedModel` yields an accepted candidate whose half
    length is minimal among all accepted standard qualities (on ties the lower
    quality is kept). -/
theorem designVerifiedModel_some_min
    {u down : Nat} {spec : DesignSpecModel}
    {rowsOf : Nat → List (List ℤ)} {grid K : Nat} {q : QualityModel}
    (hu0 : 0 < u) (hd0 : 0 < down)
    (hres : designVerifiedModel u down spec rowsOf grid = some (K, q)) :
    DesignVerifiedAcceptModel u down spec rowsOf grid K ∧
    (∃ x ∈ qualityCandidatesModel u down, x.1 = K ∧ x.2 = q) ∧
    ∀ q' : QualityModel,
      DesignVerifiedAcceptModel u down spec rowsOf grid
        (qualityHalfModel (defaultHalfModel u down) q') →
        K ≤ qualityHalfModel (defaultHalfModel u down) q' := by
  unfold designVerifiedModel at hres
  have hs := qualityCandidatesModel_sorted hu0 hd0
  obtain ⟨hmem, hacc, hmin⟩ :=
    @searchFirstAccept_some_min
      (fun K => DesignVerifiedAcceptModel u down spec rowsOf grid K)
      (fun _ => Classical.propDecidable _) _ _ hs hres
  refine ⟨hacc, ?_, ?_⟩
  · exact ⟨(K, q), hmem, rfl, rfl⟩
  · intro q' hq'
    obtain ⟨x, hx, hKx⟩ := qualityCandidatesModel_covers u down q'
    have hxAcc : DesignVerifiedAcceptModel u down spec rowsOf grid x.1 := by
      rw [hKx]
      exact hq'
    have hle := hmin x hx hxAcc
    rw [hKx] at hle
    exact hle

/-- `none` from `designVerifiedModel` means no standard quality half length is
    accepted by the covering certificate check. -/
theorem designVerifiedModel_none_iff
    {u down : Nat} {spec : DesignSpecModel}
    {rowsOf : Nat → List (List ℤ)} {grid : Nat}
    (_hu0 : 0 < u) (_hd0 : 0 < down) :
    designVerifiedModel u down spec rowsOf grid = none ↔
      ∀ q : QualityModel,
        ¬ DesignVerifiedAcceptModel u down spec rowsOf grid
          (qualityHalfModel (defaultHalfModel u down) q) := by
  unfold designVerifiedModel
  rw [@searchFirstAccept_none_iff
    (fun K => DesignVerifiedAcceptModel u down spec rowsOf grid K)
    (fun _ => Classical.propDecidable _)
    (qualityCandidatesModel u down)]
  constructor
  · intro hall q hq
    obtain ⟨x, hx, hKx⟩ := qualityCandidatesModel_covers u down q
    exact hall x hx (by rw [hKx]; exact hq)
  · intro hq x hx hxAcc
    obtain ⟨_, hKx⟩ := qualityCandidatesModel_mem_spec hx
    exact hq x.2 (by rw [← hKx]; exact hxAcc)

/-- `designVerifiedModel` returns `some` exactly when at least one standard
    quality half length passes the covering certificate acceptance predicate. -/
theorem designVerifiedModel_some_iff_exists
    {u down : Nat} {spec : DesignSpecModel}
    {rowsOf : Nat → List (List ℤ)} {grid : Nat}
    (hu0 : 0 < u) (hd0 : 0 < down) :
    (∃ K q, designVerifiedModel u down spec rowsOf grid = some (K, q)) ↔
      ∃ q : QualityModel,
        DesignVerifiedAcceptModel u down spec rowsOf grid
          (qualityHalfModel (defaultHalfModel u down) q) := by
  constructor
  · intro h
    rcases h with ⟨K, q, hKq⟩
    refine ⟨q, ?_⟩
    have hacc := designVerifiedModel_some_accept hKq
    obtain ⟨_, hmem, _⟩ := designVerifiedModel_some_min hu0 hd0 hKq
    rcases hmem with ⟨x, hx, hxK, hxq⟩
    have hxpair : x = (K, q) := Prod.ext hxK hxq
    rw [hxpair] at hx
    have hspec := qualityCandidatesModel_mem_spec hx
    have hKq : K = qualityHalfModel (defaultHalfModel u down) q := by
      simpa using hspec.2
    rw [← hKq]
    exact hacc
  · intro h
    cases hres : designVerifiedModel u down spec rowsOf grid with
    | some x =>
        rcases x with ⟨K, q⟩
        exact ⟨K, q, rfl⟩
    | none =>
        exfalso
        rcases h with ⟨q, hq⟩
        exact (designVerifiedModel_none_iff hu0 hd0).mp hres q hq

/-- Every half length returned by `designVerifiedModel` lies in `1..=128`. -/
theorem designVerifiedModel_some_range
    {u down : Nat} {spec : DesignSpecModel}
    {rowsOf : Nat → List (List ℤ)} {grid K : Nat} {q : QualityModel}
    (hu0 : 0 < u) (hd0 : 0 < down)
    (hres : designVerifiedModel u down spec rowsOf grid = some (K, q)) :
    1 ≤ K ∧ K ≤ 128 := by
  unfold designVerifiedModel at hres
  have hmem := (@searchFirstAccept_some_mem
    (fun K => DesignVerifiedAcceptModel u down spec rowsOf grid K)
    (fun _ => Classical.propDecidable _) _ _ hres).1
  exact qualityCandidatesModel_bounds hu0 hd0 hmem

/-- A successful covering-mode full driver on a legal `DesignSpecModel` binary64
    band produces a stop bin that fits the certificate's `u32` field. -/
theorem designVerifiedAcceptModel_stopN_le
    {u K n stopN : Nat} {spec : DesignSpecModel}
    {rowsOf : Nat → List (List ℤ)} {grid : Nat} {res : CoreResult}
    (hbands : spec.F64BandValid)
    (hfull : certifyWithModeCertificate .requestCovering u K
      spec.passbandCycles.scaled f64BandDen spec.f64StopBand (rowsOf K) grid =
      some (n, stopN, res)) :
    stopN ≤ 2 ^ 32 - 1 := by
  obtain ⟨hq, r, d, hpick, hnone, hsome⟩ :=
    certifyWithModeCertificate_requestCovering_facts hfull
  cases hsr : spec.stopband with
  | none =>
      have hsb : spec.f64StopBand = none := by
        simp [DesignSpecModel.f64StopBand, hsr]
      rcases hnone hsb with ⟨hstopZero, _⟩
      omega
  | some req =>
      have hsb : spec.f64StopBand = some (req.cycles.scaled, f64BandDen) := by
        simp [DesignSpecModel.f64StopBand, hsr, F64Bits.bandPair]
      rcases hsome req.cycles.scaled f64BandDen hsb with
        ⟨stopR, stopD, hqStop, hpickStop, hresOpt⟩
      have hv : validBand req.cycles.scaled f64BandDen :=
        bandPair_valid (hbands.2 req hsr)
      have hqInfo := (quantizeStopFloor_eq_some_iff hv).mp hqStop
      have hlt : stopN < bandHalfNat := hqInfo.2.2
      dsimp [bandHalfNat] at hlt
      omega

/-- End-to-end soundness of `DesignSpec::design_verified`'s Lean model: a
    successful standard-candidate search yields a full covering driver result
    and certificate whose five checks imply the real passband/stopband response
    bounds for the binary64 `DesignSpecModel`. -/
theorem designVerifiedModel_sound
    {u down : Nat} {spec : DesignSpecModel}
    {rowsOf : Nat → List (List ℤ)} {grid K : Nat} {q : QualityModel}
    (hu0 : 0 < u) (hrows : (rowsOf K).length = u)
    (hbands : spec.F64BandValid) (hspec : spec.WellFormed)
    (hres : designVerifiedModel u down spec rowsOf grid = some (K, q)) :
    ∃ n stopN : Nat, ∃ res : CoreResult,
      certifyWithModeCertificate .requestCovering u K
        spec.passbandCycles.scaled f64BandDen spec.f64StopBand (rowsOf K) grid =
        some (n, stopN, res) ∧
      (checkSpecModel (certificateOfCore u down K n stopN (rowsOf K) res) spec).allOk = true ∧
      (∀ p < u, ∀ ω : ℝ,
        |ω| ≤ 2 * Real.pi * spec.passbandCycles.valueReal →
        |‖H K (frac u p) (coeff (rowAt (rowsOf K) p)) ω‖ - 1| ≤
            spec.maxPassbandRipple.valueReal ∧
        (match spec.maxPassbandComplexError with
         | none => True
         | some limit =>
             ‖H K (frac u p) (coeff (rowAt (rowsOf K) p)) ω - 1‖ ≤ limit.valueReal)) ∧
      (∀ req, spec.stopband = some req → ∀ q', res.stopQ = some q' →
        ∀ p < u, ∀ ω : ℝ,
          2 * Real.pi * req.cycles.valueReal ≤ |ω| → |ω| ≤ Real.pi →
          ‖H K (frac u p) (coeff (rowAt (rowsOf K) p)) ω‖ ≤ req.maxGain.valueReal) := by
  obtain ⟨n, stopN, res, hfull, hcheck⟩ := designVerifiedModel_some_accept hres
  have hstopN := designVerifiedAcceptModel_stopN_le hbands hfull
  have hbounds := certificateOfDesignSpec_f64_requestCovering_sound
    (u := u) (down := down) (K := K) (spec := spec)
    (rows := rowsOf K) (grid := grid) (n := n) (stopN := stopN) (res := res)
    hu0 hrows hbands hstopN hfull hspec hcheck
  exact ⟨n, stopN, res, hfull, hcheck, hbounds⟩

end Fir
