module

public import Fir.Certificate

@[expose] public section

noncomputable section
open Real Finset
namespace Fir

/-- Rust `cert.rs::BAND_SCALE`. -/
def bandScaleNat : ℕ := 4096

/-- One iteration of Rust `best_ratio_above`: consider denominator `d` and try
    `r = ceil(num*d/den)` (clamped to at least 1), ignoring invalid candidates,
    replacing the current best exactly when `r/d` is strictly closer above
    `num/den`. -/
def considerRatio (num den d : ℕ) (best : Option (ℕ × ℕ)) : Option (ℕ × ℕ) :=
  let r0 := (num * d + (den - 1)) / den
  let r := if r0 = 0 then 1 else r0
  if r ≥ d then best
  else if num * d > den * r then best
  else
    match best with
    | none => some (r, d)
    | some (br, bd) =>
        if r * bd < br * d then some (r, d) else best

/-- The finite scan `for d in 2..=maxDen` of Rust `best_ratio_above`. -/
def bestRatioAbove (num den maxDen : ℕ) : Option (ℕ × ℕ) :=
  if den = 0 ∨ num ≥ den then none
  else
    (List.range (maxDen - 1)).map (fun k => k + 2) |>.foldl
      (fun best d => considerRatio num den d best) none

private theorem bestRatioAbove_some_bounds {num den maxDen r d : ℕ}
    (h : bestRatioAbove num den maxDen = some (r, d)) :
    0 < den ∧ num < den := by
  unfold bestRatioAbove at h
  by_cases hbad : den = 0 ∨ num ≥ den
  · rw [if_pos hbad] at h
    cases h
  · omega

private theorem ceil_mul_ge (a b : ℕ) (hb : 0 < b) :
    a ≤ b * ((a + (b - 1)) / b) := by
  have hdm := Nat.div_add_mod (a + (b - 1)) b
  have hmod := Nat.mod_lt (a + (b - 1)) hb
  have hlt : a + (b - 1) < b * ((a + (b - 1)) / b) + b := by
    calc
      a + (b - 1) = b * ((a + (b - 1)) / b) + (a + (b - 1)) % b := hdm.symm
      _ < b * ((a + (b - 1)) / b) + b := Nat.add_lt_add_left hmod _
  omega

private theorem considerRatio_mem_sound {num den maxDen d : ℕ}
    {best : Option (ℕ × ℕ)} {r' d' : ℕ}
    (hden : 0 < den) (hnum0 : 0 < num) (hnum : num < den)
    (hd2 : 2 ≤ d) (hdmax : d ≤ maxDen)
    (hbest : ∀ r dd, best = some (r, dd) →
      2 ≤ dd ∧ dd ≤ maxDen ∧ 0 < r ∧ r < dd ∧ num * dd ≤ den * r)
    (hres : considerRatio num den d best = some (r', d')) :
    2 ≤ d' ∧ d' ≤ maxDen ∧ 0 < r' ∧ r' < d' ∧ num * d' ≤ den * r' := by
  unfold considerRatio at hres
  set r0 := (num * d + (den - 1)) / den with hr0
  set r := if r0 = 0 then 1 else r0 with hr
  have hr0pos : 0 < r0 := by
    apply Nat.div_pos _ hden
    have h1 : 1 ≤ num * d := Nat.mul_pos hnum0 (by omega)
    omega
  have hrval : r = r0 := by rw [hr]; simp [hr0pos.ne']
  have hrpos : 0 < r := by rw [hrval]; exact hr0pos
  have hratio : num * d ≤ den * r := by
    rw [hrval]
    simpa [Nat.mul_comm] using ceil_mul_ge (num * d) den hden
  by_cases hrd : r ≥ d
  · rw [if_pos hrd] at hres
    exact hbest r' d' hres
  have hrlt : r < d := by omega
  by_cases hgt : num * d > den * r
  · rw [if_neg hrd, if_pos hgt] at hres
    exact hbest r' d' hres
  rw [if_neg hrd, if_neg hgt] at hres
  cases hb : best with
  | none =>
      rw [hb] at hres
      injection hres with hpair
      cases hpair
      exact ⟨hd2, hdmax, hrpos, hrlt, hratio⟩
  | some pair =>
      rcases pair with ⟨br, bd⟩
      simp only [hb] at hres
      by_cases hreplace : r * bd < br * d
      · rw [if_pos hreplace] at hres
        injection hres with hpair
        cases hpair
        exact ⟨hd2, hdmax, hrpos, hrlt, hratio⟩
      · rw [if_neg hreplace] at hres
        exact hbest r' d' (by rw [hb]; exact hres)

private theorem fold_consider_sound (num den maxDen : ℕ)
    (hden : 0 < den) (hnum0 : 0 < num) (hnum : num < den)
    (L : List ℕ) (hl : ∀ k ∈ L, 2 ≤ k ∧ k ≤ maxDen)
    (best : Option (ℕ × ℕ))
    (hbest : ∀ r dd, best = some (r, dd) →
      2 ≤ dd ∧ dd ≤ maxDen ∧ 0 < r ∧ r < dd ∧ num * dd ≤ den * r) :
    ∀ r d, L.foldl (fun best k => considerRatio num den k best) best = some (r, d) →
      2 ≤ d ∧ d ≤ maxDen ∧ 0 < r ∧ r < d ∧ num * d ≤ den * r := by
  induction L generalizing best with
  | nil => simpa using hbest
  | cons k ks ih =>
      simp only [List.foldl_cons]
      have hk := hl k (by simp)
      have hks : ∀ x ∈ ks, 2 ≤ x ∧ x ≤ maxDen := by
        intro x hx
        exact hl x (by simp [hx])
      have hnew : ∀ r dd, considerRatio num den k best = some (r, dd) →
          2 ≤ dd ∧ dd ≤ maxDen ∧ 0 < r ∧ r < dd ∧ num * dd ≤ den * r := by
        intro r dd h
        exact considerRatio_mem_sound hden hnum0 hnum hk.1 hk.2 hbest h
      exact ih hks _ hnew

/-- Soundness of the Rust-style rational scan: any returned `(r,d)` lies in
    `2 ≤ d ≤ maxDen`, is a positive fraction `r/d < 1`, and rounds upward:
    `num/den ≤ r/d`. -/
theorem bestRatioAbove_sound {num den maxDen r d : ℕ}
    (hden : 0 < den) (hnum0 : 0 < num) (hnum : num < den)
    (h : bestRatioAbove num den maxDen = some (r, d)) :
    2 ≤ d ∧ d ≤ maxDen ∧ 0 < r ∧ r < d ∧ num * d ≤ den * r := by
  unfold bestRatioAbove at h
  have hn : ¬(den = 0 ∨ num ≥ den) := by omega
  rw [if_neg hn] at h
  apply fold_consider_sound num den maxDen hden hnum0 hnum
      ((List.range (maxDen - 1)).map (fun k => k + 2)) ?_ none ?_ r d h
  · intro d hd
    rcases List.mem_map.mp hd with ⟨k, hk, rfl⟩
    have hklt : k < maxDen - 1 := List.mem_range.mp hk
    omega
  · intro r dd hnone
    cases hnone


def bandS : ℕ := bandScaleNat
def bandS2 : ℕ := bandScaleNat * bandScaleNat
def bandS6 : ℕ := bandS2 * bandS2 * bandS2

/-- Numerator/denominator chosen by Rust `cert.rs::pass_cover` before calling
    `best_ratio_above`. Branch conditions and integer arithmetic mirror the
    `u128` expressions (modeled in unbounded `Nat`, so overflow is not treated
    here). -/
def passRatioNumDen (n : ℕ) : Option (ℕ × ℕ) :=
  let s := bandScaleNat
  let s2 := s * s
  let s6 := s2 * s2 * s2
  if 4 * n ≤ s then
    let a := 126025 * n * n
    let b := 12769 * s2
    let t := 7 * b - a
    some (a * t * t, 49 * b * b * b)
  else if 2 * n > s then
    none
  else
    let dn := s - 2 * n
    if dn = 0 then
      none
    else
      let f_const := 3200 * s2 - 1323 * dn * dn
      let small := 9 * dn * dn * f_const * f_const
      let den := 40_960_000 * s6
      if small ≥ den then none else some (den - small, den)

/-- Numerator/denominator chosen by Rust `cert.rs::stop_cover` before calling
    `best_ratio_above`. -/
def stopRatioNumDen (n : ℕ) : Option (ℕ × ℕ) :=
  let s := bandScaleNat
  let s2 := s * s
  let s6 := s2 * s2 * s2
  if n ≥ 2 * s then
    none
  else if 4 * n ≤ s then
    let f_const := 800 * s2 - 1323 * n * n
    let small := 9 * n * n * f_const * f_const
    let den := 640_000 * s6
    if small ≥ den then none else some (den - small, den)
  else if 2 * n > s then
    none
  else
    let dn := s - 2 * n
    if dn = 0 then
      none
    else
      some (3969 * dn * dn, 1600 * s2)

/-- `pass_cover` after the rational scan returns `(r,d)` for `(d-r)/d`; the
    final triple is `(b,r,d) = (d-r,r,d)`. This definition exposes the `(r,d)`
    pair used by the coverage proof. -/
def passPickRatio (n : ℕ) : Option (ℕ × ℕ) :=
  match passRatioNumDen n with
  | none => none
  | some (num, den) => bestRatioAbove num den 128

/-- `stop_cover` after the rational scan returns `(r,d)` for
    `(r-d)/d + (r/d)*cos θ`; the final triple is `(r-d,r,d)`. -/
def stopPickRatio (n : ℕ) : Option (ℕ × ℕ) :=
  match stopRatioNumDen n with
  | none => none
  | some (num, den) => bestRatioAbove num den 2048


private theorem ceil_mul_ge_aux (a b : ℕ) (hb : 0 < b) :
    a ≤ b * ((a + (b - 1)) / b) := by
  have hdm := Nat.div_add_mod (a + (b - 1)) b
  have hmod := Nat.mod_lt (a + (b - 1)) hb
  have hlt : a + (b - 1) < b * ((a + (b - 1)) / b) + b := by
    calc
      a + (b - 1) = b * ((a + (b - 1)) / b) + (a + (b - 1)) % b := hdm.symm
      _ < b * ((a + (b - 1)) / b) + b := Nat.add_lt_add_left hmod _
  omega

private theorem passBranch1_ratio_eq (n : ℕ) (hn : 4 * n ≤ bandScaleNat) :
    let a := 126025 * n * n
    let b := 12769 * bandScaleNat * bandScaleNat
    let t := 7 * b - a
    (1 : ℝ) - 2 * ((a * t * t : ℕ) : ℝ) / ((49 * b * b * b : ℕ) : ℝ)
      = 1 - 2 * ((355/113 : ℝ)^2 * ((n : ℝ) / (bandScaleNat : ℝ))^2) *
          (1 - ((355/113 : ℝ)^2 * ((n : ℝ) / (bandScaleNat : ℝ))^2) / 7)^2 := by
  dsimp only
  set a : ℕ := 126025 * n * n
  set b : ℕ := 12769 * bandScaleNat * bandScaleNat
  have hnle : n ≤ 1024 := by
    have : bandScaleNat = 4096 := rfl
    omega
  have hn2 : n * n ≤ 1024 * 1024 := Nat.mul_le_mul hnle hnle
  have hle : a ≤ 7 * b := by
    calc
      a = 126025 * n * n := rfl
      _ = 126025 * (n * n) := by ac_rfl
      _ ≤ 126025 * (1024 * 1024) := Nat.mul_le_mul_left _ hn2
      _ ≤ 7 * b := by
        unfold b bandScaleNat
        norm_num
  set t : ℕ := 7 * b - a
  have ha : ((a : ℕ) : ℝ) = 126025 * (n : ℝ)^2 := by simp [a]; ring
  have hb : ((b : ℕ) : ℝ) = 12769 * (bandScaleNat : ℝ)^2 := by simp [b]; ring
  have ht : ((t : ℕ) : ℝ) = 7 * (b : ℝ) - (a : ℝ) := by
    rw [show t = 7 * b - a from rfl, Nat.cast_sub hle]
    push_cast
    ring
  have hs : (bandScaleNat : ℝ) = 4096 := by norm_num [bandScaleNat]
  push_cast
  rw [ha, hb, ht]
  rw [ha, hb, hs]
  field_simp
  ring

private theorem passBranch2_ratio_eq (n dn fc small den : ℕ)
    (hn2 : 2 * n ≤ bandScaleNat)
    (hdn : dn = bandScaleNat - 2 * n)
    (hfc0 : fc = 3200 * bandScaleNat * bandScaleNat - 1323 * dn * dn)
    (hsm0 : small = 9 * dn * dn * fc * fc)
    (hden0 : den = 40_960_000 * bandScaleNat * bandScaleNat * bandScaleNat *
      bandScaleNat * bandScaleNat * bandScaleNat)
    (hfc_le : 1323 * dn * dn ≤ 3200 * bandScaleNat * bandScaleNat)
    (hsmall_le : small ≤ den) :
    (1 : ℝ) - 2 * ((den - small : ℕ) : ℝ) / (den : ℝ)
      = -1 + (9/2) * (1 - 2 * ((n : ℝ) / (bandScaleNat : ℝ)))^2 *
          (1 - (1323/3200) * (1 - 2 * ((n : ℝ) / (bandScaleNat : ℝ)))^2)^2 := by
  have hS : (bandScaleNat : ℝ) = 4096 := by norm_num [bandScaleNat]
  have hdnc : ((dn : ℕ) : ℝ) = (bandScaleNat : ℝ) - 2 * (n : ℝ) := by
    rw [hdn, Nat.cast_sub hn2]
    push_cast; ring
  have hfc : ((fc : ℕ) : ℝ) = 3200 * (bandScaleNat : ℝ)^2 - 1323 * ((dn : ℕ) : ℝ)^2 := by
    rw [hfc0, Nat.cast_sub hfc_le]
    push_cast; ring
  have hsmallc : ((small : ℕ) : ℝ) = 9 * ((dn : ℕ) : ℝ)^2 * ((fc : ℕ) : ℝ)^2 := by
    rw [hsm0]
    simp only [Nat.cast_mul, Nat.cast_ofNat]
    ring
  have hdenc : ((den : ℕ) : ℝ) = 40_960_000 * (bandScaleNat : ℝ)^6 := by
    rw [hden0]
    simp only [Nat.cast_mul, Nat.cast_ofNat]
    ring
  rw [Nat.cast_sub hsmall_le, hsmallc, hfc, hdnc, hdenc, hS]
  field_simp
  ring

private theorem stopBranch1_ratio_eq (n fc small den : ℕ)
    (hfc0 : fc = 800 * bandScaleNat * bandScaleNat - 1323 * n * n)
    (hsm0 : small = 9 * n * n * fc * fc)
    (hden0 : den = 640_000 * bandScaleNat * bandScaleNat * bandScaleNat *
      bandScaleNat * bandScaleNat * bandScaleNat)
    (hfc_le : 1323 * n * n ≤ 800 * bandScaleNat * bandScaleNat)
    (hsmall_le : small ≤ den) :
    2 * ((den - small : ℕ) : ℝ) / (den : ℝ) - 1
      = 1 - 18 * ((n : ℝ) / (bandScaleNat : ℝ))^2 *
          (1 - (1323/800) * ((n : ℝ) / (bandScaleNat : ℝ))^2)^2 := by
  have hS : (bandScaleNat : ℝ) = 4096 := by norm_num [bandScaleNat]
  have hfc : ((fc : ℕ) : ℝ) = 800 * (bandScaleNat : ℝ)^2 - 1323 * (n : ℝ)^2 := by
    rw [hfc0, Nat.cast_sub hfc_le]
    push_cast; ring
  have hsmallc : ((small : ℕ) : ℝ) = 9 * (n : ℝ)^2 * ((fc : ℕ) : ℝ)^2 := by
    rw [hsm0]
    simp only [Nat.cast_mul, Nat.cast_ofNat]
    ring
  have hdenc : ((den : ℕ) : ℝ) = 640_000 * (bandScaleNat : ℝ)^6 := by
    rw [hden0]
    simp only [Nat.cast_mul, Nat.cast_ofNat]
    ring
  rw [Nat.cast_sub hsmall_le, hsmallc, hfc, hdenc, hS]
  field_simp
  ring

private theorem stopBranch2_ratio_eq (n dn : ℕ)
    (hn2 : 2 * n ≤ bandScaleNat)
    (hdn : dn = bandScaleNat - 2 * n) :
    let num := 3969 * dn * dn
    let den := 1600 * bandScaleNat * bandScaleNat
    (2 * (num : ℝ) / (den : ℝ) - 1)
      = -1 + (3969/800) * (1 - 2 * ((n : ℝ) / (bandScaleNat : ℝ)))^2 := by
  dsimp only
  have hS : (bandScaleNat : ℝ) = 4096 := by norm_num [bandScaleNat]
  have hdnc : ((dn : ℕ) : ℝ) = (bandScaleNat : ℝ) - 2 * (n : ℝ) := by
    rw [hdn, Nat.cast_sub hn2]; push_cast; ring
  have hnum : (((3969 * dn * dn : ℕ) : ℝ)) = 3969 * ((dn : ℕ) : ℝ)^2 := by
    simp only [Nat.cast_mul, Nat.cast_ofNat]; ring
  have hden : (((1600 * bandScaleNat * bandScaleNat : ℕ) : ℝ))
      = 1600 * (bandScaleNat : ℝ)^2 := by
    simp only [Nat.cast_mul, Nat.cast_ofNat]; ring
  rw [hnum, hden, hdnc, hS]
  field_simp
  ring


theorem passPickRatio_cover {n r d : ℕ}
    (hn0 : 0 < n) (hn2 : 2 * n < bandScaleNat)
    (hpick : passPickRatio n = some (r, d)) :
    2 ≤ d ∧ d ≤ 128 ∧ 0 < r ∧ r < d ∧
      ∀ x : ℝ, |x| ≤ 2 * Real.pi * ((n : ℝ) / (bandScaleNat : ℝ)) →
        ∃ θ, (d : ℝ) * Real.cos x =
          ((d : ℝ) - (r : ℝ)) + (r : ℝ) * Real.cos θ := by
  unfold passPickRatio at hpick
  cases hnd : passRatioNumDen n with
  | none => simp [hnd] at hpick
  | some pair =>
      rcases pair with ⟨num, den⟩
      simp only [hnd] at hpick
      have hbest : bestRatioAbove num den 128 = some (r, d) := hpick
      have hbounds := bestRatioAbove_some_bounds hbest
      have hdenpos : 0 < den := hbounds.1
      have hnumlt : num < den := hbounds.2
      have hSval : bandScaleNat = 4096 := rfl
      have hsRpos : (0 : ℝ) < (bandScaleNat : ℝ) := by rw [hSval]; norm_num
      let f : ℝ := (n : ℝ) / (bandScaleNat : ℝ)
      have hf_nonneg : 0 ≤ f := by dsimp [f]; positivity
      have hf_half : f ≤ 1/2 := by
        dsimp [f]
        rw [div_le_iff₀ hsRpos]
        have h2 : 2 * n ≤ bandScaleNat := Nat.le_of_lt hn2
        have h2R : 2 * (n : ℝ) ≤ (bandScaleNat : ℝ) := by exact_mod_cast h2
        nlinarith
      let A : ℝ := 2 * Real.pi * f
      have hA0 : 0 ≤ A := by dsimp [A]; positivity
      have hApi : A ≤ Real.pi := by
        dsimp [A]
        nlinarith [Real.pi_pos, hf_half]
      by_cases hq : 4 * n ≤ bandScaleNat
      · -- first passband branch: 0 ≤ f ≤ 1/4
        let a := 126025 * n * n
        let b := 12769 * bandScaleNat * bandScaleNat
        let t := 7 * b - a
        have hp : (a * t * t, 49 * b * b * b) = (num, den) := by
          dsimp only [passRatioNumDen] at hnd
          rw [if_pos hq] at hnd
          injection hnd
        have hnum_eq : num = a * t * t := (congrArg Prod.fst hp).symm
        have hden_eq : den = 49 * b * b * b := (congrArg Prod.snd hp).symm
        have hnle : n ≤ 1024 := by rw [hSval] at hq; omega
        have hnn : n * n ≤ 1024 * 1024 := Nat.mul_le_mul hnle hnle
        have hab : a < 7 * b := by
          dsimp [a, b]
          calc
            126025 * n * n = 126025 * (n * n) := by ac_rfl
            _ ≤ 126025 * (1024 * 1024) := Nat.mul_le_mul_left _ hnn
            _ < 7 * (12769 * bandScaleNat * bandScaleNat) := by
              rw [hSval]
              norm_num
        have htpos : 0 < t := by dsimp [t]; omega
        have hapos : 0 < a := by
          dsimp [a]
          exact Nat.mul_pos (Nat.mul_pos (by decide) hn0) hn0
        have hnum0 : 0 < num := by
          rw [hnum_eq]
          exact Nat.mul_pos (Nat.mul_pos hapos htpos) htpos
        have hsnd := bestRatioAbove_sound hdenpos hnum0 hnumlt hbest
        have hdpos : 0 < d := by omega
        have hrpos : 0 < r := hsnd.2.2.1
        have hrlt : r < d := hsnd.2.2.2.1
        have hratio_le : (num : ℝ) / (den : ℝ) ≤ (r : ℝ) / (d : ℝ) := by
          rw [div_le_div_iff₀ (by exact_mod_cast hdenpos) (by exact_mod_cast hdpos)]
          have hn := hsnd.2.2.2.2
          have hnR : (num : ℝ) * d ≤ den * r := by exact_mod_cast hn
          nlinarith
        have hratio_eq :
            (1 : ℝ) - 2 * ((num : ℝ) / (den : ℝ))
              = 1 - 2 * ((355/113 : ℝ)^2 * f^2) *
                  (1 - ((355/113 : ℝ)^2 * f^2) / 7)^2 := by
          have h := passBranch1_ratio_eq n hq
          rw [hnum_eq, hden_eq]
          simpa [f, a, b, t, mul_div_assoc] using h
        have hfquarter : f ≤ 1/4 := by
          dsimp [f]
          rw [div_le_iff₀ hsRpos]
          have h4 : 4 * n ≤ bandScaleNat := hq
          have h4R : 4 * (n : ℝ) ≤ (bandScaleNat : ℝ) := by exact_mod_cast h4
          nlinarith
        have hcos := cos_lower_le_quarter_tight hf_nonneg hfquarter
        have hc_le : 1 - (2 * (r : ℝ)) / (d : ℝ) ≤
            1 - 2 * ((355/113 : ℝ)^2 * f^2) *
              (1 - ((355/113 : ℝ)^2 * f^2) / 7)^2 := by
          have : (2 * (r : ℝ)) / (d : ℝ) = 2 * ((r : ℝ) / (d : ℝ)) := by ring
          rw [this]
          linarith
        have hAcos : 1 - 2 * ((355/113 : ℝ)^2 * f^2) *
              (1 - ((355/113 : ℝ)^2 * f^2) / 7)^2 ≤ Real.cos A := by
          simpa [A, mul_assoc] using hcos
        have hcover := pass_cover_from_ratio (b := (d : ℤ) - (r : ℤ))
          (r := (r : ℤ)) (d := (d : ℤ)) (A := A)
          (by exact_mod_cast hdpos) (by exact_mod_cast hrpos) ?_ hA0 hApi hc_le hAcos
        · refine ⟨hsnd.1, hsnd.2.1, hrpos, hrlt, ?_⟩
          intro x hx
          obtain ⟨θ, hθ⟩ := hcover x hx
          refine ⟨θ, ?_⟩
          simpa using hθ
        · simp
      · -- second passband branch: 1/4 < f < 1/2
        have hnle2 : 2 * n ≤ bandScaleNat := Nat.le_of_lt hn2
        have hgt : ¬ 2 * n > bandScaleNat := by omega
        have hnz : bandScaleNat - 2 * n ≠ 0 := by omega
        let dn := bandScaleNat - 2 * n
        let fc := 3200 * (bandScaleNat * bandScaleNat) - 1323 * dn * dn
        let small := 9 * dn * dn * fc * fc
        let denv := 40_960_000 * (bandScaleNat * bandScaleNat *
          (bandScaleNat * bandScaleNat) * (bandScaleNat * bandScaleNat))
        have hp : (denv - small, denv) = (num, den) := by
          have hnd' := hnd
          dsimp only [passRatioNumDen] at hnd'
          rw [if_neg hq, if_neg hgt, if_neg hnz] at hnd'
          change (if small ≥ denv then none else some (denv - small, denv)) =
            some (num, den) at hnd'
          by_cases hsg : small ≥ denv
          · rw [if_pos hsg] at hnd'
            cases hnd'
          rw [if_neg hsg] at hnd'
          injection hnd'
        have hnum_eq : num = denv - small := (congrArg Prod.fst hp).symm
        have hden_eq : den = denv := (congrArg Prod.snd hp).symm
        have hsmall_lt : small < denv := by
          have hnd' := hnd
          dsimp only [passRatioNumDen] at hnd'
          rw [if_neg hq, if_neg hgt, if_neg hnz] at hnd'
          change (if small ≥ denv then none else some (denv - small, denv)) =
            some (num, den) at hnd'
          by_cases hsg : small ≥ denv
          · rw [if_pos hsg] at hnd'
            cases hnd'
          exact Nat.lt_of_not_ge hsg
        have hnum0 : 0 < num := by
          rw [hnum_eq]
          omega
        have hsnd := bestRatioAbove_sound hdenpos hnum0 hnumlt hbest
        have hdpos : 0 < d := by omega
        have hrpos : 0 < r := hsnd.2.2.1
        have hrlt : r < d := hsnd.2.2.2.1
        have hratio_le : (num : ℝ) / (den : ℝ) ≤ (r : ℝ) / (d : ℝ) := by
          rw [div_le_div_iff₀ (by exact_mod_cast hdenpos) (by exact_mod_cast hdpos)]
          have hn := hsnd.2.2.2.2
          have hnR : (num : ℝ) * d ≤ den * r := by exact_mod_cast hn
          nlinarith
        have hdnle : dn ≤ bandScaleNat := by dsimp [dn]; omega
        have hdnsq : dn * dn ≤ bandScaleNat * bandScaleNat :=
          Nat.mul_le_mul hdnle hdnle
        have hfc_le : 1323 * dn * dn ≤ 3200 * bandScaleNat * bandScaleNat := by
          calc
            1323 * dn * dn = 1323 * (dn * dn) := by ac_rfl
            _ ≤ 1323 * (bandScaleNat * bandScaleNat) :=
              Nat.mul_le_mul_left _ hdnsq
            _ ≤ 3200 * bandScaleNat * bandScaleNat := by
              have h1323 : (1323 : ℕ) ≤ 3200 := by decide
              have hh := Nat.mul_le_mul_right (bandScaleNat * bandScaleNat) h1323
              simpa [Nat.mul_assoc] using hh
        have hden_order : denv = 40_960_000 * bandScaleNat * bandScaleNat *
            bandScaleNat * bandScaleNat * bandScaleNat * bandScaleNat := by
          dsimp [denv]
          ring
        have hid := passBranch2_ratio_eq n dn fc small denv hnle2
          (by rfl) (by dsimp [fc]; ring) (by rfl) hden_order hfc_le (le_of_lt hsmall_lt)
        have hratio_eq :
            (1 : ℝ) - (2 * (num : ℝ)) / (den : ℝ)
              = -1 + (9/2) * (1 - 2 * f)^2 *
                  (1 - (1323/3200) * (1 - 2 * f)^2)^2 := by
          rw [hnum_eq, hden_eq]
          simpa [f, denv, dn, fc, small] using hid
        have hfquarter : 1/4 ≤ f := by
          dsimp [f]
          rw [le_div_iff₀ hsRpos]
          have hqR : (bandScaleNat : ℝ) < 4 * (n : ℝ) := by
            have hqN : bandScaleNat < 4 * n := by omega
            exact_mod_cast hqN
          nlinarith
        have hcos := cos_lower_ge_quarter hfquarter hf_half
        have hc_le : 1 - (2 * (r : ℝ)) / (d : ℝ) ≤
            -1 + (9/2) * (1 - 2 * f)^2 *
              (1 - (1323/3200) * (1 - 2 * f)^2)^2 := by
          have hstep : 1 - (2 * (r : ℝ)) / (d : ℝ) ≤
              1 - (2 * (num : ℝ)) / (den : ℝ) := by
            have h2r' : (2 * (r : ℝ)) / (d : ℝ) = 2 * ((r : ℝ) / (d : ℝ)) := by ring
            have h2n' : (2 * (num : ℝ)) / (den : ℝ) = 2 * ((num : ℝ) / (den : ℝ)) := by ring
            rw [h2r', h2n']
            linarith
          linarith
        have hAcos : -1 + (9/2) * (1 - 2 * f)^2 *
              (1 - (1323/3200) * (1 - 2 * f)^2)^2 ≤ Real.cos A := by
          simpa [A] using hcos
        have hcover := pass_cover_from_ratio (b := (d : ℤ) - (r : ℤ))
          (r := (r : ℤ)) (d := (d : ℤ)) (A := A)
          (by exact_mod_cast hdpos) (by exact_mod_cast hrpos) ?_ hA0 hApi hc_le hAcos
        · refine ⟨hsnd.1, hsnd.2.1, hrpos, hrlt, ?_⟩
          intro x hx
          obtain ⟨θ, hθ⟩ := hcover x hx
          refine ⟨θ, ?_⟩
          simpa using hθ
        · simp

theorem stopPickRatio_cover {n r d : ℕ}
    (hn0 : 0 < n) (hn2 : 2 * n < bandScaleNat)
    (hpick : stopPickRatio n = some (r, d)) :
    2 ≤ d ∧ d ≤ 2048 ∧ 0 < r ∧ r < d ∧
      ∀ x : ℝ, 2 * Real.pi * ((n : ℝ) / (bandScaleNat : ℝ)) ≤ |x| →
        |x| ≤ Real.pi →
        ∃ θ, (d : ℝ) * Real.cos x =
          ((r : ℝ) - (d : ℝ)) + (r : ℝ) * Real.cos θ := by
  unfold stopPickRatio at hpick
  cases hnd : stopRatioNumDen n with
  | none => simp [hnd] at hpick
  | some pair =>
      rcases pair with ⟨num, den⟩
      simp only [hnd] at hpick
      have hbest : bestRatioAbove num den 2048 = some (r, d) := hpick
      have hbounds := bestRatioAbove_some_bounds hbest
      have hdenpos : 0 < den := hbounds.1
      have hnumlt : num < den := hbounds.2
      have hSval : bandScaleNat = 4096 := rfl
      have hsRpos : (0 : ℝ) < (bandScaleNat : ℝ) := by rw [hSval]; norm_num
      let f : ℝ := (n : ℝ) / (bandScaleNat : ℝ)
      have hf_nonneg : 0 ≤ f := by dsimp [f]; positivity
      have hf_half : f ≤ 1/2 := by
        dsimp [f]
        rw [div_le_iff₀ hsRpos]
        have h2 : 2 * n ≤ bandScaleNat := Nat.le_of_lt hn2
        have h2R : 2 * (n : ℝ) ≤ (bandScaleNat : ℝ) := by exact_mod_cast h2
        nlinarith
      let B : ℝ := 2 * Real.pi * f
      have hB0 : 0 ≤ B := by dsimp [B]; positivity
      have hBpi : B ≤ Real.pi := by
        dsimp [B]
        have hpi : 0 ≤ Real.pi := Real.pi_pos.le
        nlinarith
      have hnot2s : ¬ n ≥ 2 * bandScaleNat := by omega
      by_cases hq : 4 * n ≤ bandScaleNat
      · -- first stopband branch: 0 < f ≤ 1/4
        let fc := 800 * (bandScaleNat * bandScaleNat) - 1323 * n * n
        let small := 9 * n * n * fc * fc
        let denv := 640_000 * (bandScaleNat * bandScaleNat *
          (bandScaleNat * bandScaleNat) * (bandScaleNat * bandScaleNat))
        have hp : (denv - small, denv) = (num, den) := by
          have hnd' := hnd
          dsimp only [stopRatioNumDen] at hnd'
          rw [if_neg hnot2s, if_pos hq] at hnd'
          change (if small ≥ denv then none else some (denv - small, denv)) =
            some (num, den) at hnd'
          by_cases hsg : small ≥ denv
          · rw [if_pos hsg] at hnd'
            cases hnd'
          rw [if_neg hsg] at hnd'
          injection hnd'
        have hnum_eq : num = denv - small := (congrArg Prod.fst hp).symm
        have hden_eq : den = denv := (congrArg Prod.snd hp).symm
        have hsmall_lt : small < denv := by
          have hnd' := hnd
          dsimp only [stopRatioNumDen] at hnd'
          rw [if_neg hnot2s, if_pos hq] at hnd'
          change (if small ≥ denv then none else some (denv - small, denv)) =
            some (num, den) at hnd'
          by_cases hsg : small ≥ denv
          · rw [if_pos hsg] at hnd'
            cases hnd'
          exact Nat.lt_of_not_ge hsg
        have hnum0 : 0 < num := by
          rw [hnum_eq]
          omega
        have hsnd := bestRatioAbove_sound hdenpos hnum0 hnumlt hbest
        have hdpos : 0 < d := by omega
        have hrpos : 0 < r := hsnd.2.2.1
        have hrlt : r < d := hsnd.2.2.2.1
        have hratio_le : (num : ℝ) / (den : ℝ) ≤ (r : ℝ) / (d : ℝ) := by
          rw [div_le_div_iff₀ (by exact_mod_cast hdenpos) (by exact_mod_cast hdpos)]
          have hn := hsnd.2.2.2.2
          have hnR : (num : ℝ) * d ≤ den * r := by exact_mod_cast hn
          nlinarith
        have hfc_le : 1323 * n * n ≤ 800 * bandScaleNat * bandScaleNat := by
          rw [hSval]
          have hnle : n ≤ 1024 := by rw [hSval] at hq; omega
          have hnn : n * n ≤ 1024 * 1024 := Nat.mul_le_mul hnle hnle
          calc
            1323 * n * n = 1323 * (n * n) := by ac_rfl
            _ ≤ 1323 * (1024 * 1024) := Nat.mul_le_mul_left _ hnn
            _ ≤ 800 * 4096 * 4096 := by norm_num
        have hden_order : denv = 640_000 * bandScaleNat * bandScaleNat *
            bandScaleNat * bandScaleNat * bandScaleNat * bandScaleNat := by
          dsimp [denv]
          ring
        have hid := stopBranch1_ratio_eq n fc small denv
          (by dsimp [fc]; ring) (by rfl) hden_order hfc_le (le_of_lt hsmall_lt)
        have hratio_eq :
            (2 * (num : ℝ)) / (den : ℝ) - 1
              = 1 - 18 * f^2 * (1 - (1323/800) * f^2)^2 := by
          rw [hnum_eq, hden_eq]
          simpa [f, denv, fc, small] using hid
        have hfquarter : f ≤ 1/4 := by
          dsimp [f]
          rw [div_le_iff₀ hsRpos]
          have hqR : 4 * (n : ℝ) ≤ (bandScaleNat : ℝ) := by exact_mod_cast hq
          nlinarith
        have hcos := cos_upper_le_quarter hf_nonneg hfquarter
        have hc_le : 1 - 18 * f^2 * (1 - (1323/800) * f^2)^2 ≤
            (2 * (r : ℝ)) / (d : ℝ) - 1 := by
          have hstep : (2 * (num : ℝ)) / (den : ℝ) - 1 ≤
              (2 * (r : ℝ)) / (d : ℝ) - 1 := by
            have h2r' : (2 * (r : ℝ)) / (d : ℝ) = 2 * ((r : ℝ) / (d : ℝ)) := by ring
            have h2n' : (2 * (num : ℝ)) / (den : ℝ) = 2 * ((num : ℝ) / (den : ℝ)) := by ring
            rw [h2r', h2n']
            linarith
          linarith
        have hBcos : Real.cos B ≤
            1 - 18 * f^2 * (1 - (1323/800) * f^2)^2 := by
          simpa [B] using hcos
        have hcover := stop_cover_from_ratio (b := (r : ℤ) - (d : ℤ))
          (r := (r : ℤ)) (d := (d : ℤ)) (B := B)
          (c := 1 - 18 * f^2 * (1 - (1323/800) * f^2)^2)
          (by exact_mod_cast hdpos) (by exact_mod_cast hrpos) ?_ hB0 hBpi hc_le hBcos
        · refine ⟨hsnd.1, hsnd.2.1, hrpos, hrlt, ?_⟩
          intro x hx1 hx2
          obtain ⟨θ, hθ⟩ := hcover x hx1 hx2
          refine ⟨θ, ?_⟩
          simpa using hθ
        · simp
      · -- second stopband branch: 1/4 < f < 1/2
        have hgt : ¬ 2 * n > bandScaleNat := by omega
        have hnz : bandScaleNat - 2 * n ≠ 0 := by omega
        let dn := bandScaleNat - 2 * n
        let denv := 1600 * (bandScaleNat * bandScaleNat)
        have hp : (3969 * dn * dn, denv) = (num, den) := by
          have hnd' := hnd
          dsimp only [stopRatioNumDen] at hnd'
          rw [if_neg hnot2s, if_neg hq, if_neg hgt, if_neg hnz] at hnd'
          change some (3969 * dn * dn, denv) = some (num, den) at hnd'
          injection hnd'
        have hnum_eq : num = 3969 * dn * dn := (congrArg Prod.fst hp).symm
        have hden_eq : den = denv := (congrArg Prod.snd hp).symm
        have hdnpos : 0 < dn := by dsimp [dn]; omega
        have hnum0 : 0 < num := by
          rw [hnum_eq]
          exact Nat.mul_pos (Nat.mul_pos (by decide) hdnpos) hdnpos
        have hsnd := bestRatioAbove_sound hdenpos hnum0 hnumlt hbest
        have hdpos : 0 < d := by omega
        have hrpos : 0 < r := hsnd.2.2.1
        have hrlt : r < d := hsnd.2.2.2.1
        have hratio_le : (num : ℝ) / (den : ℝ) ≤ (r : ℝ) / (d : ℝ) := by
          rw [div_le_div_iff₀ (by exact_mod_cast hdenpos) (by exact_mod_cast hdpos)]
          have hn := hsnd.2.2.2.2
          have hnR : (num : ℝ) * d ≤ den * r := by exact_mod_cast hn
          nlinarith
        have hid := stopBranch2_ratio_eq n dn (Nat.le_of_lt hn2) (by rfl)
        have hratio_eq :
            (2 * (num : ℝ)) / (den : ℝ) - 1
              = -1 + (3969/800) * (1 - 2 * f)^2 := by
          rw [hnum_eq, hden_eq]
          simpa [f, denv, dn, mul_assoc] using hid
        have hfquarter : 1/4 ≤ f := by
          dsimp [f]
          rw [le_div_iff₀ hsRpos]
          have hqR : (bandScaleNat : ℝ) < 4 * (n : ℝ) := by
            have hqN : bandScaleNat < 4 * n := by omega
            exact_mod_cast hqN
          nlinarith
        have hcos := cos_upper_ge_quarter hfquarter hf_half
        have hc_le : -1 + (3969/800) * (1 - 2 * f)^2 ≤
            (2 * (r : ℝ)) / (d : ℝ) - 1 := by
          have hstep : (2 * (num : ℝ)) / (den : ℝ) - 1 ≤
              (2 * (r : ℝ)) / (d : ℝ) - 1 := by
            have h2r' : (2 * (r : ℝ)) / (d : ℝ) = 2 * ((r : ℝ) / (d : ℝ)) := by ring
            have h2n' : (2 * (num : ℝ)) / (den : ℝ) = 2 * ((num : ℝ) / (den : ℝ)) := by ring
            rw [h2r', h2n']
            linarith
          linarith
        have hBcos : Real.cos B ≤ -1 + (3969/800) * (1 - 2 * f)^2 := by
          simpa [B] using hcos
        have hcover := stop_cover_from_ratio (b := (r : ℤ) - (d : ℤ))
          (r := (r : ℤ)) (d := (d : ℤ)) (B := B)
          (c := -1 + (3969/800) * (1 - 2 * f)^2)
          (by exact_mod_cast hdpos) (by exact_mod_cast hrpos) ?_ hB0 hBpi hc_le hBcos
        · refine ⟨hsnd.1, hsnd.2.1, hrpos, hrlt, ?_⟩
          intro x hx1 hx2
          obtain ⟨θ, hθ⟩ := hcover x hx1 hx2
          refine ⟨θ, ?_⟩
          simpa using hθ
        · simp


/-- Whole-bank passband certificate whose cosine coverage triple is produced by
    the exact rational scan `passPickRatio` for band bin `n`.  The caller only
    supplies the integer `passOKG` checks at that triple and the slope/error
    relation; the coverage radius comes from `passPickRatio_cover`. -/
theorem certificate_pass_rows_ratio {u K n r d ripple slope : ℕ}
    {rows : List (List ℤ)} {A δ err : ℝ}
    (hu : 0 < u) (hn0 : 0 < n) (hn2 : 2 * n < bandScaleNat)
    (hpick : passPickRatio n = some (r, d))
    (hr : 0 < (ripple : ℝ)) (hs : 0 < (slope : ℝ))
    (hδ : 0 ≤ δ) (ht : 1 ≤ (ripple : ℝ) * (2 * δ - δ ^ 2))
    (_hrows : rows.length = u)
    (hok : ∀ p < u,
      passOKG u K ((d : ℤ) - (r : ℤ)) (r : ℤ) (d : ℤ) ripple slope p
        (rowAt rows p) = true)
    (hA : A ≤ (slope : ℝ) * err) (he : err < 1)
    (hAle : A ≤ 2 * Real.pi * ((n : ℝ) / (bandScaleNat : ℝ))) :
    ∀ p < u, ∀ ω : ℝ, |ω| ≤ A →
      WithinPass K (frac u p) (rowAt rows p) ω δ slope err := by
  apply certificate_pass_rows (hu := hu) (hr := hr) (hs := hs) (hδ := hδ)
    (ht := ht) (_hrows := _hrows) (hok := hok) (hA := hA) (he := he)
  intro x hx
  have hcover := (passPickRatio_cover hn0 hn2 hpick).2.2.2.2
  obtain ⟨θ, hθ⟩ := hcover x (hx.trans hAle)
  refine ⟨θ, ?_⟩
  simpa using hθ

/-- Whole-bank stopband certificate whose cosine coverage triple is produced by
    the exact rational scan `stopPickRatio` for band bin `n`. -/
theorem certificate_stop_rows_ratio {u K n r d q : ℕ}
    {rows : List (List ℤ)} {ω B : ℝ}
    (hn0 : 0 < n) (hn2 : 2 * n < bandScaleNat)
    (hpick : stopPickRatio n = some (r, d))
    (_hrows : rows.length = u)
    (hq : 0 < q)
    (hlen : ∀ p < u, (rowAt rows p).length = 2 * K + 1)
    (hok : ∀ p < u,
      stopOKG ((r : ℤ) - (d : ℤ)) (r : ℤ) (d : ℤ) q (rowAt rows p) = true)
    (hB : 2 * Real.pi * ((n : ℝ) / (bandScaleNat : ℝ)) ≤ B)
    (hBω : B ≤ |ω|) (hpi : |ω| ≤ Real.pi) :
    ∀ p < u, ∀ a : ℝ, ‖H K a (coeff (rowAt rows p)) ω‖ ≤ 1 / (q : ℝ) := by
  apply certificate_stop_rows (_hrows := _hrows) (hq := hq) (hlen := hlen)
    (hok := hok) (hB := hBω) (hpi := hpi)
  intro x hxB hxpi
  have hcover := (stopPickRatio_cover hn0 hn2 hpick).2.2.2.2
  obtain ⟨θ, hθ⟩ := hcover x (hB.trans hxB) hxpi
  refine ⟨θ, ?_⟩
  simpa using hθ

end Fir
