module

public import Fir.RatioBigIntCanonical

set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false

/-!
Rust `BigInt::cmp_abs`、`cmp_signed` 与 `le` 的逐控制流模型。

Rust 源码：

* `cmp_abs` 先比较 `limbs.len()`；长度相等时比较 `limbs.iter().rev()` 的字典序；
* `cmp_signed` 在符号位不同时先处理双零，再按负号返回 `Less`/`Greater`；
  符号位相同时，负数调用 `other.cmp_abs(self)`，非负数调用 `self.cmp_abs(other)`；
* `le` 是 `!matches!(self.cmp_signed(other), Greater)`。

本文件定义 `cmpLexModel`（逆序字典序）、`cmpAbsRustModel`（长度 + 逆序字典序）、
`cmpSignedModel` 与 `leModel`，并证明在 `BigIntModel.WellFormed` 上：

* `cmpAbsRustModel_eq_compare_limbVal`：逐迭代器比较等于 `compare (limbVal a) (limbVal b)`；
* `cmpSignedModel_eq_compare_value`：带符号比较等于 `compare x.value y.value`；
* `leModel_eq_true_iff`：`le` 返回 `true` 当且仅当 `x.value ≤ y.value`。
-/

@[expose] public section

noncomputable section

namespace Fir

/-- 列表字典序：空小于非空，否则先比较表头再递归比较尾部。 -/
def cmpLexModel : List Nat → List Nat → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | x :: xs, y :: ys =>
      match compare x y with
      | .lt => .lt
      | .eq => cmpLexModel xs ys
      | .gt => .gt

/-- Rust `BigInt::cmp_abs`：先比肢数，长度相等时比较逆序迭代器的字典序。 -/
def cmpAbsRustModel (a b : List Nat) : Ordering :=
  match compare a.length b.length with
  | .lt => .lt
  | .eq => cmpLexModel a.reverse b.reverse
  | .gt => .gt

/-- Rust `BigInt::cmp_signed` 的符号位分派与双零特判。 -/
def cmpSignedModel (x y : BigIntModel) : Ordering :=
  if x.neg ≠ y.neg then
    if x.limbs = [] ∧ y.limbs = [] then .eq
    else if x.neg then .lt
    else .gt
  else if x.neg then cmpAbsRustModel y.limbs x.limbs
  else cmpAbsRustModel x.limbs y.limbs

/-- Rust `BigInt::le`：比较结果不是 `Greater`。 -/
def leModel (x y : BigIntModel) : Bool :=
  match cmpSignedModel x y with
  | .gt => false
  | _ => true

theorem cmpLex_cons_cons (x y : Nat) (xs ys : List Nat) :
    cmpLexModel (x :: xs) (y :: ys) =
      (match compare x y with
       | .lt => .lt
       | .eq => cmpLexModel xs ys
       | .gt => .gt) := rfl

theorem compare_add_mul_eq {u v c p : Nat} :
    compare (u + p * c) (v + p * c) = compare u v := by
  cases h : compare u v with
  | lt =>
      have hlt : u < v := compare_lt_iff_lt.mp h
      have h' : u + p * c < v + p * c := Nat.add_lt_add_right hlt (p * c)
      exact compare_lt_iff_lt.mpr h'
  | eq =>
      have heq : u = v := compare_eq_iff_eq.mp h
      exact compare_eq_iff_eq.mpr (by rw [heq])
  | gt =>
      have hgt : v < u := compare_gt_iff_gt.mp h
      have h' : v + p * c < u + p * c := Nat.add_lt_add_right hgt (p * c)
      exact compare_gt_iff_gt.mpr h'

private theorem limbsLtBase_prefix {xs ys : List Nat} (h : limbsLtBase (xs ++ ys)) :
    limbsLtBase xs := by
  intro x hx
  exact h x (List.mem_append_left ys hx)

theorem cmpLex_reverse_eq_compare_limbVal {a b : List Nat}
    (ha : limbsLtBase a) (hb : limbsLtBase b) (hlen : a.length = b.length) :
    cmpLexModel a.reverse b.reverse = compare (limbVal a) (limbVal b) := by
  induction a using List.reverseRecOn generalizing b with
  | nil =>
      cases b with
      | nil => rfl
      | cons y ys => simp at hlen
  | append_singleton a' x ih =>
      induction b using List.reverseRecOn with
      | nil => simp at hlen
      | append_singleton b' y =>
          have hlen' : a'.length = b'.length := by simpa using hlen
          have ha' : limbsLtBase a' := limbsLtBase_prefix (ys := [x]) ha
          have hb' : limbsLtBase b' := limbsLtBase_prefix (ys := [y]) hb
          have hva := limbVal_lt_pow_base ha'
          have hvb := limbVal_lt_pow_base hb'
          have hpowpos : 0 < bigBase ^ a'.length := Nat.pow_pos bigBase_pos
          have hva' : limbVal (a' ++ [x]) = limbVal a' + bigBase ^ a'.length * x := by
            rw [limbVal_append]
            have hl : limbVal [x] = x := by simp [limbVal]
            rw [hl]
          have hvb' : limbVal (b' ++ [y]) = limbVal b' + bigBase ^ a'.length * y := by
            rw [limbVal_append]
            have hl : limbVal [y] = y := by simp [limbVal]
            rw [hl, ← hlen']
          have hra : (a' ++ [x]).reverse = x :: a'.reverse := by
            rw [List.reverse_append]; simp
          have hrb : (b' ++ [y]).reverse = y :: b'.reverse := by
            rw [List.reverse_append]; simp
          rw [hra, hrb, hva', hvb', cmpLex_cons_cons]
          cases hxy : compare x y with
          | lt =>
              have hlt : x < y := compare_lt_iff_lt.mp hxy
              have hstep1 : limbVal a' + bigBase ^ a'.length * x <
                  bigBase ^ a'.length * (x + 1) := by
                have h := Nat.add_lt_add_right hva (bigBase ^ a'.length * x)
                rw [Nat.mul_add, Nat.mul_one]
                simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h
              have hstep2 : bigBase ^ a'.length * (x + 1) ≤
                  bigBase ^ a'.length * y :=
                Nat.mul_le_mul_left _ (by omega)
              have hstep3 : bigBase ^ a'.length * y ≤
                  limbVal b' + bigBase ^ a'.length * y := Nat.le_add_left _ _
              have hltval : limbVal a' + bigBase ^ a'.length * x <
                  limbVal b' + bigBase ^ a'.length * y :=
                lt_of_lt_of_le (lt_of_lt_of_le hstep1 hstep2) hstep3
              simp only [hxy]
              exact (compare_lt_iff_lt.mpr hltval).symm
          | eq =>
              have heq : x = y := compare_eq_iff_eq.mp hxy
              subst heq
              have hshift := compare_add_mul_eq (u := limbVal a') (v := limbVal b')
                (c := x) (p := bigBase ^ a'.length)
              have hrec := ih ha' hb' hlen'
              -- hrec : cmpLexModel a'.reverse b'.reverse = compare (limbVal a') (limbVal b')
              rw [show cmpLexModel a'.reverse b'.reverse =
                  compare (limbVal a') (limbVal b') from hrec]
              rw [show compare (limbVal a' + bigBase ^ a'.length * x)
                    (limbVal b' + bigBase ^ a'.length * x) =
                  compare (limbVal a') (limbVal b') from hshift]
          | gt =>
              have hgt : y < x := compare_gt_iff_gt.mp hxy
              have hvbA : limbVal b' < bigBase ^ a'.length := by
                rwa [← hlen'] at hvb
              have hstep1 : limbVal b' + bigBase ^ a'.length * y <
                  bigBase ^ a'.length * (y + 1) := by
                have h := Nat.add_lt_add_right hvbA (bigBase ^ a'.length * y)
                rw [Nat.mul_add, Nat.mul_one]
                simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h
              have hstep2 : bigBase ^ a'.length * (y + 1) ≤
                  bigBase ^ a'.length * x :=
                Nat.mul_le_mul_left _ (by omega)
              have hstep3 : bigBase ^ a'.length * x ≤
                  limbVal a' + bigBase ^ a'.length * x := Nat.le_add_left _ _
              have hgtval : limbVal b' + bigBase ^ a'.length * y <
                  limbVal a' + bigBase ^ a'.length * x :=
                lt_of_lt_of_le (lt_of_lt_of_le hstep1 hstep2) hstep3
              simp only [hxy]
              exact (compare_gt_iff_gt.mpr hgtval).symm

theorem limbVal_lt_of_length_lt {a b : List Nat}
    (hal : limbsLtBase a) (hbc : limbsCanonical b)
    (hlen : a.length < b.length) : limbVal a < limbVal b := by
  have hbne : b ≠ [] := by
    intro h
    subst h
    simp at hlen
  have hlow := limbVal_ge_pow_pred hbc hbne
  have hhigh := limbVal_lt_pow_base hal
  have hpowle : bigBase ^ a.length ≤ bigBase ^ (b.length - 1) :=
    Nat.pow_le_pow_right bigBase_pos (by omega)
  exact lt_of_lt_of_le (lt_of_lt_of_le hhigh hpowle) hlow

theorem cmpAbsRustModel_eq_compare_limbVal {a b : List Nat}
    (hal : limbsLtBase a) (hbl : limbsLtBase b)
    (hac : limbsCanonical a) (hbc : limbsCanonical b) :
    cmpAbsRustModel a b = compare (limbVal a) (limbVal b) := by
  unfold cmpAbsRustModel
  generalize hcmp : compare a.length b.length = o
  cases o with
  | lt =>
      have hlt : a.length < b.length := compare_lt_iff_lt.mp hcmp
      have hv := limbVal_lt_of_length_lt hal hbc hlt
      exact (compare_lt_iff_lt.mpr hv).symm
  | eq =>
      have hlen : a.length = b.length := compare_eq_iff_eq.mp hcmp
      exact cmpLex_reverse_eq_compare_limbVal hal hbl hlen
  | gt =>
      have hgt : b.length < a.length := compare_gt_iff_gt.mp hcmp
      have hv := limbVal_lt_of_length_lt hbl hac hgt
      exact (compare_gt_iff_gt.mpr hv).symm

theorem limbVal_pos_of_canonical_nonempty {ls : List Nat}
    (hc : limbsCanonical ls) (hne : ls ≠ []) : 0 < limbVal ls := by
  have hlow := limbVal_ge_pow_pred hc hne
  have hpowpos : 0 < bigBase ^ (ls.length - 1) := Nat.pow_pos bigBase_pos
  omega

theorem compare_int_natCast (m n : Nat) :
    compare (m : Int) (n : Int) = compare m n := by
  rcases lt_trichotomy m n with h | h | h
  · have h' : (m : Int) < (n : Int) := by exact_mod_cast h
    rw [compare_lt_iff_lt.mpr h', compare_lt_iff_lt.mpr h]
  · subst h
    exact (compare_eq_iff_eq.mpr (rfl : (m : Int) = (m : Int))).trans
      (compare_eq_iff_eq.mpr (rfl : m = m)).symm
  · have h' : (n : Int) < (m : Int) := by exact_mod_cast h
    rw [compare_gt_iff_gt.mpr h', compare_gt_iff_gt.mpr h]

theorem compare_int_neg_natCast (m n : Nat) :
    compare (-(m : Int)) (-(n : Int)) = compare n m := by
  rcases lt_trichotomy m n with h | h | h
  · have h' : (m : Int) < (n : Int) := by exact_mod_cast h
    have hneg : -(n : Int) < -(m : Int) := by omega
    rw [compare_gt_iff_gt.mpr hneg, compare_gt_iff_gt.mpr h]
  · subst h
    exact (compare_eq_iff_eq.mpr (rfl : (-(m : Int)) = -(m : Int))).trans
      (compare_eq_iff_eq.mpr (rfl : m = m)).symm
  · have h' : (n : Int) < (m : Int) := by exact_mod_cast h
    have hneg : -(m : Int) < -(n : Int) := by omega
    rw [compare_lt_iff_lt.mpr hneg, compare_lt_iff_lt.mpr h]


theorem cmpAbsRustModel_eq_cmpAbs {x y : BigIntModel}
    (hx : x.WellFormed) (hy : y.WellFormed) :
    cmpAbsRustModel x.limbs y.limbs = x.cmpAbs y := by
  unfold BigIntModel.cmpAbs
  exact cmpAbsRustModel_eq_compare_limbVal hx.1 hy.1 hx.2 hy.2

theorem cmpSignedModel_eq_compare_value {x y : BigIntModel}
    (hx : x.WellFormed) (hy : y.WellFormed) :
    cmpSignedModel x y = compare x.value y.value := by
  cases hxn : x.neg <;> cases hyn : y.neg
  · -- 非负与非负
    have hcond : ¬ (x.neg ≠ y.neg) := by simp [hxn, hyn]
    unfold cmpSignedModel
    rw [if_neg hcond]
    simp only [hxn, hyn, Bool.false_eq_true, if_false]
    rw [cmpAbsRustModel_eq_compare_limbVal hx.1 hy.1 hx.2 hy.2]
    simp [BigIntModel.value, hxn, hyn, compare_int_natCast]
  · -- 非负与负：x = +m, y = -n
    have hcond : x.neg ≠ y.neg := by simp [hxn, hyn]
    unfold cmpSignedModel
    rw [if_pos hcond]
    by_cases hzero : x.limbs = [] ∧ y.limbs = []
    · rw [if_pos hzero]
      obtain ⟨hxl, hyl⟩ := hzero
      have hxv : x.value = 0 := by simp [BigIntModel.value, hxn, hxl, limbVal]
      have hyv : y.value = 0 := by simp [BigIntModel.value, hyn, hyl, limbVal]
      rw [hxv, hyv]
      simp
    · rw [if_neg hzero]
      simp only [hxn, Bool.false_eq_true, if_false]
      have hpos : 0 < limbVal x.limbs ∨ 0 < limbVal y.limbs := by
        by_cases hxl : x.limbs = []
        · right
          have hyl : y.limbs ≠ [] := fun h => hzero ⟨hxl, h⟩
          exact limbVal_pos_of_canonical_nonempty hy.2 hyl
        · left
          exact limbVal_pos_of_canonical_nonempty hx.2 hxl
      have hgt : -(limbVal y.limbs : Int) < (limbVal x.limbs : Int) := by
        have hxI : (0 : Int) ≤ (limbVal x.limbs : Int) := Int.natCast_nonneg _
        have hyI : (0 : Int) ≤ (limbVal y.limbs : Int) := Int.natCast_nonneg _
        rcases hpos with h | h
        · have : (0 : Int) < (limbVal x.limbs : Int) := by exact_mod_cast h
          omega
        · have : (0 : Int) < (limbVal y.limbs : Int) := by exact_mod_cast h
          omega
      have hcmpgt : compare x.value y.value = .gt := by
        have hv : y.value < x.value := by
          simpa [BigIntModel.value, hxn, hyn] using hgt
        exact compare_gt_iff_gt.mpr hv
      exact hcmpgt.symm
  · -- 负与非负：x = -m, y = +n
    have hcond : x.neg ≠ y.neg := by simp [hxn, hyn]
    unfold cmpSignedModel
    rw [if_pos hcond]
    by_cases hzero : x.limbs = [] ∧ y.limbs = []
    · rw [if_pos hzero]
      obtain ⟨hxl, hyl⟩ := hzero
      have hxv : x.value = 0 := by simp [BigIntModel.value, hxn, hxl, limbVal]
      have hyv : y.value = 0 := by simp [BigIntModel.value, hyn, hyl, limbVal]
      rw [hxv, hyv]
      simp
    · rw [if_neg hzero]
      simp only [hxn, if_true]
      have hpos : 0 < limbVal x.limbs ∨ 0 < limbVal y.limbs := by
        by_cases hxl : x.limbs = []
        · right
          have hyl : y.limbs ≠ [] := fun h => hzero ⟨hxl, h⟩
          exact limbVal_pos_of_canonical_nonempty hy.2 hyl
        · left
          exact limbVal_pos_of_canonical_nonempty hx.2 hxl
      have hlt : -(limbVal x.limbs : Int) < (limbVal y.limbs : Int) := by
        have hxI : (0 : Int) ≤ (limbVal x.limbs : Int) := Int.natCast_nonneg _
        have hyI : (0 : Int) ≤ (limbVal y.limbs : Int) := Int.natCast_nonneg _
        rcases hpos with h | h
        · have : (0 : Int) < (limbVal x.limbs : Int) := by exact_mod_cast h
          omega
        · have : (0 : Int) < (limbVal y.limbs : Int) := by exact_mod_cast h
          omega
      have hcmplt : compare x.value y.value = .lt := by
        have hv : x.value < y.value := by
          simpa [BigIntModel.value, hxn, hyn] using hlt
        exact compare_lt_iff_lt.mpr hv
      exact hcmplt.symm
  · -- 负与负：x = -m, y = -n，Rust 调用 other.cmp_abs(self)
    have hcond : ¬ (x.neg ≠ y.neg) := by simp [hxn, hyn]
    unfold cmpSignedModel
    rw [if_neg hcond]
    simp only [hxn, if_true]
    rw [cmpAbsRustModel_eq_compare_limbVal hy.1 hx.1 hy.2 hx.2]
    have hxval : x.value = -(limbVal x.limbs : Int) := by simp [BigIntModel.value, hxn]
    have hyval : y.value = -(limbVal y.limbs : Int) := by simp [BigIntModel.value, hyn]
    rw [hxval, hyval]
    simpa using (compare_int_neg_natCast (limbVal x.limbs) (limbVal y.limbs)).symm

theorem leModel_eq_true_iff {x y : BigIntModel}
    (hx : x.WellFormed) (hy : y.WellFormed) :
    leModel x y = true ↔ x.value ≤ y.value := by
  unfold leModel
  rw [cmpSignedModel_eq_compare_value hx hy]
  cases h : compare x.value y.value with
  | lt =>
      have hle : x.value ≤ y.value := le_of_lt (compare_lt_iff_lt.mp h)
      simp [hle]
  | eq =>
      have hle : x.value ≤ y.value := le_of_eq (compare_eq_iff_eq.mp h)
      simp [hle]
  | gt =>
      have hnot : ¬ x.value ≤ y.value := not_le.mpr (compare_gt_iff_gt.mp h)
      simp [hnot]

end Fir
