module

public import Fir.RatioBigIntSigned

set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false

/-!
`BigInt` 算术结果的规范形与肢范围闭包。

`Fir/RatioBigIntSigned.lean` 证明 `add`/`sub` 的值语义时要求输入已经规范且肢落在
`u32` 内，但没有证明输出自动保持这些性质。本文件补上这个闭包：

* 证明 `addMagAux` 在规范输入与 `u32` 肢范围内输出仍规范，从而
  `limbsCanonical_addMagModel`；
* 证明 `subMagAux` 输出肢仍小于 `2^32`，从而
  `limbsLtBase_subMagModel`，并由 `trimZeros` 得到 `limbsCanonical_subMagModel`；
* 证明 `mulMagAcc`/`mulMagModel` 输出规范，`mulOne` 经 `trimZeros` 后得到
  `mulI64` 的规范形；
* 定义 `BigIntModel.WellFormed := limbsLtBase ∧ limbsCanonical`，并证明
  `zero`、`one`、`fromNat`、`fromInt`、`negated`、`abs`、`mulI64`、`mul`、`add`、`sub`
  都在该谓词下闭合。

这样带符号加减乘与构造器可以任意串联，而不再需要调用方手工维持“结果仍然规范”的前提。
-/

@[expose] public section

noncomputable section

namespace Fir

def BigIntModel.WellFormed (x : BigIntModel) : Prop :=
  limbsLtBase x.limbs ∧ limbsCanonical x.limbs

private theorem divLtBaseTwo {x y : Nat}
    (hx : x < bigBase) (hy : y < bigBase) :
    (x + y) / bigBase < bigBase := by
  apply Nat.div_lt_of_lt_mul
  rw [Nat.mul_comm]
  have hx' : x < 4294967296 := by simpa [bigBase] using hx
  have hy' : y < 4294967296 := by simpa [bigBase] using hy
  have hsum : x + y < 2 * 4294967296 := by omega
  have hle : 2 * 4294967296 ≤ 4294967296 * 4294967296 := by norm_num
  have hBB : bigBase * bigBase = 4294967296 * 4294967296 := by norm_num [bigBase]
  rw [hBB]
  exact Nat.lt_of_lt_of_le hsum hle

private theorem divLtBaseThree {x y c : Nat}
    (hx : x < bigBase) (hy : y < bigBase) (hc : c < bigBase) :
    (x + y + c) / bigBase < bigBase := by
  apply Nat.div_lt_of_lt_mul
  rw [Nat.mul_comm]
  have hx' : x < 4294967296 := by simpa [bigBase] using hx
  have hy' : y < 4294967296 := by simpa [bigBase] using hy
  have hc' : c < 4294967296 := by simpa [bigBase] using hc
  have hsum : x + y + c < 3 * 4294967296 := by omega
  have hle : 3 * 4294967296 ≤ 4294967296 * 4294967296 := by norm_num
  have hBB : bigBase * bigBase = 4294967296 * 4294967296 := by norm_num [bigBase]
  rw [hBB]
  exact Nat.lt_of_lt_of_le hsum hle

private theorem limbsCanonical_of_cons {x : Nat} {xs : List Nat}
    (hx : xs = [] → x ≠ 0) (hxs : limbsCanonical xs) :
    limbsCanonical (x :: xs) := by
  cases xs with
  | nil => exact hx rfl
  | cons y ys => exact hxs

private theorem length_addMagAux_left' (a b : List Nat) (c : Nat) :
    a.length ≤ (addMagAux a b c).length := by
  induction a generalizing b c with
  | nil =>
      cases b with
      | nil => by_cases hc : c = 0 <;> simp [addMagAux, hc]
      | cons y ys => simp [addMagAux]
  | cons x xs ih =>
      cases b with
      | nil =>
          simp only [addMagAux, List.length_cons]
          exact Nat.succ_le_succ (ih [] ((x + c) / bigBase))
      | cons y ys =>
          simp only [addMagAux, List.length_cons]
          exact Nat.succ_le_succ (ih ys ((x + y + c) / bigBase))

private theorem length_addMagAux_right (a b : List Nat) (c : Nat) :
    b.length ≤ (addMagAux a b c).length := by
  induction b generalizing a c with
  | nil =>
      cases a with
      | nil => by_cases hc : c = 0 <;> simp [addMagAux, hc]
      | cons x xs => simp [addMagAux]
  | cons y ys ih =>
      cases a with
      | nil =>
          simp only [addMagAux, List.length_cons]
          exact Nat.succ_le_succ (ih [] ((y + c) / bigBase))
      | cons x xs =>
          simp only [addMagAux, List.length_cons]
          exact Nat.succ_le_succ (ih xs ((x + y + c) / bigBase))

private theorem limbsCanonical_addMagAux_nil (b : List Nat) (c : Nat)
    (hbc : limbsCanonical b) (hbl : limbsLtBase b) (hc : c < bigBase) :
    limbsCanonical (addMagAux [] b c) := by
  induction b generalizing c with
  | nil =>
      by_cases hc0 : c = 0
      · simp [addMagAux, hc0, limbsCanonical]
      · have hcne : c ≠ 0 := hc0
        simp [addMagAux, hc0, limbsCanonical, hcne]
  | cons y ys ih =>
      have hy : y < bigBase := hbl y (List.mem_cons_self ..)
      have hys : limbsLtBase ys := fun z hz => hbl z (List.mem_cons_of_mem y hz)
      have hcans : limbsCanonical ys := by
        cases ys with
        | nil => trivial
        | cons z zs => exact limbsCanonical_cons_cons.mp hbc
      have hcarry : (y + c) / bigBase < bigBase := divLtBaseTwo hy hc
      simp only [addMagAux]
      apply limbsCanonical_of_cons
      · intro htail
        have hlen0 : ys.length = 0 := by
          have hlen := length_addMagAux_right [] ys ((y + c) / bigBase)
          rw [htail] at hlen
          simpa using hlen
        have hysnil : ys = [] := List.length_eq_zero_iff.mp hlen0
        subst hysnil
        have hy0 : y ≠ 0 := by simpa [limbsCanonical] using hbc
        have hcarry0 : (y + c) / bigBase = 0 := by
          unfold addMagAux at htail
          by_contra hne
          simp [hne] at htail
        have hlt : y + c < bigBase := (Nat.div_eq_zero_iff.mp hcarry0).resolve_left (by omega)
        rw [Nat.mod_eq_of_lt hlt]
        omega
      · exact ih ((y + c) / bigBase) hcans hys hcarry

theorem limbsCanonical_addMagAux {a b : List Nat} {c : Nat}
    (hac : limbsCanonical a) (hbc : limbsCanonical b)
    (hal : limbsLtBase a) (hbl : limbsLtBase b) (hc : c < bigBase) :
    limbsCanonical (addMagAux a b c) := by
  induction a generalizing b c with
  | nil => exact limbsCanonical_addMagAux_nil b c hbc hbl hc
  | cons x xs ih =>
      have hx : x < bigBase := hal x (List.mem_cons_self ..)
      have hxs : limbsLtBase xs := fun z hz => hal z (List.mem_cons_of_mem x hz)
      have hcans : limbsCanonical xs := by
        cases xs with
        | nil => trivial
        | cons z zs => exact limbsCanonical_cons_cons.mp hac
      cases b with
      | nil =>
          have hcarry : (x + c) / bigBase < bigBase := divLtBaseTwo hx hc
          simp only [addMagAux]
          apply limbsCanonical_of_cons
          · intro htail
            have hlen0 : xs.length = 0 := by
              have hlen := length_addMagAux_left' xs [] ((x + c) / bigBase)
              rw [htail] at hlen
              simpa using hlen
            have hxsnil : xs = [] := List.length_eq_zero_iff.mp hlen0
            subst hxsnil
            have hx0 : x ≠ 0 := by simpa [limbsCanonical] using hac
            have hcarry0 : (x + c) / bigBase = 0 := by
              unfold addMagAux at htail
              by_contra hne
              simp [hne] at htail
            have hlt : x + c < bigBase := (Nat.div_eq_zero_iff.mp hcarry0).resolve_left (by omega)
            rw [Nat.mod_eq_of_lt hlt]
            omega
          · exact ih (b := []) (c := (x + c) / bigBase) hcans limbsCanonical_nil hxs limbsLtBase_nil hcarry
      | cons y ys =>
          have hy : y < bigBase := hbl y (List.mem_cons_self ..)
          have hys : limbsLtBase ys := fun z hz => hbl z (List.mem_cons_of_mem y hz)
          have hcansy : limbsCanonical ys := by
            cases ys with
            | nil => trivial
            | cons z zs => exact limbsCanonical_cons_cons.mp hbc
          have hcarry : (x + y + c) / bigBase < bigBase := divLtBaseThree hx hy hc
          simp only [addMagAux]
          apply limbsCanonical_of_cons
          · intro htail
            have hxslen : xs.length = 0 := by
              have hlen := length_addMagAux_left' xs ys ((x + y + c) / bigBase)
              rw [htail] at hlen
              simpa using hlen
            have hyslen : ys.length = 0 := by
              have hlenr := length_addMagAux_right xs ys ((x + y + c) / bigBase)
              rw [htail] at hlenr
              simpa using hlenr
            have hxsnil : xs = [] := List.length_eq_zero_iff.mp hxslen
            have hysnil : ys = [] := List.length_eq_zero_iff.mp hyslen
            subst hxsnil
            subst hysnil
            have hx0 : x ≠ 0 := by simpa [limbsCanonical] using hac
            have hy0 : y ≠ 0 := by simpa [limbsCanonical] using hbc
            have hcarry0 : (x + y + c) / bigBase = 0 := by
              unfold addMagAux at htail
              by_contra hne
              simp [hne] at htail
            have hlt : x + y + c < bigBase :=
              (Nat.div_eq_zero_iff.mp hcarry0).resolve_left (by omega)
            rw [Nat.mod_eq_of_lt hlt]
            omega
          · exact ih (b := ys) (c := (x + y + c) / bigBase) hcans hcansy hxs hys hcarry

theorem limbsCanonical_addMagModel {a b : List Nat}
    (hac : limbsCanonical a) (hbc : limbsCanonical b)
    (hal : limbsLtBase a) (hbl : limbsLtBase b) :
    limbsCanonical (addMagModel a b) := by
  unfold addMagModel
  exact limbsCanonical_addMagAux hac hbc hal hbl (by norm_num [bigBase])

theorem limbsLtBase_subMagAux {a b : List Nat} {borrow : Nat}
    (ha : limbsLtBase a) (hb : limbsLtBase b) (hborrow : borrow ≤ 1) :
    limbsLtBase (subMagAux a b borrow) := by
  induction a generalizing b borrow with
  | nil => exact limbsLtBase_nil
  | cons x xs ih =>
      have hx : x < bigBase := ha x (List.mem_cons_self ..)
      have hxs : limbsLtBase xs := fun z hz => ha z (List.mem_cons_of_mem x hz)
      have hx' : x < 4294967296 := by simpa [bigBase] using hx
      have hB : bigBase = 4294967296 := by norm_num [bigBase]
      cases b with
      | nil =>
          simp only [subMagAux]
          split_ifs with hle
          · apply limbsLtBase_cons
            · omega
            · exact ih hxs limbsLtBase_nil (by omega)
          · apply limbsLtBase_cons
            · omega
            · exact ih hxs limbsLtBase_nil (by omega)
      | cons y ys =>
          have hy : y < bigBase := hb y (List.mem_cons_self ..)
          have hys : limbsLtBase ys := fun z hz => hb z (List.mem_cons_of_mem y hz)
          have hy' : y < 4294967296 := by simpa [bigBase] using hy
          simp only [subMagAux]
          split_ifs with hle
          · apply limbsLtBase_cons
            · omega
            · exact ih hxs hys (by omega)
          · apply limbsLtBase_cons
            · omega
            · exact ih hxs hys (by omega)

theorem limbsLtBase_subMagModel {a b : List Nat}
    (ha : limbsLtBase a) (hb : limbsLtBase b) :
    limbsLtBase (subMagModel a b) := by
  unfold subMagModel
  exact limbsLtBase_trimZeros (limbsLtBase_subMagAux ha hb (by omega))

theorem limbsCanonical_subMagModel (a b : List Nat) :
    limbsCanonical (subMagModel a b) := by
  unfold subMagModel
  exact limbsCanonical_trimZeros (subMagAux a b 0)

theorem limbsCanonical_mulMagAcc (b : List Nat) (i : Nat) (acc a : List Nat) :
    limbsCanonical (mulMagAcc b i acc a) := by
  induction a generalizing i acc with
  | nil => exact limbsCanonical_trimZeros acc
  | cons x xs ih =>
      exact ih (i + 1) (addShifted acc i (mulOne x b 0))

theorem limbsCanonical_mulMagModel (a b : List Nat) :
    limbsCanonical (mulMagModel a b) := by
  unfold mulMagModel
  exact limbsCanonical_mulMagAcc b 0 (List.replicate (a.length + b.length) 0) a

theorem bigIntModel_wellFormed_zero : BigIntModel.zero.WellFormed :=
  ⟨limbsLtBase_nil, limbsCanonical_nil⟩

theorem bigIntModel_wellFormed_one : BigIntModel.one.WellFormed := by
  refine ⟨?_, ?_⟩
  · exact limbsLtBase_cons (by norm_num [bigBase]) limbsLtBase_nil
  · change limbsCanonical [1]
    simp [limbsCanonical]

theorem bigIntModel_wellFormed_fromNat (n : Nat) :
    (BigIntModel.fromNat n).WellFormed :=
  ⟨limbsLtBase_digitsOf n, limbsCanonical_digitsOf n⟩

theorem bigIntModel_wellFormed_fromInt (z : Int) :
    (BigIntModel.fromInt z).WellFormed := by
  cases z with
  | ofNat n => exact bigIntModel_wellFormed_fromNat n
  | negSucc n =>
      simp only [BigIntModel.fromInt]
      exact ⟨limbsLtBase_digitsOf (n + 1), limbsCanonical_digitsOf (n + 1)⟩

theorem bigIntModel_wellFormed_negated {x : BigIntModel}
    (hx : x.WellFormed) : x.negated.WellFormed :=
  ⟨limbsLtBase_negated x hx.1, limbsCanonical_negated x hx.2⟩

theorem bigIntModel_wellFormed_abs {x : BigIntModel}
    (hx : x.WellFormed) : x.abs.WellFormed := by
  unfold BigIntModel.abs
  split_ifs
  · exact bigIntModel_wellFormed_negated hx
  · exact hx

theorem bigIntModel_wellFormed_mulI64 {x : BigIntModel} (factor : Int)
    (_hx : x.WellFormed) : (x.mulI64 factor).WellFormed := by
  unfold BigIntModel.mulI64
  split_ifs with h hneg
  · exact bigIntModel_wellFormed_zero
  · exact ⟨limbsLtBase_trimZeros (limbsLtBase_mulOne factor.natAbs x.limbs 0),
      limbsCanonical_trimZeros _⟩
  · exact ⟨limbsLtBase_trimZeros (limbsLtBase_mulOne factor.natAbs x.limbs 0),
      limbsCanonical_trimZeros _⟩

theorem bigIntModel_wellFormed_mul {x y : BigIntModel}
    (_hx : x.WellFormed) (_hy : y.WellFormed) : (x.mul y).WellFormed := by
  unfold BigIntModel.mul
  split_ifs with h
  · exact bigIntModel_wellFormed_zero
  · exact ⟨limbsLtBase_mulMagModel x.limbs y.limbs,
      limbsCanonical_mulMagModel x.limbs y.limbs⟩

theorem bigIntModel_wellFormed_add {x y : BigIntModel}
    (hx : x.WellFormed) (hy : y.WellFormed) : (x.add y).WellFormed := by
  unfold BigIntModel.add
  split_ifs with hsame hxempty hyempty heq hgt
  · exact hy
  · exact hx
  · exact ⟨limbsLtBase_addMagModel hx.1 hy.1,
      limbsCanonical_addMagModel hx.2 hy.2 hx.1 hy.1⟩
  · exact bigIntModel_wellFormed_zero
  · exact ⟨limbsLtBase_subMagModel hx.1 hy.1,
      limbsCanonical_subMagModel x.limbs y.limbs⟩
  · exact ⟨limbsLtBase_subMagModel hy.1 hx.1,
      limbsCanonical_subMagModel y.limbs x.limbs⟩

theorem bigIntModel_wellFormed_sub {x y : BigIntModel}
    (hx : x.WellFormed) (hy : y.WellFormed) : (x.sub y).WellFormed := by
  unfold BigIntModel.sub
  exact bigIntModel_wellFormed_add hx (bigIntModel_wellFormed_negated hy)

end Fir
