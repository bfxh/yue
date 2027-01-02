module

public import Fir.RatioBigInt

set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false

/-!
`BigInt` 有符号加法/减法的控制流与规范形模型。

本文件补上 `Fir/RatioBigInt.lean` 的剩余边界：

* `limbsCanonical` 描述去掉最高端零肢的规范形，证明 `trimZeros` 与 `digitsOf` 都产生规范形；
* 证明规范形且肢落在 `u32` 内的数满足长度单调性
  `length_le_of_limbVal_le`（绝对值大者肢数不会更少），这是 Rust `sub_mag(a,b)` 前置条件的来源；
* `BigIntModel.add` 镜像 `BigInt::add` 的同号直接相加、异号按绝对值比较后相减分派；
  `bigIntModel_value_add` 证明结果值等于两操作数值之和；
* `BigIntModel.sub` 建模为 `add(other.negated())`，并推出
  `bigIntModel_value_sub`。

模型把 Rust `cmp_abs` 的长度/逆序字典序比较抽象为规范形上的 `limbVal` 数值比较；
两者的等价性由本文件的规范形长度引理保证（`cmp_abs` 的逐迭代器比较本身未单独建模）。
-/

@[expose] public section

noncomputable section

namespace Fir

/-- 最高端肢非零（空列表也规范），即 `trimZeros` 之后的形状。 -/
def limbsCanonical : List Nat → Prop
  | [] => True
  | x :: [] => x ≠ 0
  | _ :: y :: ys => limbsCanonical (y :: ys)

theorem limbsCanonical_nil : limbsCanonical [] := trivial

theorem limbsCanonical_single {x : Nat} : limbsCanonical [x] ↔ x ≠ 0 := Iff.rfl

theorem limbsCanonical_cons_cons {x y : Nat} {ys : List Nat} :
    limbsCanonical (x :: y :: ys) ↔ limbsCanonical (y :: ys) := Iff.rfl

theorem limbsCanonical_trimZeros (ls : List Nat) : limbsCanonical (trimZeros ls) := by
  induction ls with
  | nil => trivial
  | cons x xs ih =>
      cases htrim : trimZeros xs with
      | nil =>
          unfold trimZeros
          rw [htrim]
          by_cases hx : x = 0
          · simp [hx, limbsCanonical]
          · simp [hx, limbsCanonical]
      | cons z zs =>
          unfold trimZeros
          rw [htrim]
          have h' : limbsCanonical (trimZeros xs) := ih
          rw [htrim] at h'
          exact limbsCanonical_cons_cons.mpr h'

theorem limbsCanonical_digitsOf (n : Nat) : limbsCanonical (digitsOf n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      rw [digitsOf]
      split
      · rename_i hn
        simp [hn, limbsCanonical]
      · rename_i hn
        have hpos : 0 < n := Nat.pos_of_ne_zero hn
        have hlt : n / bigBase < n := Nat.div_lt_self hpos bigBase_gt_one
        cases hqd : digitsOf (n / bigBase) with
        | cons z zs =>
            have hqcan : limbsCanonical (digitsOf (n / bigBase)) := ih (n / bigBase) hlt
            rw [hqd] at hqcan
            exact limbsCanonical_cons_cons.mpr hqcan
        | nil =>
            have hv := limbVal_digitsOf (n / bigBase)
            rw [hqd] at hv
            have hqzero : n / bigBase = 0 := by
              simpa [limbVal] using hv.symm
            have hdm := Nat.div_add_mod n bigBase
            rw [hqzero] at hdm
            have hmod_eq : n % bigBase = n := by omega
            show n % bigBase ≠ 0
            omega

theorem limbVal_lt_pow_base {ls : List Nat} (h : limbsLtBase ls) :
    limbVal ls < bigBase ^ ls.length := by
  induction ls with
  | nil => simp [limbVal]
  | cons x xs ih =>
      have hx : x < bigBase := h x (by simp)
      have hxs : limbsLtBase xs := fun y hy => h y (by simp [hy])
      have ih' := ih hxs
      simp only [List.length_cons]
      calc
        x + bigBase * limbVal xs < bigBase + bigBase * limbVal xs :=
          Nat.add_lt_add_right hx _
        _ = bigBase * (1 + limbVal xs) := by ring
        _ ≤ bigBase * bigBase ^ xs.length :=
          Nat.mul_le_mul_left bigBase (by omega)
        _ = bigBase ^ (xs.length + 1) := by rw [Nat.pow_succ, Nat.mul_comm]

theorem limbVal_ge_pow_pred {ls : List Nat}
    (hcan : limbsCanonical ls) (hne : ls ≠ []) :
    bigBase ^ (ls.length - 1) ≤ limbVal ls := by
  induction ls with
  | nil => exact (hne rfl).elim
  | cons x xs ih =>
      cases xs with
      | nil =>
          have hx : x ≠ 0 := hcan
          simp only [limbVal, List.length_singleton, Nat.sub_self, Nat.pow_zero]
          omega
      | cons y ys =>
          have hcan' : limbsCanonical (y :: ys) := limbsCanonical_cons_cons.mp hcan
          have hne' : (y :: ys) ≠ [] := by simp
          have ih' := ih hcan' hne'
          have hlen : List.length (x :: y :: ys) - 1 =
              (List.length (y :: ys) - 1) + 1 := by simp
          rw [hlen, Nat.pow_succ, Nat.mul_comm (bigBase ^ (List.length (y :: ys) - 1)) bigBase]
          have hmul := Nat.mul_le_mul_left bigBase ih'
          change bigBase * bigBase ^ (List.length (y :: ys) - 1) ≤
            x + bigBase * limbVal (y :: ys)
          omega

theorem length_le_of_limbVal_le {a b : List Nat}
    (ha : limbsLtBase a) (hbc : limbsCanonical b)
    (hval : limbVal b ≤ limbVal a) : b.length ≤ a.length := by
  by_cases hb : b = []
  · simp [hb]
  · have hlow := limbVal_ge_pow_pred hbc hb
    have hhigh := limbVal_lt_pow_base ha
    have hltpow : bigBase ^ (b.length - 1) < bigBase ^ a.length :=
      lt_of_le_of_lt (le_trans hlow hval) hhigh
    by_contra hnot
    have hle : a.length ≤ b.length - 1 := by omega
    have hpowle : bigBase ^ a.length ≤ bigBase ^ (b.length - 1) :=
      Nat.pow_le_pow_right bigBase_pos hle
    omega


/-- 规范形且肢受限时的无符号减法值：由长度单调性自动满足 `sub_mag` 的长度前提。 -/
theorem subMagModel_value_of_le {a b : List Nat}
    (ha : limbsLtBase a) (hb : limbsLtBase b) (hbc : limbsCanonical b)
    (hle : limbVal b ≤ limbVal a) :
    limbVal (subMagModel a b) = limbVal a - limbVal b := by
  exact limbVal_subMagModel (length_le_of_limbVal_le ha hbc hle) ha hb hle

private theorem int_cast_sub_nat {m n : Nat} (h : n ≤ m) :
    ((m - n : Nat) : Int) = (m : Int) - n := by
  exact Nat.cast_sub h

/-- 语义上的绝对值比较；在规范形上等价于 Rust `cmp_abs` 的长度 + 逆序字典序比较。 -/
def BigIntModel.cmpAbs (x y : BigIntModel) : Ordering :=
  compare (limbVal x.limbs) (limbVal y.limbs)

/-- Rust `BigInt::add`：同号时零特判后做 `add_mag`；异号时比较绝对值，
    相等返回零，否则用 `sub_mag` 从大绝对值减小绝对值并保留较大者的符号。 -/
def BigIntModel.add (x y : BigIntModel) : BigIntModel :=
  if x.neg = y.neg then
    if x.limbs = [] then y
    else if y.limbs = [] then x
    else ⟨x.neg, addMagModel x.limbs y.limbs⟩
  else if limbVal x.limbs = limbVal y.limbs then BigIntModel.zero
  else if limbVal y.limbs < limbVal x.limbs then
    ⟨x.neg, subMagModel x.limbs y.limbs⟩
  else
    ⟨y.neg, subMagModel y.limbs x.limbs⟩

/-- Rust `BigInt::sub` 实现为 `self.add(&other.negated())`。 -/
def BigIntModel.sub (x y : BigIntModel) : BigIntModel :=
  x.add y.negated

theorem limbsLtBase_negated (x : BigIntModel) (h : limbsLtBase x.limbs) :
    limbsLtBase x.negated.limbs := by
  unfold BigIntModel.negated
  by_cases hl : x.limbs = []
  · simp [hl, BigIntModel.zero, limbsLtBase_nil]
  · simp [hl, h]

theorem limbsCanonical_negated (x : BigIntModel) (h : limbsCanonical x.limbs) :
    limbsCanonical x.negated.limbs := by
  unfold BigIntModel.negated
  by_cases hl : x.limbs = []
  · simp [hl, BigIntModel.zero, limbsCanonical]
  · simp [hl, h]

theorem bigIntModel_value_add (x y : BigIntModel)
    (hx : limbsLtBase x.limbs) (hy : limbsLtBase y.limbs)
    (hxc : limbsCanonical x.limbs) (hyc : limbsCanonical y.limbs) :
    (x.add y).value = x.value + y.value := by
  unfold BigIntModel.add
  by_cases hsame : x.neg = y.neg
  · rw [if_pos hsame]
    by_cases hxempty : x.limbs = []
    · rw [if_pos hxempty]
      cases hxn : x.neg <;> cases hyn : y.neg <;>
        simp_all [BigIntModel.value, limbVal]
    · rw [if_neg hxempty]
      by_cases hyempty : y.limbs = []
      · rw [if_pos hyempty]
        simp [BigIntModel.value, limbVal, hyempty, hsame]
      · rw [if_neg hyempty]
        simp only [BigIntModel.value, limbVal_addMagModel]
        cases hxn : x.neg <;> cases hyn : y.neg <;>
          simp_all <;> ring
  · rw [if_neg hsame]
    by_cases heq : limbVal x.limbs = limbVal y.limbs
    · rw [if_pos heq]
      cases hxn : x.neg <;> cases hyn : y.neg <;>
        simp_all [BigIntModel.value, BigIntModel.zero, limbVal] <;> ring
    · rw [if_neg heq]
      by_cases hgt : limbVal y.limbs < limbVal x.limbs
      · rw [if_pos hgt]
        have hle : limbVal y.limbs ≤ limbVal x.limbs := by omega
        have hsub := subMagModel_value_of_le hx hy hyc hle
        have hcast := int_cast_sub_nat hle
        simp only [BigIntModel.value]
        rw [hsub]
        cases hxn : x.neg <;> cases hyn : y.neg <;>
          simp_all [BigIntModel.value, hcast] <;> ring
      · rw [if_neg hgt]
        have hlt : limbVal x.limbs < limbVal y.limbs := by omega
        have hle : limbVal x.limbs ≤ limbVal y.limbs := by omega
        have hsub := subMagModel_value_of_le hy hx hxc hle
        have hcast := int_cast_sub_nat hle
        simp only [BigIntModel.value]
        rw [hsub]
        cases hxn : x.neg <;> cases hyn : y.neg <;>
          simp_all [BigIntModel.value, hcast] <;> ring

theorem bigIntModel_value_sub (x y : BigIntModel)
    (hx : limbsLtBase x.limbs) (hy : limbsLtBase y.limbs)
    (hxc : limbsCanonical x.limbs) (hyc : limbsCanonical y.limbs) :
    (x.sub y).value = x.value - y.value := by
  unfold BigIntModel.sub
  rw [bigIntModel_value_add x y.negated hx (limbsLtBase_negated y hy)
    hxc (limbsCanonical_negated y hyc)]
  rw [bigIntModel_value_negated]
  ring

end Fir
