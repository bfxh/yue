module

public import Fir.RatioPreparedPower

set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false

/-!
Rust `cert.rs` 自定义任意精度整数 `BigInt` 的小端 32 位肢（limb）算术模型。

本文件把 `BigInt::{from_i128, add_mag, sub_mag, mul_mag, mul_i64, mul, negated, abs}` 的
逐肢运算建模为 `List Nat` 上的小端 base-`2^32` 表示：

* `limbVal` 给出小端肢列表的精确自然数值；`digitsOf` 对应 `from_u64`/`from_i64`/
  `from_i128` 与乘法的进位展开；
* `addMagAux`、`subMagAux`、`mulOne`、`mulMagModel` 分别镜像 `add_mag`、`sub_mag` 的
  借位循环、`mul_i64` 的逐肢乘进位循环与 `mul_mag` 的学校式逐行累加；
* `BigIntModel` 把符号位与肢列表组合为整数值 `Int`，并证明 `fromI128`、`negated`、
  `abs`、`mulI64`、`mul` 的值语义与对应的整数运算一致。

模型不抽取 Rust 的 `Vec` 分配或 `u32`/`u64`/`u128` 截断；所有肢上的运算以自然数
`div`/`mod 2^32` 表达，进位/借位分支与 Rust 源码逐分支一致。
-/

@[expose] public section

noncomputable section

namespace Fir

/-- 肢基数 `2^32`，对应 Rust `u32` 的取值上界。 -/
def bigBase : Nat := 2 ^ 32

theorem bigBase_pos : 0 < bigBase := by norm_num [bigBase]

theorem bigBase_gt_one : 1 < bigBase := by norm_num [bigBase]

/-- 小端肢列表的值：`[a0, a1, ...]` 表示 `a0 + B * (a1 + B * ...)`。 -/
def limbVal : List Nat → Nat
  | [] => 0
  | x :: xs => x + bigBase * limbVal xs

/-- 每个肢都落在 `u32` 范围内：`0 ≤ x < 2^32`。 -/
def limbsLtBase (ls : List Nat) : Prop :=
  ∀ x ∈ ls, x < bigBase

theorem limbsLtBase_nil : limbsLtBase [] := by
  intro x hx
  simp at hx

theorem limbsLtBase_cons {x : Nat} {xs : List Nat} (hx : x < bigBase)
    (hxs : limbsLtBase xs) : limbsLtBase (x :: xs) := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl | hy'
  · exact hx
  · exact hxs y hy'

theorem limbVal_append (xs ys : List Nat) :
    limbVal (xs ++ ys) = limbVal xs + bigBase ^ xs.length * limbVal ys := by
  induction xs with
  | nil => simp [limbVal]
  | cons x xs ih =>
      simp [limbVal, ih, Nat.pow_succ]
      ring

private theorem mod_add_div_nat (t : Nat) :
    t % bigBase + bigBase * (t / bigBase) = t := by
  have h := Nat.div_add_mod t bigBase
  omega

/-- 非零自然数的 base-`2^32` 小端展开（不含前导零肢）。 -/
def digitsOf (n : Nat) : List Nat :=
  if h : n = 0 then []
  else n % bigBase :: digitsOf (n / bigBase)
termination_by n
decreasing_by
  exact Nat.div_lt_self (Nat.pos_of_ne_zero h) bigBase_gt_one

theorem limbVal_digitsOf (n : Nat) : limbVal (digitsOf n) = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      rw [digitsOf]
      split
      · rename_i hn
        simp [hn, limbVal]
      · rename_i hn
        have hpos : 0 < n := Nat.pos_of_ne_zero hn
        have hlt : n / bigBase < n := Nat.div_lt_self hpos bigBase_gt_one
        simp only [limbVal, ih (n / bigBase) hlt]
        rw [mod_add_div_nat]

theorem limbsLtBase_digitsOf (n : Nat) : limbsLtBase (digitsOf n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      rw [digitsOf]
      split
      · rename_i _hn
        simp [limbsLtBase_nil]
      · rename_i hn
        have hpos : 0 < n := Nat.pos_of_ne_zero hn
        have hlt : n / bigBase < n := Nat.div_lt_self hpos bigBase_gt_one
        exact limbsLtBase_cons (Nat.mod_lt n bigBase_pos) (ih (n / bigBase) hlt)

/-- 去掉最高端连续的零肢，对应 Rust 在 `sub_mag`/`mul_mag`/`mul_i64` 末尾的
    `while last == 0 { pop() }`。 -/
def trimZeros : List Nat → List Nat
  | [] => []
  | x :: xs =>
      match trimZeros xs with
      | [] => if x = 0 then [] else [x]
      | ys => x :: ys

theorem limbVal_trimZeros (ls : List Nat) : limbVal (trimZeros ls) = limbVal ls := by
  induction ls with
  | nil => rfl
  | cons x xs ih =>
      unfold trimZeros
      split
      · rename_i h
        have hx0 : limbVal xs = 0 := by
          have h1 : limbVal (trimZeros xs) = limbVal xs := ih
          rw [h] at h1
          simpa [limbVal] using h1.symm
        simp only [limbVal, hx0, Nat.mul_zero, Nat.add_zero]
        by_cases hx : x = 0
        · simp [hx, limbVal]
        · simp [hx, limbVal]
      · rename_i ys h
        simp only [h, limbVal, ih]

theorem limbsLtBase_trimZeros {ls : List Nat} (h : limbsLtBase ls) :
    limbsLtBase (trimZeros ls) := by
  induction ls with
  | nil => exact limbsLtBase_nil
  | cons x xs ih =>
      have hxlt : x < bigBase := h x (List.mem_cons_self ..)
      have htail : limbsLtBase xs := fun y hy => h y (List.mem_cons_of_mem x hy)
      have ht := ih htail
      cases htrim : trimZeros xs with
      | nil =>
          unfold trimZeros
          rw [htrim]
          by_cases hx : x = 0
          · simp [hx, limbsLtBase_nil]
          · simp only [if_neg hx]
            intro y hy
            simp only [List.mem_singleton] at hy
            subst hy
            exact hxlt
      | cons z zs =>
          unfold trimZeros
          rw [htrim]
          have ht' : limbsLtBase (z :: zs) := by simpa [htrim] using ht
          exact limbsLtBase_cons hxlt ht' 

/-- `add_mag` 的逐肢加进位循环；`c` 是当前进位。`c=0` 即 Rust `add_mag`。 -/
def addMagAux : List Nat → List Nat → Nat → List Nat
  | [], [], c => if c = 0 then [] else [c]
  | [], y :: ys, c =>
      let t := y + c
      t % bigBase :: addMagAux [] ys (t / bigBase)
  | x :: xs, [], c =>
      let t := x + c
      t % bigBase :: addMagAux xs [] (t / bigBase)
  | x :: xs, y :: ys, c =>
      let t := x + y + c
      t % bigBase :: addMagAux xs ys (t / bigBase)

private theorem limbVal_addMagNil (ys : List Nat) (c : Nat) :
    limbVal (addMagAux [] ys c) = limbVal ys + c := by
  induction ys generalizing c with
  | nil =>
      by_cases hc : c = 0
      · simp [addMagAux, hc, limbVal]
      · simp [addMagAux, hc, limbVal]
  | cons y ys ih =>
      simp only [addMagAux, limbVal, ih]
      rw [Nat.mul_add]
      calc
        (y + c) % bigBase + (bigBase * limbVal ys + bigBase * ((y + c) / bigBase))
            = ((y + c) % bigBase + bigBase * ((y + c) / bigBase)) +
                bigBase * limbVal ys := by ac_rfl
        _ = (y + c) + bigBase * limbVal ys := by rw [mod_add_div_nat]
        _ = y + bigBase * limbVal ys + c := by ring

theorem limbVal_addMagAux (a b : List Nat) (c : Nat) :
    limbVal (addMagAux a b c) = limbVal a + limbVal b + c := by
  induction a generalizing b c with
  | nil =>
      simpa [limbVal] using limbVal_addMagNil b c
  | cons x xs ih =>
      cases b with
      | nil =>
          simp only [addMagAux, limbVal]
          rw [show limbVal (addMagAux xs [] ((x + c) / bigBase)) =
              limbVal xs + ((x + c) / bigBase) by
            simpa [limbVal] using ih [] ((x + c) / bigBase)]
          rw [Nat.mul_add]
          calc
            (x + c) % bigBase + (bigBase * limbVal xs + bigBase * ((x + c) / bigBase))
                = ((x + c) % bigBase + bigBase * ((x + c) / bigBase)) +
                    bigBase * limbVal xs := by ac_rfl
            _ = (x + c) + bigBase * limbVal xs := by rw [mod_add_div_nat]
            _ = x + bigBase * limbVal xs + 0 + c := by omega
      | cons y ys =>
          simp only [addMagAux, limbVal]
          rw [show limbVal (addMagAux xs ys ((x + y + c) / bigBase)) =
              limbVal xs + limbVal ys + ((x + y + c) / bigBase) by
            exact ih ys ((x + y + c) / bigBase)]
          rw [Nat.mul_add, Nat.mul_add]
          calc
            (x + y + c) % bigBase +
                ((bigBase * limbVal xs + bigBase * limbVal ys) +
                  bigBase * ((x + y + c) / bigBase))
                = ((x + y + c) % bigBase + bigBase * ((x + y + c) / bigBase)) +
                    bigBase * limbVal xs + bigBase * limbVal ys := by ac_rfl
            _ = (x + y + c) + bigBase * limbVal xs + bigBase * limbVal ys := by
              rw [mod_add_div_nat]
            _ = (x + bigBase * limbVal xs) + (y + bigBase * limbVal ys) + c := by ring

/-- Rust `BigInt::add_mag(a, b)`（无符号绝对值相加）。 -/
def addMagModel (a b : List Nat) : List Nat :=
  addMagAux a b 0

theorem limbVal_addMagModel (a b : List Nat) :
    limbVal (addMagModel a b) = limbVal a + limbVal b := by
  unfold addMagModel
  rw [limbVal_addMagAux]
  omega

private theorem div_lt_base_of_sums {x y c : Nat}
    (hx : x < bigBase) (hy : y < bigBase) (hc : c < bigBase) :
    (x + y + c) / bigBase < bigBase := by
  apply Nat.div_lt_of_lt_mul
  rw [Nat.mul_comm]
  have hx' : x < 4294967296 := by simpa [bigBase] using hx
  have hy' : y < 4294967296 := by simpa [bigBase] using hy
  have hc' : c < 4294967296 := by simpa [bigBase] using hc
  have hsum : x + y + c < 3 * 4294967296 := by omega
  have hle : 3 * 4294967296 ≤ 4294967296 * 4294967296 := by norm_num
  have : bigBase * bigBase = 4294967296 * 4294967296 := by norm_num [bigBase]
  rw [this]
  exact Nat.lt_of_lt_of_le hsum hle

private theorem div_lt_base_of_two {x y : Nat}
    (hx : x < bigBase) (hy : y < bigBase) :
    (x + y) / bigBase < bigBase := by
  apply Nat.div_lt_of_lt_mul
  rw [Nat.mul_comm]
  have hx' : x < 4294967296 := by simpa [bigBase] using hx
  have hy' : y < 4294967296 := by simpa [bigBase] using hy
  have hsum : x + y < 2 * 4294967296 := by omega
  have hle : 2 * 4294967296 ≤ 4294967296 * 4294967296 := by norm_num
  have : bigBase * bigBase = 4294967296 * 4294967296 := by norm_num [bigBase]
  rw [this]
  exact Nat.lt_of_lt_of_le hsum hle

theorem limbsLtBase_addMagAux {a b : List Nat} {c : Nat}
    (ha : limbsLtBase a) (hb : limbsLtBase b) (hc : c < bigBase) :
    limbsLtBase (addMagAux a b c) := by
  induction a generalizing b c with
  | nil =>
      induction b generalizing c with
      | nil =>
          by_cases hc0 : c = 0
          · simp [addMagAux, hc0, limbsLtBase_nil]
          · simp [addMagAux, hc0, limbsLtBase_cons hc limbsLtBase_nil]
      | cons y ys ihb =>
          simp only [addMagAux]
          have hy : y < bigBase := hb y (List.mem_cons_self ..)
          have hys : limbsLtBase ys := fun z hz => hb z (List.mem_cons_of_mem y hz)
          exact limbsLtBase_cons (Nat.mod_lt _ bigBase_pos)
            (ihb (c := (y + c) / bigBase) hys (by simpa using div_lt_base_of_two (x := y) (y := c) hy hc))
  | cons x xs ih =>
      cases b with
      | nil =>
          simp only [addMagAux]
          have hx : x < bigBase := ha x (List.mem_cons_self ..)
          have hxs : limbsLtBase xs := fun z hz => ha z (List.mem_cons_of_mem x hz)
          exact limbsLtBase_cons (Nat.mod_lt _ bigBase_pos)
            (ih (b := []) (c := (x + c) / bigBase) hxs limbsLtBase_nil (by simpa using div_lt_base_of_two (x := x) (y := c) hx hc))
      | cons y ys =>
          simp only [addMagAux]
          have hx : x < bigBase := ha x (List.mem_cons_self ..)
          have hy : y < bigBase := hb y (List.mem_cons_self ..)
          have hxs : limbsLtBase xs := fun z hz => ha z (List.mem_cons_of_mem x hz)
          have hys : limbsLtBase ys := fun z hz => hb z (List.mem_cons_of_mem y hz)
          exact limbsLtBase_cons (Nat.mod_lt _ bigBase_pos)
            (ih (b := ys) (c := (x + y + c) / bigBase) hxs hys (div_lt_base_of_sums hx hy hc))

theorem limbsLtBase_addMagModel {a b : List Nat}
    (ha : limbsLtBase a) (hb : limbsLtBase b) : limbsLtBase (addMagModel a b) := by
  unfold addMagModel
  exact limbsLtBase_addMagAux ha hb (by norm_num [bigBase])

/-- `sub_mag` 的逐肢借位循环。调用方保证 `a` 的绝对值不小于 `b` 且 `b` 不长于 `a`。 -/
def subMagAux : List Nat → List Nat → Nat → List Nat
  | [], _, _ => []
  | x :: xs, bs, borrow =>
      let y := match bs with | [] => 0 | y :: _ => y
      let bs' := match bs with | [] => [] | _ :: ys => ys
      if y + borrow ≤ x then
        (x - y - borrow) :: subMagAux xs bs' 0
      else
        (x + bigBase - y - borrow) :: subMagAux xs bs' 1

/-- Rust `BigInt::sub_mag(a, b)`（末尾去零）。 -/
def subMagModel (a b : List Nat) : List Nat :=
  trimZeros (subMagAux a b 0)

private theorem subMagAux_value (a b : List Nat) (borrow : Nat)
    (hb_len : b.length ≤ a.length)
    (ha_borrow : limbsLtBase a)
    (hb_borrow : limbsLtBase b)
    (hborrow : borrow ≤ 1)
    (hle : limbVal b + borrow ≤ limbVal a) :
    limbVal (subMagAux a b borrow) + limbVal b + borrow = limbVal a := by
  induction a generalizing b borrow with
  | nil =>
      cases b with
      | nil =>
          have hb0 : borrow = 0 := by simpa [limbVal] using hle
          simp [subMagAux, limbVal, hb0]
      | cons y ys => simp at hb_len
  | cons x xs ih =>
      cases b with
      | nil =>
          by_cases hx : borrow ≤ x
          · have hbranch : (0 : Nat) + borrow ≤ x := by omega
            rw [subMagAux, if_pos hbranch]
            have hrest : limbVal (subMagAux xs [] 0) = limbVal xs := by
              have h := ih (b := []) (borrow := 0) (by simp)
                (fun z hz => ha_borrow z (List.mem_cons_of_mem x hz)) limbsLtBase_nil (by omega)
                (by simp [limbVal])
              simpa [limbVal] using h
            simp only [limbVal, List.length_nil, Nat.add_zero]
            rw [hrest]
            omega
          · have hxlt : x < borrow := by omega
            have hxs_lt : limbsLtBase xs :=
              fun z hz => ha_borrow z (List.mem_cons_of_mem x hz)
            have hx0 : x = 0 := by omega
            have hb1 : borrow = 1 := by omega
            subst hx0
            subst hb1
            have hbranch : ¬ ((0 : Nat) + 1 ≤ 0) := by omega
            rw [subMagAux, if_neg hbranch]
            have hvalx : 1 ≤ limbVal xs := by
              have hle' : 1 ≤ bigBase * limbVal xs := by simpa [limbVal] using hle
              by_contra hnot
              have hzero : limbVal xs = 0 := by omega
              simp [hzero] at hle'
            have hrest : limbVal (subMagAux xs [] 1) + 1 = limbVal xs := by
              have h := ih (b := []) (borrow := 1) (by simp)
                hxs_lt limbsLtBase_nil (by omega)
                (by simpa [limbVal] using hvalx)
              simpa [limbVal] using h
            have hdig : (0 : Nat) + bigBase - 0 - 1 = bigBase - 1 := by omega
            rw [hdig]
            simp only [limbVal, Nat.add_zero, List.length_nil, Nat.zero_add]
            rw [← hrest]
            have hB : bigBase - 1 + 1 = bigBase :=
              Nat.sub_add_cancel (by norm_num [bigBase])
            rw [Nat.mul_add, Nat.mul_one]
            calc
              bigBase - 1 + bigBase * limbVal (subMagAux xs [] 1) + 1
                  = (bigBase - 1 + 1) + bigBase * limbVal (subMagAux xs [] 1) := by ac_rfl
              _ = bigBase + bigBase * limbVal (subMagAux xs [] 1) := by rw [hB]
              _ = bigBase * limbVal (subMagAux xs [] 1) + bigBase := by ac_rfl
      | cons y ys =>
          have hx : x < bigBase := ha_borrow x (List.mem_cons_self ..)
          have hy : y < bigBase := hb_borrow y (List.mem_cons_self ..)
          have hys : limbsLtBase ys := fun z hz => hb_borrow z (List.mem_cons_of_mem y hz)
          have hys_len : ys.length ≤ xs.length := by simpa using hb_len
          by_cases hle_digit : y + borrow ≤ x
          · have hbranch : (y + borrow ≤ x) := hle_digit
            rw [subMagAux, if_pos hbranch]
            have hys_le : limbVal ys ≤ limbVal xs := by
              have hle' : y + borrow + bigBase * limbVal ys ≤
                  x + bigBase * limbVal xs := by
                have h := hle
                simp only [limbVal] at h
                omega
              by_contra hnot
              have hltv : limbVal xs < limbVal ys := by omega
              have hstep : bigBase * limbVal xs + bigBase ≤ bigBase * limbVal ys := by
                have hm := Nat.mul_le_mul_left bigBase (by omega : limbVal xs + 1 ≤ limbVal ys)
                simpa [Nat.mul_add, Nat.mul_one] using hm
              omega
            have hrest : limbVal (subMagAux xs ys 0) + limbVal ys = limbVal xs := by
              have h := ih (b := ys) (borrow := 0) hys_len
                (fun z hz => ha_borrow z (List.mem_cons_of_mem x hz)) hys (by omega)
                (by simpa using hys_le)
              simpa using h
            have hdx : x - y - borrow = x - (y + borrow) := by omega
            have hv : limbVal xs = limbVal (subMagAux xs ys 0) + limbVal ys := hrest.symm
            simp only [limbVal]
            rw [hv, hdx]
            calc
              (x - (y + borrow)) + bigBase * limbVal (subMagAux xs ys 0) +
                    (y + bigBase * limbVal ys) + borrow
                  = (x - (y + borrow) + (y + borrow)) +
                      (bigBase * limbVal (subMagAux xs ys 0) +
                        bigBase * limbVal ys) := by ac_rfl
              _ = x + (bigBase * limbVal (subMagAux xs ys 0) +
                      bigBase * limbVal ys) := by rw [Nat.sub_add_cancel hle_digit]
              _ = x + bigBase * (limbVal (subMagAux xs ys 0) + limbVal ys) := by ring
          · have hlt_digit : x < y + borrow := by omega
            have hdigit_le : y + borrow ≤ bigBase := by
              have : borrow ≤ 1 := hborrow
              omega
            rw [subMagAux, if_neg hle_digit]
            have hys_borrow : limbVal ys + 1 ≤ limbVal xs := by
              have hle' : y + bigBase * limbVal ys + borrow ≤
                  x + bigBase * limbVal xs := by simpa [limbVal] using hle
              by_contra hnot
              have hxle : limbVal xs ≤ limbVal ys := by omega
              have hmul : bigBase * limbVal xs ≤ bigBase * limbVal ys :=
                Nat.mul_le_mul_left bigBase hxle
              omega
            have hrest : limbVal (subMagAux xs ys 1) + limbVal ys + 1 = limbVal xs := by
              have h := ih (b := ys) (borrow := 1) hys_len
                (fun z hz => ha_borrow z (List.mem_cons_of_mem x hz)) hys (by omega)
                (by simpa [Nat.add_comm] using hys_borrow)
              simpa [Nat.add_assoc] using h
            have hdig : x + bigBase - y - borrow = x + (bigBase - (y + borrow)) := by omega
            have hvrest : limbVal xs = limbVal (subMagAux xs ys 1) + limbVal ys + 1 := hrest.symm
            rw [hdig]
            simp only [limbVal]
            rw [hvrest]
            have hBsub : bigBase - (y + borrow) + (y + borrow) = bigBase :=
              Nat.sub_add_cancel hdigit_le
            calc
              x + (bigBase - (y + borrow)) +
                    bigBase * limbVal (subMagAux xs ys 1) +
                    (y + bigBase * limbVal ys) + borrow
                  = x + (bigBase * limbVal (subMagAux xs ys 1) +
                      bigBase * limbVal ys) +
                      (bigBase - (y + borrow) + (y + borrow)) := by ac_rfl
              _ = x + (bigBase * limbVal (subMagAux xs ys 1) +
                      bigBase * limbVal ys) + bigBase := by rw [hBsub]
              _ = x + bigBase * (limbVal (subMagAux xs ys 1) + limbVal ys + 1) := by ring

theorem limbVal_subMagModel {a b : List Nat}
    (hb_len : b.length ≤ a.length)
    (ha : limbsLtBase a)
    (hb : limbsLtBase b)
    (hle : limbVal b ≤ limbVal a) :
    limbVal (subMagModel a b) = limbVal a - limbVal b := by
  unfold subMagModel
  rw [limbVal_trimZeros]
  have h := subMagAux_value a b 0 hb_len ha hb (by omega) (by simpa using hle)
  omega


/-- 单个肢乘以 `x` 并从初始进位 `c` 开始的逐肢乘进位循环：
    `mulOne x [] c` 展开剩余进位，`mulOne x (y::ys) c` 写一个基数字并递归。 -/
def mulOne (x : Nat) : List Nat → Nat → List Nat
  | [], c => digitsOf c
  | y :: ys, c =>
      (x * y + c) % bigBase :: mulOne x ys ((x * y + c) / bigBase)

theorem limbVal_mulOne (x : Nat) (ls : List Nat) (c : Nat) :
    limbVal (mulOne x ls c) = x * limbVal ls + c := by
  induction ls generalizing c with
  | nil => simpa [mulOne, limbVal] using limbVal_digitsOf c
  | cons y ys ih =>
      simp only [mulOne, limbVal, ih]
      have hR : x * (y + bigBase * limbVal ys) + c =
          (x * y + c) + bigBase * (x * limbVal ys) := by ring
      rw [hR, Nat.mul_add]
      calc
        (x * y + c) % bigBase +
              (bigBase * (x * limbVal ys) + bigBase * ((x * y + c) / bigBase))
            = ((x * y + c) % bigBase + bigBase * ((x * y + c) / bigBase)) +
                bigBase * (x * limbVal ys) := by ac_rfl
        _ = (x * y + c) + bigBase * (x * limbVal ys) := by rw [mod_add_div_nat]

theorem limbsLtBase_mulOne (x : Nat) (ls : List Nat) (c : Nat) :
    limbsLtBase (mulOne x ls c) := by
  induction ls generalizing c with
  | nil => exact limbsLtBase_digitsOf c
  | cons y ys ih =>
      exact limbsLtBase_cons (Nat.mod_lt _ bigBase_pos) (ih ((x * y + c) / bigBase))

/-- 在 `acc` 的第 `i` 个肢位置加上 `row`（低 `i` 肢保持不变）。 -/
def addShifted (acc : List Nat) (i : Nat) (row : List Nat) : List Nat :=
  acc.take i ++ addMagModel (acc.drop i) row

private theorem length_addMagAux_left (a b : List Nat) (c : Nat) :
    a.length ≤ (addMagAux a b c).length := by
  induction a generalizing b c with
  | nil =>
      cases b with
      | nil =>
          by_cases hc : c = 0
          · simp [addMagAux, hc]
          · simp [addMagAux, hc]
      | cons y ys =>
          simp [addMagAux]
  | cons x xs ih =>
      cases b with
      | nil =>
          simp only [addMagAux, List.length_cons]
          have := ih [] ((x + c) / bigBase)
          omega
      | cons y ys =>
          simp only [addMagAux, List.length_cons]
          have := ih ys ((x + y + c) / bigBase)
          omega

theorem length_addMagModel_left (a b : List Nat) :
    a.length ≤ (addMagModel a b).length := by
  unfold addMagModel
  exact length_addMagAux_left a b 0

theorem length_addShifted (acc : List Nat) (i : Nat) (row : List Nat)
    (hi : i ≤ acc.length) :
    acc.length ≤ (addShifted acc i row).length := by
  unfold addShifted
  rw [List.length_append, List.length_take]
  have htake : min i acc.length = i := Nat.min_eq_left hi
  rw [htake]
  have hcopy := length_addMagModel_left (acc.drop i) row
  have hdrop : (acc.drop i).length = acc.length - i := by simp
  rw [hdrop] at hcopy
  omega

theorem limbVal_addShifted {acc row : List Nat} {i : Nat} (hi : i ≤ acc.length) :
    limbVal (addShifted acc i row) =
      limbVal acc + bigBase ^ i * limbVal row := by
  unfold addShifted
  have htake : (acc.take i).length = i := by
    simp [List.length_take, Nat.min_eq_left hi]
  have hsplit : limbVal acc =
      limbVal (acc.take i) + bigBase ^ i * limbVal (acc.drop i) := by
    have h := limbVal_append (acc.take i) (acc.drop i)
    rw [htake, List.take_append_drop] at h
    exact h
  rw [limbVal_append, htake, limbVal_addMagModel]
  rw [hsplit]
  ring

/-- `mul_mag` 外层次序：从最低肢开始，对每个 `x_i` 用 `mulOne x_i b 0`
    生成一行并加上 `B^i` 偏移后累加，最后去零。 -/
def mulMagAcc (b : List Nat) (i : Nat) (acc : List Nat) : List Nat → List Nat
  | [] => trimZeros acc
  | x :: xs =>
      mulMagAcc b (i + 1) (addShifted acc i (mulOne x b 0)) xs

/-- Rust `BigInt::mul_mag(a, b)` 的学校式累加模型。 -/
def mulMagModel (a b : List Nat) : List Nat :=
  mulMagAcc b 0 (List.replicate (a.length + b.length) 0) a

theorem limbVal_replicate_zero (n : Nat) : limbVal (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, limbVal, ih]

theorem limbsLtBase_replicate_zero (n : Nat) : limbsLtBase (List.replicate n 0) := by
  intro x hx
  simp only [List.mem_replicate] at hx
  obtain ⟨_, rfl⟩ := hx
  exact bigBase_pos

private theorem limbsLtBase_take {ls : List Nat} (h : limbsLtBase ls) (n : Nat) :
    limbsLtBase (ls.take n) := by
  intro x hx
  exact h x (List.mem_of_mem_take hx)

private theorem limbsLtBase_drop {ls : List Nat} (h : limbsLtBase ls) (n : Nat) :
    limbsLtBase (ls.drop n) := by
  intro x hx
  exact h x (List.mem_of_mem_drop hx)

private theorem limbsLtBase_append {a b : List Nat}
    (ha : limbsLtBase a) (hb : limbsLtBase b) : limbsLtBase (a ++ b) := by
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · exact ha x h
  · exact hb x h

theorem limbsLtBase_addShifted {acc row : List Nat} {i : Nat}
    (ha : limbsLtBase acc) (hr : limbsLtBase row) :
    limbsLtBase (addShifted acc i row) := by
  unfold addShifted
  exact limbsLtBase_append (limbsLtBase_take ha i)
    (limbsLtBase_addMagModel (limbsLtBase_drop ha i) hr)

private theorem limbVal_mulMagAcc (b : List Nat) (i : Nat) (acc a : List Nat)
    (hlen : i + a.length ≤ acc.length) :
    limbVal (mulMagAcc b i acc a) =
      limbVal acc + bigBase ^ i * (limbVal a * limbVal b) := by
  induction a generalizing i acc with
  | nil =>
      simp only [mulMagAcc, limbVal_trimZeros]
      have hzero : bigBase ^ i * (limbVal [] * limbVal b) = 0 := by simp [limbVal]
      rw [hzero, Nat.add_zero]
  | cons x xs ih =>
      have hi : i ≤ acc.length := by omega
      let row := mulOne x b 0
      have hrow : limbVal row = x * limbVal b := by
        simpa [row] using limbVal_mulOne x b 0
      have hstep := limbVal_addShifted (acc := acc) (row := row) (i := i) hi
      rw [hrow] at hstep
      have hlen1 := length_addShifted acc i row hi
      have hlen' : (i + 1) + xs.length ≤ (addShifted acc i row).length := by
        simp only [List.length_cons] at hlen
        omega
      simp only [mulMagAcc]
      rw [ih (i + 1) (addShifted acc i row) hlen']
      rw [hstep]
      simp only [limbVal, Nat.mul_add, Nat.pow_succ]
      ring

theorem limbVal_mulMagModel (a b : List Nat) :
    limbVal (mulMagModel a b) = limbVal a * limbVal b := by
  unfold mulMagModel
  have hlen : 0 + a.length ≤ (List.replicate (a.length + b.length) 0).length := by
    simp only [List.length_replicate, Nat.zero_add]
    omega
  have h := limbVal_mulMagAcc b 0 (List.replicate (a.length + b.length) 0) a hlen
  rw [h, limbVal_replicate_zero]
  simp [Nat.mul_comm]

private theorem limbsLtBase_mulMagAcc (b : List Nat) (i : Nat) (acc a : List Nat)
    (ha : limbsLtBase acc) :
    limbsLtBase (mulMagAcc b i acc a) := by
  induction a generalizing i acc with
  | nil => exact limbsLtBase_trimZeros ha
  | cons x xs ih =>
      have hrow := limbsLtBase_mulOne x b 0
      have hacc := limbsLtBase_addShifted (i := i) ha hrow
      exact ih (i + 1) (addShifted acc i (mulOne x b 0)) hacc

theorem limbsLtBase_mulMagModel (a b : List Nat) :
    limbsLtBase (mulMagModel a b) := by
  unfold mulMagModel
  exact limbsLtBase_mulMagAcc b 0 (List.replicate (a.length + b.length) 0) a
    (limbsLtBase_replicate_zero _)


/-- 带符号的任意精度整数模型：`neg` 为符号位（零值允许任一符号位，`value` 均算作 0），
    `limbs` 为小端 base-`2^32` 肢列表。 -/
structure BigIntModel where
  neg : Bool
  limbs : List Nat

def BigIntModel.value (x : BigIntModel) : Int :=
  if x.neg then -(limbVal x.limbs : Int) else (limbVal x.limbs : Int)

def BigIntModel.zero : BigIntModel := ⟨false, []⟩

def BigIntModel.one : BigIntModel := ⟨false, [1]⟩

theorem bigIntModel_value_zero : BigIntModel.zero.value = 0 := by
  simp [BigIntModel.value, BigIntModel.zero, limbVal]

theorem bigIntModel_value_one : BigIntModel.one.value = 1 := by
  simp [BigIntModel.value, BigIntModel.one, limbVal]

/-- Rust `BigInt::from_u64`/`from_u128` 的无符号构造（模型对任意 `Nat` 成立）。 -/
def BigIntModel.fromNat (n : Nat) : BigIntModel := ⟨false, digitsOf n⟩

theorem bigIntModel_value_fromNat (n : Nat) : (BigIntModel.fromNat n).value = (n : Int) := by
  simp [BigIntModel.fromNat, BigIntModel.value, limbVal_digitsOf]

/-- Rust `BigInt::from_i128`（以及 `from_i64` 的绝对值展开）：按 `Int` 构造子展开。 -/
def BigIntModel.fromInt (z : Int) : BigIntModel :=
  match z with
  | Int.ofNat n => ⟨false, digitsOf n⟩
  | Int.negSucc n => ⟨true, digitsOf (n + 1)⟩

theorem bigIntModel_value_fromInt (z : Int) : (BigIntModel.fromInt z).value = z := by
  cases z with
  | ofNat n => simp [BigIntModel.fromInt, BigIntModel.value, limbVal_digitsOf]
  | negSucc n =>
      simp [BigIntModel.fromInt, BigIntModel.value, limbVal_digitsOf, Int.negSucc_eq, Nat.cast_add]

/-- Rust `BigInt::negated`：零保持零，非零翻转符号位。 -/
def BigIntModel.negated (x : BigIntModel) : BigIntModel :=
  if x.limbs = [] then BigIntModel.zero else ⟨!x.neg, x.limbs⟩

theorem bigIntModel_value_negated (x : BigIntModel) : x.negated.value = -x.value := by
  unfold BigIntModel.negated
  by_cases hl : x.limbs = []
  · simp [hl, BigIntModel.zero, BigIntModel.value, limbVal]
  · simp only [hl, ↓reduceIte, BigIntModel.value, Bool.not_eq_true']
    cases x.neg <;> simp

/-- Rust `BigInt::abs`：符号位置为假（零保持零值）。 -/
def BigIntModel.abs (x : BigIntModel) : BigIntModel :=
  if x.neg then x.negated else x

theorem bigIntModel_value_abs (x : BigIntModel) :
    x.abs.value = if x.value < 0 then -x.value else x.value := by
  by_cases hneg : x.neg
  · have hval : x.value = -(limbVal x.limbs : Int) := by
      simp [BigIntModel.value, hneg]
    have habs : x.abs = x.negated := by
      simp [BigIntModel.abs, hneg]
    rw [habs, bigIntModel_value_negated, hval]
    by_cases hzero : (limbVal x.limbs : Int) = 0
    · simp [hzero]
    · have hnonneg : (0 : Int) ≤ (limbVal x.limbs : Int) := Int.natCast_nonneg _
      have hpos : 0 < (limbVal x.limbs : Int) := lt_of_le_of_ne hnonneg (Ne.symm hzero)
      have hlt : -(limbVal x.limbs : Int) < 0 := by omega
      simp [hlt]
  · have hval : x.value = (limbVal x.limbs : Int) := by
      simp [BigIntModel.value, hneg]
    have habs : x.abs = x := by
      simp [BigIntModel.abs, hneg]
    rw [habs, hval]
    have hnonneg : ¬ (limbVal x.limbs : Int) < 0 := by
      have := Int.natCast_nonneg (limbVal x.limbs); omega
    simp [hnonneg]

/-- Rust `BigInt::mul_i64`：因子为零或自身为零时返回零，否则肢乘以 `|factor|`
    并翻转异号符号位（末尾去零）。 -/
def BigIntModel.mulI64 (x : BigIntModel) (factor : Int) : BigIntModel :=
  if x.limbs = [] ∨ factor = 0 then BigIntModel.zero
  else if factor < 0 then
    ⟨!x.neg, trimZeros (mulOne factor.natAbs x.limbs 0)⟩
  else
    ⟨x.neg, trimZeros (mulOne factor.natAbs x.limbs 0)⟩

theorem bigIntModel_value_mulI64 (x : BigIntModel) (factor : Int) :
    (x.mulI64 factor).value = x.value * factor := by
  unfold BigIntModel.mulI64
  split_ifs with h hfneg
  · rcases h with hl | hf
    · simp [BigIntModel.value, BigIntModel.zero, hl, limbVal]
    · simp [BigIntModel.value, BigIntModel.zero, limbVal, hf]
  · have hlimbs : x.limbs ≠ [] := by tauto
    have hfactor : factor ≠ 0 := by tauto
    have hval : limbVal (trimZeros (mulOne factor.natAbs x.limbs 0)) =
        factor.natAbs * limbVal x.limbs := by
      rw [limbVal_trimZeros, limbVal_mulOne, Nat.add_zero]
    have habs : |factor| = -factor := abs_of_neg hfneg
    simp only [BigIntModel.value]
    cases hx : x.neg <;>
      simp [hx, hval, habs, Nat.cast_mul] <;>
      ring
  · have hlimbs : x.limbs ≠ [] := by tauto
    have hfactor : factor ≠ 0 := by tauto
    have hval : limbVal (trimZeros (mulOne factor.natAbs x.limbs 0)) =
        factor.natAbs * limbVal x.limbs := by
      rw [limbVal_trimZeros, limbVal_mulOne, Nat.add_zero]
    have habs : |factor| = factor := abs_of_nonneg (by omega)
    simp only [BigIntModel.value]
    cases hx : x.neg <;>
      simp [hx, hval, habs, Nat.cast_mul] <;>
      ring

/-- Rust `BigInt::mul`：零特判后做无符号 `mul_mag`，符号位为异或。 -/
def BigIntModel.mul (x y : BigIntModel) : BigIntModel :=
  if x.limbs = [] ∨ y.limbs = [] then BigIntModel.zero
  else ⟨x.neg != y.neg, mulMagModel x.limbs y.limbs⟩

theorem bigIntModel_value_mul (x y : BigIntModel) :
    (x.mul y).value = x.value * y.value := by
  unfold BigIntModel.mul
  split_ifs with h
  · rcases h with hx | hy
    · simp [BigIntModel.value, BigIntModel.zero, hx, limbVal]
    · simp [BigIntModel.value, BigIntModel.zero, hy, limbVal]
  · have hv := limbVal_mulMagModel x.limbs y.limbs
    simp only [BigIntModel.value]
    cases hx : x.neg <;> cases hy : y.neg <;>
      simp [hx, hy, hv, Nat.cast_mul] <;>
      ring

end Fir
