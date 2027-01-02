module

public import Fir.RatioBigIntCanonical
public import Fir.RatioBigIntCompare

set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false

/-!
Rust `cert.rs` 自定义 `BigInt` 的十进制 `Display` 模型。

本文件建模 `impl std::fmt::Display for BigInt` 的十进制分组算法：
每轮从最高肢到最低肢遍历，把当前小端 base-`2^32` 数值除以 `10^9`，
收集余数作为一个 9 位十进制分组，直到商为零；最后按最高分组不补零、
其余分组左补零到 9 位输出。证明覆盖逐肢除法流水线的值语义与肢体范围、
分组分解的精确性，以及十进制字符串数字重组回原绝对值。
-/

@[expose] public section

noncomputable section

namespace Fir

/-- 十进制显示分组基数 `10^9`。 -/
def displayBase : Nat := 1_000_000_000

theorem displayBase_pos : 0 < displayBase := by norm_num [displayBase]

theorem displayBase_gt_one : 1 < displayBase := by norm_num [displayBase]

/-- 大端列表的数值（最高肢在前），用于描述从最高肢往最低肢的除法过程。 -/
def bigVal (bs : List Nat) : Nat := limbVal bs.reverse

theorem bigVal_nil : bigVal [] = 0 := by simp [bigVal, limbVal]

theorem bigVal_cons (x : Nat) (xs : List Nat) :
    bigVal (x :: xs) = x * bigBase ^ xs.length + bigVal xs := by
  unfold bigVal
  rw [List.reverse_cons, limbVal_append]
  simp [bigVal, limbVal]
  ring

/-- 单次从最高肢到最低肢的 base-`2^32` 除以 `d` 的带余除法。
    输入为大端肢列表，输出商（大端，同长度）与最终余数。 -/
def divPassBig (d rem : Nat) : List Nat → List Nat × Nat
  | [] => ([], rem)
  | x :: xs =>
      let cur := rem * bigBase + x
      let q := cur / d
      let r := cur % d
      let rest := divPassBig d r xs
      (q :: rest.1, rest.2)

theorem length_divPassBig (d rem : Nat) (bs : List Nat) :
    (divPassBig d rem bs).1.length = bs.length := by
  induction bs generalizing rem with
  | nil => rfl
  | cons x xs ih =>
      simp only [divPassBig]
      exact congrArg Nat.succ (ih _)

theorem divPassBig_spec {d rem : Nat} (hd : 0 < d) :
    ∀ (bs : List Nat), limbsLtBase bs → rem < d →
      limbsLtBase (divPassBig d rem bs).1 ∧
      (divPassBig d rem bs).2 < d ∧
      rem * bigBase ^ bs.length + bigVal bs =
        bigVal (divPassBig d rem bs).1 * d + (divPassBig d rem bs).2 := by
  intro bs
  induction bs generalizing rem with
  | nil =>
      intro _ hrem
      simp [divPassBig, limbsLtBase_nil, bigVal_nil, hrem]
  | cons x xs ih =>
      intro hlt hrem
      have hx : x < bigBase := hlt x (by simp)
      have hxs : limbsLtBase xs := by
        intro y hy
        exact hlt y (by simp [hy])
      have hcur_lt : rem * bigBase + x < d * bigBase := by
        have hrem1 : rem + 1 ≤ d := Nat.succ_le_of_lt hrem
        have hmul : (rem + 1) * bigBase ≤ d * bigBase :=
          Nat.mul_le_mul_right bigBase hrem1
        rw [Nat.add_mul, Nat.one_mul] at hmul
        omega
      have hq_lt : (rem * bigBase + x) / d < bigBase := by
        rw [Nat.div_lt_iff_lt_mul hd]
        simpa [Nat.mul_comm] using hcur_lt
      have hdivmod : ((rem * bigBase + x) / d) * d + (rem * bigBase + x) % d =
          rem * bigBase + x := by
        have := Nat.div_add_mod (rem * bigBase + x) d
        simpa [Nat.mul_comm] using this
      have hrem' : (rem * bigBase + x) % d < d := Nat.mod_lt _ hd
      obtain ⟨hqWF, hrlt, hrec⟩ := ih (rem := (rem * bigBase + x) % d) hxs hrem'
      cases hpair : divPassBig d ((rem * bigBase + x) % d) xs with
      | mk qs r' =>
          simp only [hpair] at hqWF hrlt hrec
          refine ⟨?_, ?_, ?_⟩
          · intro y hy
            rcases List.mem_cons.mp hy with rfl | hy'
            · exact hq_lt
            · have hy'' : y ∈ qs := by simpa [hpair] using hy'
              exact hqWF y hy''
          · simpa [divPassBig, hpair] using hrlt
          · have hgoal : divPassBig d rem (x :: xs) =
                (((rem * bigBase + x) / d) :: qs, r') := by
              simp [divPassBig, hpair]
            have hqslen : qs.length = xs.length := by
              have hl := length_divPassBig d ((rem * bigBase + x) % d) xs
              simpa [hpair] using hl
            rw [hgoal]
            rw [bigVal_cons x xs, List.length_cons]
            have hcur_eq : (rem * bigBase + x) / d * d + (rem * bigBase + x) % d =
                rem * bigBase + x := hdivmod
            calc
              rem * bigBase ^ (xs.length + 1) + (x * bigBase ^ xs.length + bigVal xs)
                  = (rem * bigBase + x) * bigBase ^ xs.length + bigVal xs := by
                      rw [Nat.pow_succ]
                      ring_nf
              _ = (((rem * bigBase + x) / d) * d + (rem * bigBase + x) % d) *
                    bigBase ^ xs.length + bigVal xs := by rw [hcur_eq]
              _ = (rem * bigBase + x) / d * bigBase ^ xs.length * d +
                    (((rem * bigBase + x) % d) * bigBase ^ xs.length + bigVal xs) := by
                      ring_nf
              _ = (rem * bigBase + x) / d * bigBase ^ xs.length * d +
                    (bigVal qs * d + r') := by rw [hrec]
              _ = ((rem * bigBase + x) / d * bigBase ^ xs.length + bigVal qs) * d + r' := by
                      ring_nf
              _ = bigVal
                    (((rem * bigBase + x) / d) :: qs) * d + r' := by
                      rw [bigVal_cons, hqslen]

/-- 对小端肢列表执行一次 `divPassBig`（先反转为大端，再把商反转回小端）。 -/
def divPassLittle (d : Nat) (ls : List Nat) : List Nat × Nat :=
  let res := divPassBig d 0 ls.reverse
  (res.1.reverse, res.2)

theorem length_divPassLittle (d : Nat) (ls : List Nat) :
    (divPassLittle d ls).1.length = ls.length := by
  simp [divPassLittle, length_divPassBig]

theorem divPassLittle_spec {d : Nat} (hd : 0 < d) {ls : List Nat}
    (hlt : limbsLtBase ls) :
    limbsLtBase (divPassLittle d ls).1 ∧
    (divPassLittle d ls).2 < d ∧
    limbVal ls = limbVal (divPassLittle d ls).1 * d + (divPassLittle d ls).2 := by
  have hrev : limbsLtBase ls.reverse := by
    intro x hx
    exact hlt x (List.mem_reverse.mp hx)
  have h := divPassBig_spec hd ls.reverse hrev (Nat.zero_lt_of_lt hd)
  have hbig : bigVal ls.reverse = limbVal ls := by
    unfold bigVal
    rw [List.reverse_reverse]
  -- rewrite specs with divPassLittle
  have h1 : (divPassBig d 0 ls.reverse).1.reverse = (divPassLittle d ls).1 := rfl
  have h2 : (divPassBig d 0 ls.reverse).2 = (divPassLittle d ls).2 := rfl
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    have hx' : x ∈ (divPassBig d 0 ls.reverse).1 := by
      have : x ∈ (divPassBig d 0 ls.reverse).1.reverse := hx
      exact List.mem_reverse.mp this
    exact h.1 x hx'
  · exact h.2.1
  · have hv : bigVal (divPassBig d 0 ls.reverse).1 = limbVal (divPassLittle d ls).1 := by
      unfold bigVal
      simp [divPassLittle]
    simpa [divPassLittle, bigVal, hrev] using h.2.2

private theorem divPassBig_value {d : Nat} (_hd : 0 < d) :
    ∀ (bs : List Nat) (rem : Nat),
      rem * bigBase ^ bs.length + bigVal bs =
        bigVal (divPassBig d rem bs).1 * d + (divPassBig d rem bs).2 := by
  intro bs
  induction bs with
  | nil =>
      intro rem
      simp [divPassBig, bigVal_nil]
  | cons x xs ih =>
      intro rem
      have hdivmod : ((rem * bigBase + x) / d) * d + (rem * bigBase + x) % d =
          rem * bigBase + x := by
        have := Nat.div_add_mod (rem * bigBase + x) d
        simpa [Nat.mul_comm] using this
      cases hpair : divPassBig d ((rem * bigBase + x) % d) xs with
      | mk qs r' =>
          have hrec := ih ((rem * bigBase + x) % d)
          simp only [hpair] at hrec
          have hqslen : qs.length = xs.length := by
            have hl := length_divPassBig d ((rem * bigBase + x) % d) xs
            simpa [hpair] using hl
          have hgoal : divPassBig d rem (x :: xs) =
              (((rem * bigBase + x) / d) :: qs, r') := by
            simp [divPassBig, hpair]
          rw [hgoal]
          rw [bigVal_cons x xs, List.length_cons]
          calc
            rem * bigBase ^ (xs.length + 1) + (x * bigBase ^ xs.length + bigVal xs)
                = (rem * bigBase + x) * bigBase ^ xs.length + bigVal xs := by
                    rw [Nat.pow_succ]
                    ring_nf
            _ = (((rem * bigBase + x) / d) * d + (rem * bigBase + x) % d) *
                  bigBase ^ xs.length + bigVal xs := by rw [hdivmod]
            _ = (rem * bigBase + x) / d * bigBase ^ xs.length * d +
                  (((rem * bigBase + x) % d) * bigBase ^ xs.length + bigVal xs) := by
                    ring_nf
            _ = (rem * bigBase + x) / d * bigBase ^ xs.length * d +
                  (bigVal qs * d + r') := by rw [hrec]
            _ = ((rem * bigBase + x) / d * bigBase ^ xs.length + bigVal qs) * d + r' := by
                    ring_nf
            _ = bigVal (((rem * bigBase + x) / d) :: qs) * d + r' := by
                    rw [bigVal_cons, hqslen]

private theorem divPassLittle_value {d : Nat} (hd : 0 < d) (ls : List Nat) :
    limbVal ls = limbVal (divPassLittle d ls).1 * d + (divPassLittle d ls).2 := by
  have h := divPassBig_value hd ls.reverse 0
  have hbig : bigVal (divPassBig d 0 ls.reverse).1 = limbVal (divPassLittle d ls).1 := by
    unfold bigVal
    simp [divPassLittle]
  have hrev : bigVal ls.reverse = limbVal ls := by
    unfold bigVal
    rw [List.reverse_reverse]
  rw [Nat.zero_mul, Nat.zero_add, hbig, hrev] at h
  simpa [divPassLittle] using h

private theorem length_trimZeros_le (ls : List Nat) :
    (trimZeros ls).length ≤ ls.length := by
  induction ls with
  | nil => simp [trimZeros]
  | cons x xs ih =>
      unfold trimZeros
      split
      · rename_i h
        split
        · simp
        · simp
      · rename_i ys hys
        simp
        omega

private theorem trimZeros_eq_nil_of_limbVal_zero {ls : List Nat}
    (h : limbVal ls = 0) : trimZeros ls = [] := by
  induction ls with
  | nil => rfl
  | cons x xs ih =>
      have h' : x + bigBase * limbVal xs = 0 := by
        simpa [limbVal] using h
      have hx : x = 0 := (Nat.add_eq_zero_iff.mp h').1
      have hprod : bigBase * limbVal xs = 0 := (Nat.add_eq_zero_iff.mp h').2
      have hbase_ne : bigBase ≠ 0 := Nat.ne_of_gt bigBase_pos
      have hxs : limbVal xs = 0 := (Nat.mul_eq_zero.mp hprod).resolve_left hbase_ne
      have htrim := ih hxs
      rw [trimZeros, htrim]
      simp [hx]

private theorem displayParts_measure_lt {mag : List Nat} (hne : mag ≠ []) :
    limbVal (trimZeros (divPassLittle displayBase mag).1) +
        (trimZeros (divPassLittle displayBase mag).1).length <
      limbVal mag + mag.length := by
  have hval := divPassLittle_value displayBase_pos mag
  have htrim := limbVal_trimZeros (divPassLittle displayBase mag).1
  have hlen := length_divPassLittle displayBase mag
  have hle := length_trimZeros_le (divPassLittle displayBase mag).1
  rw [hlen] at hle
  rw [htrim]
  let Q := limbVal (divPassLittle displayBase mag).1
  let R := (divPassLittle displayBase mag).2
  have hval' : limbVal mag = Q * displayBase + R := hval
  by_cases hzero : limbVal mag = 0
  · have hqzero : Q = 0 := by
      have hsum : Q * displayBase + R = 0 := by omega
      have hmul : Q * displayBase = 0 := (Nat.add_eq_zero_iff.mp hsum).1
      exact (Nat.mul_eq_zero.mp hmul).resolve_right (by norm_num [displayBase])
    have hqtrim : trimZeros (divPassLittle displayBase mag).1 = [] :=
      trimZeros_eq_nil_of_limbVal_zero hqzero
    rw [hqtrim]
    simp only [List.length_nil, limbVal, add_zero]
    have hpos : 0 < mag.length := by
      cases mag with
      | nil => contradiction
      | cons _ _ => simp
    omega
  · have hpos : 0 < limbVal mag := Nat.pos_of_ne_zero hzero
    have hQle : Q * displayBase ≤ limbVal mag := by
      rw [hval']
      exact Nat.le_add_right _ _
    have hQlt : Q < limbVal mag := by
      by_cases hQ0 : Q = 0
      · omega
      · have hQpos : 0 < Q := Nat.pos_of_ne_zero hQ0
        have hDgt : 1 < displayBase := displayBase_gt_one
        have hQltMul : Q < Q * displayBase := by
          have := Nat.mul_lt_mul_of_pos_left hDgt hQpos
          simpa using this
        omega
    omega

/-- 反复执行 Rust Display 循环，收集从最低位到最高位的 `10^9` 十进制分组。 -/
def displayParts (mag : List Nat) : List Nat :=
  if h : mag = [] then []
  else
    let qr := divPassLittle displayBase mag
    qr.2 :: displayParts (trimZeros qr.1)
termination_by limbVal mag + mag.length
decreasing_by
  exact displayParts_measure_lt h

private theorem divPassBig_rem_lt {d : Nat} (hd : 0 < d) :
    ∀ (bs : List Nat) (rem : Nat), rem < d → (divPassBig d rem bs).2 < d := by
  intro bs
  induction bs with
  | nil =>
      intro rem hrem
      simpa [divPassBig] using hrem
  | cons x xs ih =>
      intro rem hrem
      have hrem' : (rem * bigBase + x) % d < d := Nat.mod_lt _ hd
      simpa [divPassBig] using ih ((rem * bigBase + x) % d) hrem'

theorem divPassLittle_rem_lt {d : Nat} (hd : 0 < d) (ls : List Nat) :
    (divPassLittle d ls).2 < d := by
  simpa [divPassLittle] using divPassBig_rem_lt hd ls.reverse 0 hd

/-- 小端分组列表的值：`[r0, r1, ...]` 表示 `r0 + 10^9 * (r1 + 10^9 * ...)`。 -/
def chunksVal : List Nat → Nat
  | [] => 0
  | r :: rs => r + displayBase * chunksVal rs

theorem displayParts_nil : displayParts [] = [] := by
  rw [displayParts.eq_1]
  simp

theorem displayParts_chunks (mag : List Nat) :
    limbVal mag = chunksVal (displayParts mag) := by
  induction mag using displayParts.induct with
  | case1 =>
      simp [displayParts_nil, chunksVal, limbVal]
  | case2 mag hne _qr recHyp =>
      rw [displayParts.eq_1]
      simp only [dif_neg hne]
      have hval := divPassLittle_value displayBase_pos mag
      have htrim : limbVal (trimZeros (divPassLittle displayBase mag).1) =
          limbVal (divPassLittle displayBase mag).1 := limbVal_trimZeros _
      have hrec' : limbVal (trimZeros (divPassLittle displayBase mag).1) =
          chunksVal (displayParts (trimZeros (divPassLittle displayBase mag).1)) := recHyp
      have ih' : limbVal (divPassLittle displayBase mag).1 =
          chunksVal (displayParts (trimZeros (divPassLittle displayBase mag).1)) := by
        rw [← htrim]
        exact hrec'
      simp only [chunksVal]
      rw [← ih']
      rw [Nat.add_comm, Nat.mul_comm]
      exact hval

theorem displayParts_bounded (mag : List Nat) :
    ∀ r ∈ displayParts mag, r < displayBase := by
  induction mag using displayParts.induct with
  | case1 =>
      intro r hr
      simp [displayParts_nil] at hr
  | case2 mag hne _qr recHyp =>
      intro r hr
      rw [displayParts.eq_1] at hr
      simp only [dif_neg hne, List.mem_cons] at hr
      rcases hr with rfl | hr'
      · exact divPassLittle_rem_lt displayBase_pos mag
      · exact recHyp r hr'

/-- 十进制数字列表的值（大端：列表头为最高位）。 -/
def decVal : List Nat → Nat
  | [] => 0
  | d :: ds => d * 10 ^ ds.length + decVal ds

/-- 十进制数字列表（小端，最低位在前）；零为空列表。 -/
def decDigitsAux (n : Nat) : List Nat :=
  if h : n = 0 then []
  else n % 10 :: decDigitsAux (n / 10)
termination_by n
decreasing_by
  exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by norm_num)

/-- 大端十进制数字列表；零表示为 `[0]`。 -/
def decDigits (n : Nat) : List Nat :=
  if n = 0 then [0] else (decDigitsAux n).reverse

private theorem decVal_append (a b : List Nat) :
    decVal (a ++ b) = decVal a * 10 ^ b.length + decVal b := by
  induction a with
  | nil => simp [decVal]
  | cons d ds ih =>
      simp only [List.cons_append, decVal, List.length_append, List.length_cons]
      rw [ih]
      have hpow : 10 ^ (ds.length + b.length) = 10 ^ ds.length * 10 ^ b.length := by
        rw [Nat.pow_add]
      rw [hpow]
      ring

private theorem decVal_single (d : Nat) : decVal [d] = d := by
  simp [decVal]

private theorem decVal_replicate_zero (n : Nat) :
    decVal (List.replicate n 0) = 0 := by
  induction n with
  | zero => simp [decVal]
  | succ n ih =>
      simp only [List.replicate_succ, decVal, List.length_replicate]
      rw [ih]
      simp

private theorem decDigitsAux_value (n : Nat) :
    decVal (decDigitsAux n).reverse = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      rw [decDigitsAux]
      split
      · rename_i hn
        simp [hn, decVal]
      · rename_i hn
        have hpos : 0 < n := Nat.pos_of_ne_zero hn
        have hlt : n / 10 < n := Nat.div_lt_self hpos (by norm_num)
        have hrec := ih (n / 10) hlt
        have hrev : (n % 10 :: decDigitsAux (n / 10)).reverse =
            (decDigitsAux (n / 10)).reverse ++ [n % 10] := by
          rw [List.reverse_cons]
        rw [hrev, decVal_append, decVal_single, List.length_singleton, hrec]
        have hmod := Nat.div_add_mod n 10
        omega

theorem decDigits_value (n : Nat) : decVal (decDigits n) = n := by
  unfold decDigits
  split
  · rename_i hn
    simp [hn, decVal]
  · rename_i hn
    exact decDigitsAux_value n

private theorem decDigitsAux_digitsLt10 (n : Nat) :
    ∀ d ∈ decDigitsAux n, d < 10 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      rw [decDigitsAux]
      split
      · rename_i hn
        intro d hd
        simp at hd
      · rename_i hn
        have hpos : 0 < n := Nat.pos_of_ne_zero hn
        have hlt : n / 10 < n := Nat.div_lt_self hpos (by norm_num)
        intro d hd
        rcases List.mem_cons.mp hd with rfl | hd'
        · exact Nat.mod_lt n (by norm_num)
        · exact ih (n / 10) hlt d hd'

theorem decDigits_digitsLt10 (n : Nat) :
    ∀ d ∈ decDigits n, d < 10 := by
  unfold decDigits
  split
  · rename_i hn
    intro d hd
    simp at hd
    omega
  · rename_i hn
    intro d hd
    exact decDigitsAux_digitsLt10 n d (List.mem_reverse.mp hd)

private theorem length_decDigitsAux_le (n k : Nat) (h : n < 10 ^ k) :
    (decDigitsAux n).length ≤ k := by
  induction k generalizing n with
  | zero =>
      have hn : n = 0 := by omega
      simp [decDigitsAux, hn]
  | succ k ih =>
      rw [decDigitsAux]
      split
      · rename_i hn
        simp
      · rename_i hn
        have hdiv : n / 10 < 10 ^ k := by
          rw [Nat.div_lt_iff_lt_mul (by norm_num : 0 < 10)]
          simpa [Nat.pow_succ, Nat.mul_comm] using h
        have hrec := ih (n / 10) hdiv
        simp only [List.length_cons]
        omega

theorem length_decDigits_le (n k : Nat) (hk : 1 ≤ k) (h : n < 10 ^ k) :
    (decDigits n).length ≤ k := by
  unfold decDigits
  split
  · rename_i hn
    simp; omega
  · rename_i hn
    simp only [List.length_reverse]
    exact length_decDigitsAux_le n k h

theorem displayBase_eq_ten_pow : displayBase = 10 ^ 9 := by norm_num [displayBase]

/-- 非最高分组左补零到 9 位十进制。 -/
def pad9 (p : Nat) : List Nat :=
  List.replicate (9 - (decDigits p).length) 0 ++ decDigits p

theorem length_pad9 {p : Nat} (hp : p < displayBase) : (pad9 p).length = 9 := by
  unfold pad9
  rw [List.length_append, List.length_replicate]
  have hp' : p < 10 ^ 9 := by simpa [displayBase_eq_ten_pow] using hp
  have hle : (decDigits p).length ≤ 9 :=
    length_decDigits_le p 9 (by norm_num) hp'
  omega

theorem pad9_value {p : Nat} (hp : p < displayBase) : decVal (pad9 p) = p := by
  unfold pad9
  rw [decVal_append, decVal_replicate_zero]
  simp [decDigits_value]

theorem pad9_digitsLt10 (p : Nat) : ∀ d ∈ pad9 p, d < 10 := by
  intro d hd
  unfold pad9 at hd
  rcases List.mem_append.mp hd with hz | hd'
  · have hd0 : d = 0 := by
      have hz' := hz
      simp at hz'
      exact hz'.2
    omega
  · exact decDigits_digitsLt10 p d hd'

/-- 把低端在前、各值小于 `10^9` 的分组格式化为大端十进制数字串：
    最高分组不补零，其余分组各 9 位左补零。 -/
def formatChunks : List Nat → List Nat
  | [] => [0]
  | p :: [] => decDigits p
  | p :: (q :: ps) => formatChunks (q :: ps) ++ pad9 p

theorem formatChunks_value (parts : List Nat)
    (h : ∀ p ∈ parts, p < displayBase) :
    decVal (formatChunks parts) = chunksVal parts := by
  induction parts with
  | nil =>
      simp [formatChunks, decVal, chunksVal]
  | cons p rest ih =>
      cases rest with
      | nil =>
          have hp : p < displayBase := h p (by simp)
          simp [formatChunks, chunksVal, decDigits_value]
      | cons q ps =>
          have hp : p < displayBase := h p (by simp)
          have hrest : ∀ x ∈ q :: ps, x < displayBase := by
            intro x hx
            exact h x (by simp [hx])
          have hrec := ih hrest
          have hlen := length_pad9 hp
          have hval := pad9_value hp
          show decVal (formatChunks (q :: ps) ++ pad9 p) =
            p + displayBase * chunksVal (q :: ps)
          rw [decVal_append, hrec, hlen, hval, displayBase_eq_ten_pow]
          ring_nf

theorem formatChunks_digitsLt10 (parts : List Nat) :
    ∀ d ∈ formatChunks parts, d < 10 := by
  induction parts with
  | nil =>
      intro d hd
      simp [formatChunks] at hd
      omega
  | cons p rest ih =>
      cases rest with
      | nil =>
          intro d hd
          exact decDigits_digitsLt10 p d (by simpa [formatChunks] using hd)
      | cons q ps =>
          intro d hd
          simp only [formatChunks, List.mem_append] at hd
          rcases hd with hd' | hd'
          · exact ih d hd'
          · exact pad9_digitsLt10 p d hd'

/-- Rust `Display` 是否输出负号：`self.neg && !self.limbs.is_empty()`。 -/
def displayNegPrefix (x : BigIntModel) : Bool :=
  match x.limbs with
  | [] => false
  | _ => x.neg

/-- Rust `Display` 的十进制数字输出（按大端给出各位数字值）。 -/
def displayDecimalDigits (x : BigIntModel) : List Nat :=
  formatChunks (displayParts x.limbs)

theorem displayDecimalDigits_value (x : BigIntModel) :
    decVal (displayDecimalDigits x) = limbVal x.limbs := by
  unfold displayDecimalDigits
  rw [formatChunks_value _ (displayParts_bounded x.limbs)]
  exact (displayParts_chunks x.limbs).symm

theorem displayDecimalDigits_digitsLt10 (x : BigIntModel) :
    ∀ d ∈ displayDecimalDigits x, d < 10 :=
  formatChunks_digitsLt10 (displayParts x.limbs)

theorem displayNegPrefix_eq_true_iff (x : BigIntModel) :
    displayNegPrefix x = true ↔ x.neg = true ∧ x.limbs ≠ [] := by
  unfold displayNegPrefix
  cases x.limbs with
  | nil => simp
  | cons _ _ => simp

theorem displayNegPrefix_eq_true_iff_value_neg (x : BigIntModel)
    (hWF : x.WellFormed) :
    displayNegPrefix x = true ↔ x.value < 0 := by
  cases hlimbs : x.limbs with
  | nil =>
      simp [displayNegPrefix, BigIntModel.value, limbVal, hlimbs]
  | cons z zs =>
      have hne : x.limbs ≠ [] := by simp [hlimbs]
      have hpos : 0 < limbVal x.limbs :=
        limbVal_pos_of_canonical_nonempty hWF.2 hne
      have hposI : (0 : Int) < (limbVal x.limbs : Int) := by exact_mod_cast hpos
      simp only [displayNegPrefix, hlimbs]
      cases hneg : x.neg with
      | false =>
          simp only [Bool.false_eq_true]
          unfold BigIntModel.value
          simp [hneg]
      | true =>
          simp only [true_iff]
          unfold BigIntModel.value
          simp [hneg]
          omega

/-- 单个十进制数字对应的字符。 -/
def digitChar (d : Nat) : Char := Char.ofNat (48 + d)

/-- Rust `Display` 输出的字符列表：可选负号 + 十进制数字。 -/
def displayChars (x : BigIntModel) : List Char :=
  (match displayNegPrefix x with
    | true => ['-']
    | false => []) ++ (displayDecimalDigits x).map digitChar

/-- Rust `impl Display for BigInt` 的字符串结果模型。 -/
def displayString (x : BigIntModel) : String :=
  String.ofList (displayChars x)

theorem displayChars_zero : displayChars BigIntModel.zero = ['0'] := by
  unfold displayChars displayNegPrefix displayDecimalDigits
  simp only [BigIntModel.zero]
  rw [displayParts_nil]
  rfl

theorem displayString_zero : displayString BigIntModel.zero = "0" := by
  unfold displayString
  rw [displayChars_zero]

theorem displayDecimalDigits_of_limbs_nil (x : BigIntModel) (h : x.limbs = []) :
    displayDecimalDigits x = [0] := by
  unfold displayDecimalDigits
  rw [h, displayParts_nil]
  rfl

theorem displayChars_of_limbs_nil (x : BigIntModel) (h : x.limbs = []) :
    displayChars x = ['0'] := by
  unfold displayChars displayNegPrefix
  rw [h]
  simp only [displayDecimalDigits_of_limbs_nil x h]
  rfl

theorem displayString_of_limbs_nil (x : BigIntModel) (h : x.limbs = []) :
    displayString x = "0" := by
  unfold displayString
  rw [displayChars_of_limbs_nil x h]
