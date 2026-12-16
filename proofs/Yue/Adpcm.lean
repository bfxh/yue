import Yue.Basic

namespace Yue

section Adpcm

/-- IMA ADPCM 4-bit nibble 打包：高半字节在前，奇数长度末尾低半字节补 0。 -/
def packNibbles : List Nat → List Nat
  | [] => []
  | [a] => [a * 16]
  | a :: b :: rest => (a * 16 + b) :: packNibbles rest

/-- 把每个字节拆成高、低两个半字节。 -/
def unpackNibbles : List Nat → List Nat
  | [] => []
  | b :: rest => (b / 16) :: (b % 16) :: unpackNibbles rest

/-- 偶数长度的合法 nibble 序列：打包再拆包等于原序列。 -/
theorem unpack_pack_even (xs : List Nat) (hvalid : ∀ x ∈ xs, x < 16)
    (heven : xs.length % 2 = 0) :
    unpackNibbles (packNibbles xs) = xs := by
  induction xs using packNibbles.induct with
  | case1 => simp [packNibbles, unpackNibbles]
  | case2 a =>
      have ha : a < 16 := hvalid a (by simp)
      simp at heven
  | case3 a b rest ih =>
      have ha : a < 16 := hvalid a (by simp)
      have hb : b < 16 := hvalid b (by simp)
      have hrest : ∀ x ∈ rest, x < 16 := by
        intro x hx
        exact hvalid x (by simp [hx])
      have hlen : rest.length % 2 = 0 := by
        simp at heven
        omega
      have hrec := ih hrest hlen
      have hdiv : (a * 16 + b) / 16 = a := by omega
      have hmod : (a * 16 + b) % 16 = b := by omega
      simp only [packNibbles, unpackNibbles, hdiv, hmod, hrec]

/-- 奇数长度的合法 nibble 序列：打包再拆包等于原序列末尾补一个 0 半字节。 -/
theorem unpack_pack_odd (xs : List Nat) (hvalid : ∀ x ∈ xs, x < 16)
    (hodd : xs.length % 2 = 1) :
    unpackNibbles (packNibbles xs) = xs ++ [0] := by
  induction xs using packNibbles.induct with
  | case1 => simp at hodd
  | case2 a =>
      have ha : a < 16 := hvalid a (by simp)
      have hdiv : (a * 16) / 16 = a := by omega
      have hmod : (a * 16) % 16 = 0 := by omega
      simp only [packNibbles, unpackNibbles, hdiv, hmod, List.cons_append, List.nil_append]
  | case3 a b rest ih =>
      have ha : a < 16 := hvalid a (by simp)
      have hb : b < 16 := hvalid b (by simp)
      have hrest : ∀ x ∈ rest, x < 16 := by
        intro x hx
        exact hvalid x (by simp [hx])
      have hlen : rest.length % 2 = 1 := by
        simp at hodd
        omega
      have hrec := ih hrest hlen
      have hdiv : (a * 16 + b) / 16 = a := by omega
      have hmod : (a * 16 + b) % 16 = b := by omega
      simp only [packNibbles, unpackNibbles, hdiv, hmod, hrec, List.cons_append]

/-- IMA ADPCM 步长索引下一值：按 `nibble` 低 3 位决定 ±增量并钳在 `[0, 88]`。 -/
def nextStepIndex (idx nibble : Nat) : Nat :=
  if nibble % 8 < 4 then
    if idx = 0 then 0 else idx - 1
  else
    if idx + 2 * (nibble % 8 - 3) > 88 then 88 else idx + 2 * (nibble % 8 - 3)

/-- 只要当前步长索引在 `[0, 88]` 内，下一索引仍在 `[0, 88]` 内（下界由 Nat 保证）。 -/
theorem nextStepIndex_le_max (idx nibble : Nat) (hidx : idx ≤ 88) :
    nextStepIndex idx nibble ≤ 88 := by
  unfold nextStepIndex
  split
  · split <;> omega
  · split <;> omega

/-- 索引为 0 且增量为负时钳在 0，不会下溢。 -/
theorem nextStepIndex_zero_low (nibble : Nat) (h : nibble % 8 < 4) :
    nextStepIndex 0 nibble = 0 := by
  unfold nextStepIndex
  simp [h]

/-- 索引已达上界 88 且增量为正时钳在 88，不会越界。 -/
theorem nextStepIndex_max_high (nibble : Nat) (h : 4 ≤ nibble % 8) :
    nextStepIndex 88 nibble = 88 := by
  unfold nextStepIndex
  have hnot : ¬ nibble % 8 < 4 := by omega
  have hlow : nibble % 8 < 8 := Nat.mod_lt nibble (by decide)
  simp only [hnot, ite_false]
  have hbump : 88 + 2 * (nibble % 8 - 3) > 88 := by omega
  simp only [hbump, ↓reduceIte]

end Adpcm

end Yue