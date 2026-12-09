import Yue.Basic

namespace Yue

/-- 两路总线求和（未削波）：界为 2*ONE。 -/
theorem mix_two_bounds {a b : Int} (ha : absLe a ONE) (hb : absLe b ONE) :
    absLe (a + b) (2 * ONE) := by
  have h := absLe_add ha hb
  have e : ONE + ONE = 2 * ONE := by omega
  rwa [e] at h

/-- 三路总线求和（未削波）：界为 3*ONE。 -/
theorem mix_three_bounds {a b c : Int}
    (ha : absLe a ONE) (hb : absLe b ONE) (hc : absLe c ONE) :
    absLe (a + b + c) (3 * ONE) := by
  have h1 : absLe (a + b) (2 * ONE) := mix_two_bounds ha hb
  have h2 : absLe (a + b + c) (2 * ONE + ONE) := absLe_add h1 hc
  have e : 2 * ONE + ONE = 3 * ONE := by omega
  rwa [e] at h2

/-- 饱和加法：先求和再削波。 -/
def satAdd (a b : Int) : Int := clip (a + b)

/-- 饱和加法输出恒在 `[-ONE, ONE]`。 -/
theorem satAdd_bounds (a b : Int) : absLe (satAdd a b) ONE :=
  clip_bounds (a + b)

/-- 饱和加法可交换。 -/
theorem satAdd_comm (a b : Int) : satAdd a b = satAdd b a := by
  unfold satAdd
  rw [Int.add_comm]

/-- 总线累加器：逐路饱和相加。 -/
def busSum : List Int → Int
  | [] => 0
  | x :: xs => satAdd x (busSum xs)

theorem zero_bounds : absLe 0 ONE := by
  unfold absLe
  constructor <;> (simp only [ONE]; omega)

/-- 无论多少路输入，总线输出始终在合法范围内。 -/
theorem busSum_bounds (xs : List Int) : absLe (busSum xs) ONE := by
  induction xs with
  | nil => exact zero_bounds
  | cons x xs _ => exact satAdd_bounds x (busSum xs)

end Yue
