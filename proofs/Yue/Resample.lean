import Yue.Basic

namespace Yue

/-- 多相重采样输出 `n` 所在的相位：`(n * down) mod up`。 -/
def phaseAt (up down n : Nat) : Nat := (n * down) % up

/-- 多相重采样输出 `n` 对应的整数输入中心：`(n * down) / up`。 -/
def centerAt (up down n : Nat) : Nat := (n * down) / up

theorem phaseAt_lt (up down n : Nat) (hup : 0 < up) : phaseAt up down n < up := by
  unfold phaseAt
  exact Nat.mod_lt _ hup

theorem phaseAt_zero (up down : Nat) : phaseAt up down 0 = 0 := by
  unfold phaseAt
  rw [Nat.zero_mul, Nat.zero_mod]

theorem centerAt_zero (up down : Nat) : centerAt up down 0 = 0 := by
  unfold centerAt
  rw [Nat.zero_mul, Nat.zero_div]

/-- 商与余数分解：`center * up + phase = n * down`。 -/
theorem center_phase_decompose (up down n : Nat) :
    centerAt up down n * up + phaseAt up down n = n * down := by
  unfold centerAt phaseAt
  have h := Nat.div_add_mod (n * down) up
  rw [Nat.mul_comm up ((n * down) / up)] at h
  exact h

theorem centerAt_mono (up down n1 n2 : Nat) (h : n1 ≤ n2) :
    centerAt up down n1 ≤ centerAt up down n2 := by
  unfold centerAt
  exact Nat.div_le_div_right (Nat.mul_le_mul_right down h)

/-- 相位以 `up` 个输出为周期。 -/
theorem phaseAt_period (up down n : Nat) : phaseAt up down (n + up) = phaseAt up down n := by
  unfold phaseAt
  have h : (n + up) * down = n * down + up * down := by
    rw [Nat.add_mul]
  rw [h]
  exact Nat.add_mul_mod_self_left (n * down) up down

/-- 每过 `up` 个输出，整数输入中心恰好前进 `down` 个输入样本。 -/
theorem centerAt_period (up down n : Nat) (hup : 0 < up) :
    centerAt up down (n + up) = centerAt up down n + down := by
  unfold centerAt
  have h : (n + up) * down = n * down + up * down := by
    rw [Nat.add_mul]
  rw [h]
  exact Nat.add_mul_div_left (n * down) down hup

/-- 向上取整除法。 -/
def ceilDivR (n d : Nat) : Nat := (n + d - 1) / d

/-- `len` 个输入样本在比例 `up/down` 下的总输出数。 -/
def outCount (up down len : Nat) : Nat := ceilDivR (len * up) down

theorem outCount_zero (up down : Nat) (hdown : 0 < down) : outCount up down 0 = 0 := by
  unfold outCount ceilDivR
  rw [Nat.zero_mul]
  have hlt : 0 + down - 1 < down := by omega
  exact Nat.div_eq_of_lt hlt

theorem outCount_mono (up down len1 len2 : Nat) (hdown : 0 < down) (h : len1 ≤ len2) :
    outCount up down len1 ≤ outCount up down len2 := by
  unfold outCount ceilDivR
  apply Nat.div_le_div_right
  have hmul : len1 * up ≤ len2 * up := Nat.mul_le_mul_right up h
  omega

theorem outCount_down_one (up len : Nat) : outCount up 1 len = len * up := by
  unfold outCount ceilDivR
  have h : len * up + 1 - 1 = len * up := by omega
  rw [h, Nat.div_one]

end Yue
