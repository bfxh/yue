module

public import Fir.M4

/-!
## 环形历史与全历史卷积的整数模型

令 C = 2K+1。`ringAfter K x t` 从全零出发，按序推入 x[0], …, x[t−1]；
每步覆盖游标指向的一槽，游标加一，在 C 处归零。读全局下标 g 时，未来和
过期样本均为零；其余样本以年龄 t−1−g 反推物理槽位。目标是从这些读写操作
推出槽位 g % C 的内容，而不是预设状态含有最近 C 项。

输入只有 L 项，负下标为零，`ringPadded L x` 在 L 以后提供 flush 所推入的零。
在 t = q+K+1 时，j = 0,…,2K 读取 q+j−K；此时有效下标最老也只相距 2K。
目标：逐项等于双端补零的 `ringWindow`，按 p*C+j 取系数、顺序累加并舍入
削波的结果等于 `output`。对第 n 个输出取 q = center u d n，p = phase u d n。
时刻由外部调度确定；若 q < L，至多需 K 个尾零。

本层使用数学自然数和整数。计数不饱和、机器转换与位宽、分配及调度控制流
不由本层证明。实用窗口内的年龄、物理槽位和系数线性下标另给精确界。
-/

@[expose] public section

noncomputable section
open Real Finset
namespace Fir

/-- 只访问 `slots` 的前 `2*K+1` 项；`pos` 是下一次覆盖位置。 -/
structure RingState where
  slots : ℕ → ℤ
  pos : ℕ
  count : ℕ

/-- 对应构造或清空后的历史。 -/
def ringZero : RingState := ⟨fun _ => 0, 0, 0⟩

/-- 覆盖一个槽位，先递增再检查是否回到零；计数按数学自然数加一。 -/
def ringPush (K : ℕ) (s : RingState) (v : ℤ) : RingState :=
  ⟨fun i => if i = s.pos then v else s.slots i,
   if s.pos + 1 = 2*K+1 then 0 else s.pos + 1, s.count + 1⟩

/-- 从给定状态顺序推入一个块的前 t 个样本。 -/
def ringFeed (K : ℕ) (s : RingState) (x : ℕ → ℤ) : ℕ → RingState
  | 0 => s
  | t+1 => ringPush K (ringFeed K s x t) (x t)

/-- 从全零开始的前缀状态。 -/
def ringAfter (K : ℕ) (x : ℕ → ℤ) (t : ℕ) := ringFeed K ringZero x t

/-- 先检查是否未来，再检查年龄，最后用逆向模索引读取槽位。 -/
def ringSampleAt (K : ℕ) (s : RingState) (g : ℕ) : ℤ :=
  if g ≥ s.count then 0 else
    let age := s.count - 1 - g
    if age ≥ 2*K+1 then 0 else
      s.slots ((s.pos + (2*K+1) - 1 - age) % (2*K+1))

/-- 左端越界不做自然数减法，直接读零。 -/
def ringTap (K : ℕ) (s : RingState) (q j : ℕ) : ℤ :=
  if q+j < K then 0 else ringSampleAt K s (q+j-K)

/-- 系数按相位优先连续存放，超出实际行数的值无需访问。 -/
def ringFlat (K : ℕ) (bank : ℕ → ℕ → ℤ) (i : ℕ) : ℤ :=
  bank (i / (2*K+1)) (i % (2*K+1))

/-- 前 m 个抽头的循环累加器；系数索引是线性偏移 p*C+j。 -/
def ringAcc (K : ℕ) (s : RingState) (q p : ℕ) (coeff : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | j+1 => ringAcc K s q p coeff j + ringTap K s q j * coeff (p * (2*K+1) + j)

/-- 完成 C 次循环后，加 2^29 除 2^30 向下取整，再按两端分支削波。 -/
def ringComputeAt (K : ℕ) (s : RingState) (q p : ℕ) (coeff : ℕ → ℤ) : ℤ :=
  let v := shifted (ringAcc K s q p coeff (2*K+1))
  if v > 1073741824 then 1073741824 else if v < -1073741824 then -1073741824 else v

/-- 前 L 项不变，后续为零，含实际 flush 用的 K 个零。 -/
def ringPadded (L : ℕ) (x : ℕ → ℤ) (i : ℕ) : ℤ := if i < L then x i else 0

/-- 与物理存储无关的双端补零规格；中心 q 对应 j=K。 -/
def ringWindow (K L : ℕ) (x : ℕ → ℤ) (q j : ℕ) : ℤ :=
  if q+j < K then 0 else ringPadded L x (q+j-K)

private theorem ringAfter_succ (K : ℕ) (x : ℕ → ℤ) (t : ℕ) :
    ringAfter K x (t+1) = ringPush K (ringAfter K x t) (x t) := by
  rw [ringAfter, ringFeed]; rfl

/-- 任意两个长度 a、b 的连续块，第二块从全局 a 开始，最终状态与一次推入
    a+b 项完全相同；允许空块和任意次数的回绕。 -/
theorem ring_feed_add (K : ℕ) (x : ℕ → ℤ) (a b : ℕ) :
    ringFeed K (ringAfter K x a) (fun i => x (a+i)) b = ringAfter K x (a+b) := by
  induction b with
  | zero => rfl
  | succ b ih => rw [Nat.add_succ a b, ringAfter_succ, ringFeed, ih]

/-- 当 t ≤ L 时，后续补零不改变已输入 t 项的状态，包含 t=0 和 t=L。 -/
theorem ring_padded_prefix {K L t : ℕ} (x : ℕ → ℤ) (ht : t ≤ L) :
    ringAfter K (ringPadded L x) t = ringAfter K x t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [ringAfter_succ, ringAfter_succ, ih (by omega), ringPadded, ite_eq_left (by omega)]

/-- 在 L 项真实输入后再顺序推 z 个零，状态恰为零延拓流的第 L+z 个前缀；
    任意 z 都成立，生产 flush 只需要 0 ≤ z ≤ K。 -/
theorem ring_flush_prefix (K L : ℕ) (x : ℕ → ℤ) (z : ℕ) :
    ringFeed K (ringAfter K x L) (fun _ => 0) z = ringAfter K (ringPadded L x) (L+z) := by
  have hz : (fun i => ringPadded L x (L+i)) = (fun _ : ℕ => (0 : ℤ)) := by
    funext i
    exact ite_eq_right (by omega : ¬ L+i < L)
  rw [← ring_feed_add, hz, ring_padded_prefix x le_rfl]

private theorem ring_wrap (t C : ℕ) (hc : 0 < C) :
    (if t % C + 1 = C then 0 else t % C + 1) = (t+1) % C := by
  have h := Nat.mod_lt t hc
  rw [← Nat.mod_add_mod]
  split
  · rename_i he
    rw [he, Nat.mod_self]
  · exact (Nat.mod_eq_of_lt (by omega)).symm

/-- 任意流的前 t 项处理完后，计数恰为 t，下一写位置为 t %(2K+1)，
    因此每次实际覆盖的槽位都小于容量，含 K=0。 -/
theorem ring_cursor (K : ℕ) (x : ℕ → ℤ) (t : ℕ) :
    (ringAfter K x t).count = t ∧ (ringAfter K x t).pos = t % (2*K+1) ∧
    (ringAfter K x t).pos < 2*K+1 := by
  induction t with
  | zero => simp [ringAfter, ringFeed, ringZero]
  | succ t ih =>
    rw [ringAfter_succ]
    have hp : (ringPush K (ringAfter K x t) (x t)).pos = (t+1) % (2*K+1) := by
      simp only [ringPush, ih.2.1]
      exact ring_wrap _ _ (by omega)
    exact ⟨congrArg Nat.succ ih.1, hp, hp.trans_lt (Nat.mod_lt _ (by omega))⟩

-- 相距严格小于一圈的两个不同下标不会写同一槽位。
private theorem ring_no_collision {g t C : ℕ} (hgt : g < t) (hgap : t < g+C) :
    g % C ≠ t % C := by
  intro he
  have hg := Nat.mod_add_div g C
  have ht := Nat.mod_add_div t C
  by_cases h : t / C ≤ g / C
  · have := Nat.mul_le_mul_left C h
    omega
  · have hm := Nat.mul_le_mul_left C (show g / C + 1 ≤ t / C by omega)
    rw [Nat.mul_add, Nat.mul_one] at hm
    omega

/-- 任意前缀 t 内，若 g 已写入且未过期（g<t≤g+2K+1），槽 g %(2K+1)
    保留 x g；允许任意次覆盖，最老的有效项仍在。 -/
theorem ring_slot {K t g : ℕ} (x : ℕ → ℤ) (hg : g < t) (hl : t ≤ g + (2*K+1)) :
    (ringAfter K x t).slots (g % (2*K+1)) = x g := by
  induction t with
  | zero => omega
  | succ t ih =>
    rw [ringAfter_succ]
    simp only [ringPush, (ring_cursor K x t).2.1]
    by_cases h : g = t
    · subst g; rw [ite_eq_left rfl]
    · have hne : g % (2*K+1) ≠ t % (2*K+1) := ring_no_collision (by omega) (by omega)
      rw [ite_eq_right hne, ih (by omega) (by omega)]

/-- 当 t ≤ i 时槽 i 从未被写，仍为初值 0；特别涵盖未填满 2K+1 项的初段。 -/
theorem ring_unused {K t i : ℕ} (x : ℕ → ℤ) (hi : t ≤ i) :
    (ringAfter K x t).slots i = 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have h : t % (2*K+1) ≤ t := Nat.mod_le _ _
    rw [ringAfter_succ]
    simp only [ringPush, (ring_cursor K x t).2.1]
    rw [ite_eq_right (by omega), ih (by omega)]

/-- 若 g<t≤g+2K+1，则年龄严格小于容量，按游标倒退 1+年龄得到槽
    g %(2K+1)，且物理读下标也严格小于容量。 -/
theorem ring_read_index {K t g : ℕ} (x : ℕ → ℤ) (hg : g < t) (hl : t ≤ g + (2*K+1)) :
    (ringAfter K x t).count - 1 - g < 2*K+1 ∧
    ((ringAfter K x t).pos + (2*K+1) - 1 - ((ringAfter K x t).count - 1 - g)) % (2*K+1) =
      g % (2*K+1) ∧ g % (2*K+1) < 2*K+1 := by
  rw [(ring_cursor K x t).1, (ring_cursor K x t).2.1]
  refine ⟨by omega, ?_, Nat.mod_lt _ (by omega)⟩
  let C := 2*K+1
  have h₁ : t % C + C - 1 - (t - 1 - g) = t % C + (C - (t-g)) := by omega
  have h₂ : t + (C - (t-g)) = g + C := by omega
  rw [h₁, Nat.mod_add_mod, h₂, Nat.add_mod_right]

/-- 对任意前缀 t、全局下标 g，从零态实际读回的值是最近 2K+1 项内的 x g；
    未来、过期和空历史读回 0，而非同槽位的其他样本。 -/
theorem ring_sample (K : ℕ) (x : ℕ → ℤ) (t g : ℕ) :
    ringSampleAt K (ringAfter K x t) g =
      if g < t ∧ t ≤ g + (2*K+1) then x g else 0 := by
  have hc := (ring_cursor K x t).1
  simp only [ringSampleAt, hc]
  split
  · rw [ite_eq_right (by omega)]
  · split
    · rw [ite_eq_right (by omega)]
    · have live : g < t ∧ t ≤ g + (2*K+1) := by omega
      have hidx := (ring_read_index x live.1 live.2).2.1
      rw [hc] at hidx
      rw [hidx, ring_slot x live.1 live.2, ite_eq_left live]

/-- 刚到 t=q+K+1 时，任意抽头 0≤j≤2K 的环形读取等于全历史 q+j−K
    处的样本；负下标和 ≥L 的下标均为零，不要求 L≥2K+1。 -/
theorem ring_window {K L t q j : ℕ} (x : ℕ → ℤ) (ht : t = q+K+1) (hj : j ∈ taps K) :
    ringTap K (ringAfter K (ringPadded L x) t) q j = ringWindow K L x q j := by
  have hj' : j < 2*K+1 := mem_range.mp hj
  unfold ringTap ringWindow
  split
  · rfl
  · rw [ring_sample, ite_eq_left (by omega)]

/-- 若输入前 L 项的绝对值 ≤ 2^30，对任意中心 q，补零后的 2K+1 项
    仍逐项满足 M4 的合法样本假设。 -/
theorem ring_window_bound {K L : ℕ} {x : ℕ → ℤ} (hx : ∀ i < L, |x i| ≤ 1073741824)
    (q : ℕ) : ∀ j ∈ taps K, |ringWindow K L x q j| ≤ 1073741824 := by
  intro j _
  unfold ringWindow ringPadded
  split
  · norm_num
  · split
    · exact hx _ ‹_›
    · norm_num

/-- 任意相位 p，若 0≤j≤2K，按线性下标 p*(2K+1)+j 读取恰得第 p 行
    第 j 项。实际调度所需的行号和总表长界见 `ring_scheduled_bounds`。 -/
theorem ring_flat_get {K j : ℕ} (bank : ℕ → ℕ → ℤ) (p : ℕ) (hj : j ∈ taps K) :
    ringFlat K bank (p * (2*K+1) + j) = bank p j := by
  have hj' : j < 2*K+1 := mem_range.mp hj
  rw [ringFlat, Nat.add_comm (p * (2*K+1)), Nat.add_mul_div_right _ _ (by omega),
    Nat.div_eq_of_lt hj', Nat.zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj']

/-- 在 t=q+K+1 时，对任意行 p 和 0≤m≤2K+1，实际循环的第 m 个累加值
    等于双端补零历史上前 m 项的整数点积，无样本或系数幅值假设。 -/
theorem ring_acc_prefix {K L t q m : ℕ} (x : ℕ → ℤ) (bank : ℕ → ℕ → ℤ) (p : ℕ)
    (ht : t = q+K+1) (hm : m ≤ 2*K+1) :
    ringAcc K (ringAfter K (ringPadded L x) t) q p (ringFlat K bank) m =
      ∑ j ∈ range m, ringWindow K L x q j * bank p j := by
  induction m with
  | zero => simp [ringAcc]
  | succ j ih =>
    have hj : j ∈ taps K := mem_range.mpr (by omega)
    rw [ringAcc, sum_range_succ, ih (by omega), ring_window x ht hj, ring_flat_get bank p hj]

private theorem ring_clip (v : ℤ) :
    (if v > 1073741824 then 1073741824 else if v < -1073741824 then -1073741824 else v) =
      clampQ v := by
  unfold clampQ
  split_ifs <;> omega

/-- t=q+K+1 时，任意整数行 p 的 2K+1 次乘加、加 2^29 后除 2^30
    向下取整及 ±2^30 削波，精确等于全历史补零窗口上的 M4 `output`。 -/
theorem ring_compute {K L t q : ℕ} (x : ℕ → ℤ) (bank : ℕ → ℕ → ℤ) (p : ℕ)
    (ht : t = q+K+1) :
    ringComputeAt K (ringAfter K (ringPadded L x) t) q p (ringFlat K bank) =
      output K (ringWindow K L x q) (bank p) := by
  rw [ringComputeAt, ring_acc_prefix x bank p ht le_rfl]
  exact ring_clip _

/-- 任意全局输出号 n，若恰好推入 t=⌊nd/u⌋+K+1 项（含尾零），
    按余数选行的环形结果等于双端补零后的 `output`。这是值等式，
    不断言调度器必发出该 n，或无限补零在实际流中都可用。 -/
theorem ring_scheduled {K u d L n t : ℕ} (x : ℕ → ℤ) (bank : ℕ → ℕ → ℤ)
    (ht : t = center u d n + K + 1) :
    ringComputeAt K (ringAfter K (ringPadded L x) t) (center u d n) (phase u d n)
      (ringFlat K bank) = output K (ringWindow K L x (center u d n)) (bank (phase u d n)) :=
  ring_compute x bank (phase u d n) ht

/-- 若 u>0、中心小于真实长度 L，且 t=⌊nd/u⌋+K+1，则不多于 K 个尾零
    即可达到 t，并且相位小于 u，每个系数索引严格小于表长 u*(2K+1)。 -/
theorem ring_scheduled_bounds {K u d L n t : ℕ} (hu : 0 < u) (hq : center u d n < L)
    (ht : t = center u d n + K + 1) :
    t ≤ L+K ∧ phase u d n < u ∧
      ∀ j ∈ taps K, phase u d n * (2*K+1) + j < u * (2*K+1) := by
  have hp : phase u d n < u := Nat.mod_lt _ hu
  refine ⟨by omega, hp, ?_⟩
  intro j hj
  have hj' : j < 2*K+1 := mem_range.mp hj
  have h := Nat.mul_le_mul_right (2*K+1) (Nat.succ_le_of_lt hp)
  rw [Nat.succ_mul] at h
  omega

end Fir
