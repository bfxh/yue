import Yue.Fixed

/-!
`mix` 的实际 `i64` 累加器安全模型：每条贡献经 Q1.30 增益后仍落在 `[-ONE, ONE]`，
64 条贡献之和的绝对值不超过 `64 * ONE = 2^36`，严格小于 `2^63`，因此 `i64`
累加不会溢出。并在其上补混音输出界（出口一次钳位后恒在 `[-ONE, ONE]`）与
`mix_into` 的纯函数校验/写入模型（路数上限优先、逐条 `id → gain → samples`
短路、错误不改写、成功时长度保持且逐槽写入）。只覆盖整数与列表模型，不涉及
Rust `i64` 算术溢出语义、`Vec`/切片、`usize` 或浮点转换。
-/

namespace Yue

/-- 单调放缩 `absLe` 的界。 -/
theorem absLe_mono {x B C : Int} (h : absLe x B) (hBC : B ≤ C) : absLe x C := by
  unfold absLe at h ⊢
  constructor <;> omega

/-- 两个 `[-A, A]`、`[-B, B]` 区间内的数之积落在 `[-A*B, A*B]`。 -/
theorem absLe_mul {a b A B : Int} (hA : 0 ≤ A)
    (ha : absLe a A) (hb : absLe b B) : absLe (a * b) (A * B) := by
  unfold absLe at ha hb ⊢
  constructor
  · by_cases hbnonneg : 0 ≤ b
    · have h1 : (-A) * b ≤ a * b :=
        Int.mul_le_mul_of_nonneg_right (by omega) hbnonneg
      have h2 : (-A) * B ≤ (-A) * b :=
        Int.mul_le_mul_of_nonpos_left (by omega) hb.2
      have h3 : -(A * B) = (-A) * B := (Int.neg_mul A B).symm
      omega
    · have hbneg : b ≤ 0 := by omega
      have h1 : A * b ≤ a * b :=
        Int.mul_le_mul_of_nonpos_right ha.2 hbneg
      have h2 : A * (-B) ≤ A * b :=
        Int.mul_le_mul_of_nonneg_left hb.1 hA
      have h3 : -(A * B) = A * (-B) := by
        rw [Int.mul_neg]
      omega
  · by_cases hbnonneg : 0 ≤ b
    · have h1 : a * b ≤ A * b :=
        Int.mul_le_mul_of_nonneg_right ha.2 hbnonneg
      have h2 : A * b ≤ A * B :=
        Int.mul_le_mul_of_nonneg_left hb.2 hA
      omega
    · have hbneg : b ≤ 0 := by omega
      have h1 : a * b ≤ (-A) * b := by
        have := Int.mul_le_mul_of_nonpos_right ha.1 hbneg
        omega
      have h2 : (-A) * b ≤ (-A) * (-B) := by
        have := Int.mul_le_mul_of_nonpos_left (by omega : -A ≤ 0) (by omega : -B ≤ b)
        -- this : (-A) * b ≤ (-A) * (-B)
        exact this
      have h3 : A * B = (-A) * (-B) := by
        rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
      omega

/-- Q1.30 增益的未削波商仍落在 `[-ONE, ONE]`。 -/
theorem rawGain_bounds {a g : Int} (ha : absLe a ONE) (hg : absLe g ONE) :
    absLe ((a * g + HALF) / ONE) ONE := by
  have hprod : absLe (a * g) (ONE * ONE) :=
    absLe_mul (by unfold ONE; decide) ha hg
  have hpos : (0 : Int) < ONE := one_pos
  have hhalf_pos : 0 < HALF := by unfold HALF; decide
  have hhalf_lt : HALF < ONE := by unfold HALF ONE; decide
  unfold absLe at hprod ⊢
  constructor
  · rw [Int.le_ediv_iff_mul_le hpos]
    have hlow : -(ONE * ONE) ≤ a * g := hprod.1
    have hneg : (-ONE) * ONE = -(ONE * ONE) := Int.neg_mul ONE ONE
    omega
  · rw [Int.ediv_le_iff_le_mul hpos]
    have hhi : a * g ≤ ONE * ONE := hprod.2
    omega

/-- 在合法输入范围内，`gainQ` 的出口削波是恒等，等于 Rust 的算术右移公式。 -/
theorem gainQ_eq_raw {a g : Int} (ha : absLe a ONE) (hg : absLe g ONE) :
    gainQ a g = (a * g + HALF) / ONE := by
  unfold gainQ
  exact clip_eq_self_of_absLe (rawGain_bounds ha hg)

/-- 总线求和模型：按列表顺序相加（对应 `i64` 累加器）。 -/
def sumQ : List Int → Int
  | [] => 0
  | x :: xs => x + sumQ xs

/-- 任意个 `[-ONE, ONE]` 贡献之和的绝对值不超过 `长度 * ONE`。 -/
theorem sumQ_bounds (xs : List Int) (hx : ∀ x ∈ xs, absLe x ONE) :
    absLe (sumQ xs) (xs.length * ONE) := by
  induction xs with
  | nil =>
    unfold sumQ absLe
    decide
  | cons x xs ih =>
    have hxhead : absLe x ONE := hx x (by simp)
    have hxtail : ∀ y ∈ xs, absLe y ONE := by
      intro y hy
      exact hx y (by simp [hy])
    have h1 : absLe (x + sumQ xs) (ONE + xs.length * ONE) :=
      absLe_add hxhead (ih hxtail)
    have e : ONE + (xs.length : Int) * ONE = ((x :: xs).length : Int) * ONE := by
      show ONE + (xs.length : Int) * ONE = ((xs.length + 1 : Nat) : Int) * ONE
      rw [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul, Int.add_comm]
    rw [e] at h1
    exact h1

/-- 最多 64 路贡献时，累加器绝对值不超过 `64 * ONE`。 -/
theorem sumQ_fits_64 (xs : List Int) (hlen : xs.length ≤ 64)
    (hx : ∀ x ∈ xs, absLe x ONE) :
    absLe (sumQ xs) (64 * ONE) := by
  have h := sumQ_bounds xs hx
  apply absLe_mono h
  have hlen' : (xs.length : Int) ≤ 64 := by exact_mod_cast hlen
  exact Int.mul_le_mul_of_nonneg_right hlen' (by unfold ONE; decide)

/-- `64 * ONE = 2^36`，与 `i64` 两端都有巨大余量。 -/
theorem mix_i64_headroom :
    -(9223372036854775808 : Int) < -(64 * ONE) ∧
      (64 * ONE) < 9223372036854775808 := by
  unfold ONE
  decide

/-- 最多 64 路贡献时，实际 `i64` 累加器的值严格落在 `i64` 范围内。 -/
theorem sumQ_in_i64 (xs : List Int) (hlen : xs.length ≤ 64)
    (hx : ∀ x ∈ xs, absLe x ONE) :
    -(9223372036854775808 : Int) < sumQ xs ∧
      sumQ xs < 9223372036854775808 := by
  have h := sumQ_fits_64 xs hlen hx
  have hr := mix_i64_headroom
  unfold absLe at h
  omega

/-! ### 混音输出界与 `mix_into` 校验/写入模型 -/

/-- `mix_into` 的四类输入错误（对应 Rust `MixError`）。 -/
inductive MixError where
  | tooManyVoices
  | idsNotStrictlyIncreasing
  | gainOutOfRange
  | sampleOutOfRange
  deriving DecidableEq

/-- 一条贡献的纯函数模型。 -/
structure Contrib where
  id : Nat
  gain : Int
  samples : List Int
  deriving DecidableEq

/-- 单条总线最多贡献路数。 -/
def MAX_VOICES : Nat := 64

/-- 区间谓词的布尔判定。 -/
def absLeB (x b : Int) : Bool := decide (-b ≤ x ∧ x ≤ b)

theorem absLeB_true_iff {x b : Int} : absLeB x b = true ↔ absLe x b := by
  unfold absLeB absLe
  exact decide_eq_true_iff

/-- 样本列表是否全部落在 `[-ONE, ONE]`。 -/
def samplesOk : List Int → Bool
  | [] => true
  | x :: xs => absLeB x ONE && samplesOk xs

theorem samplesOk_true_iff (xs : List Int) :
    samplesOk xs = true ↔ ∀ x ∈ xs, absLe x ONE := by
  induction xs with
  | nil => simp [samplesOk]
  | cons x xs ih =>
    simp only [samplesOk, Bool.and_eq_true, List.mem_cons]
    constructor
    · intro h y hy
      rcases hy with rfl | hy
      · exact absLeB_true_iff.mp h.1
      · exact ih.mp h.2 y hy
    · intro h
      constructor
      · exact absLeB_true_iff.mpr (h x (Or.inl rfl))
      · exact ih.mpr (fun y hy => h y (Or.inr hy))

/-- 从给定前驱 id 起，贡献列表是否按 `id` 严格升序。 -/
def idsOkFrom : Option Nat → List Contrib → Prop
  | _, [] => True
  | none, c :: rest => idsOkFrom (some c.id) rest
  | some p, c :: rest => p < c.id ∧ idsOkFrom (some c.id) rest

/-- 整条贡献列表按 `id` 严格升序。 -/
def idsOk (cs : List Contrib) : Prop := idsOkFrom none cs

/-- 所有增益都在合法范围内。 -/
def gainsOk (cs : List Contrib) : Prop :=
  ∀ c ∈ cs, absLe c.gain ONE

/-- 所有样本都在合法范围内。 -/
def allSamplesOk (cs : List Contrib) : Prop :=
  ∀ c ∈ cs, ∀ x ∈ c.samples, absLe x ONE

/-- 前驱 id 检查的布尔判定（`none` 表示队首，无约束）。 -/
def prevOk : Option Nat → Nat → Bool
  | none, _ => true
  | some p, id => decide (p < id)

theorem prevOk_true_iff (prev : Option Nat) (id : Nat) :
    prevOk prev id = true ↔
      match prev with
      | none => True
      | some p => p < id := by
  cases prev with
  | none => simp [prevOk]
  | some p => simp [prevOk]

theorem idsOkFrom_cons_iff (prev : Option Nat) (c : Contrib) (rest : List Contrib) :
    idsOkFrom prev (c :: rest) ↔
      prevOk prev c.id = true ∧ idsOkFrom (some c.id) rest := by
  cases prev with
  | none => simp [idsOkFrom, prevOk]
  | some p =>
      simp only [idsOkFrom, prevOk]
      constructor
      · intro h
        exact ⟨decide_eq_true_iff.mpr h.1, h.2⟩
      · intro h
        exact ⟨decide_eq_true_iff.mp h.1, h.2⟩

theorem gainsOk_cons_iff (c : Contrib) (rest : List Contrib) :
    gainsOk (c :: rest) ↔ absLe c.gain ONE ∧ gainsOk rest := by
  unfold gainsOk
  constructor
  · intro h
    constructor
    · exact h c (by simp)
    · intro d hd
      exact h d (by simp [hd])
  · intro h d hd
    rcases List.mem_cons.mp hd with rfl | hmem
    · exact h.1
    · exact h.2 d hmem

theorem allSamplesOk_cons_iff (c : Contrib) (rest : List Contrib) :
    allSamplesOk (c :: rest) ↔
      (∀ x ∈ c.samples, absLe x ONE) ∧ allSamplesOk rest := by
  unfold allSamplesOk
  constructor
  · intro h
    constructor
    · intro x hx
      exact h c (by simp) x hx
    · intro d hd x hx
      exact h d (by simp [hd]) x hx
  · intro h d hd x hx
    rcases List.mem_cons.mp hd with rfl | hmem
    · exact h.1 x hx
    · exact h.2 d hmem x hx

/-- 逐步校验：每个条目内按 `id → gain → samples` 顺序短路，对应 Rust `validate`。 -/
def validateFrom (prev : Option Nat) : List Contrib → Option MixError
  | [] => none
  | c :: rest =>
      if !(prevOk prev c.id) then some .idsNotStrictlyIncreasing
      else if !(absLeB c.gain ONE) then some .gainOutOfRange
      else if !(samplesOk c.samples) then some .sampleOutOfRange
      else validateFrom (some c.id) rest

theorem validateFrom_cons_none (prev : Option Nat) (c : Contrib) (rest : List Contrib)
    (hid : prevOk prev c.id = true) (hg : absLeB c.gain ONE = true)
    (hs : samplesOk c.samples = true) :
    validateFrom prev (c :: rest) = validateFrom (some c.id) rest := by
  simp [validateFrom, hid, hg, hs]

theorem validateFrom_ids_error (prev : Option Nat) (c : Contrib) (rest : List Contrib)
    (hid : prevOk prev c.id = false) :
    validateFrom prev (c :: rest) = some .idsNotStrictlyIncreasing := by
  simp [validateFrom, hid]

theorem validateFrom_gain_error (prev : Option Nat) (c : Contrib) (rest : List Contrib)
    (hid : prevOk prev c.id = true) (hg : absLeB c.gain ONE = false) :
    validateFrom prev (c :: rest) = some .gainOutOfRange := by
  simp [validateFrom, hid, hg]

theorem validateFrom_sample_error (prev : Option Nat) (c : Contrib) (rest : List Contrib)
    (hid : prevOk prev c.id = true) (hg : absLeB c.gain ONE = true)
    (hs : samplesOk c.samples = false) :
    validateFrom prev (c :: rest) = some .sampleOutOfRange := by
  simp [validateFrom, hid, hg, hs]

theorem validateFrom_none_iff (prev : Option Nat) (cs : List Contrib) :
    validateFrom prev cs = none ↔
      idsOkFrom prev cs ∧ gainsOk cs ∧ allSamplesOk cs := by
  induction cs generalizing prev with
  | nil =>
      simp [validateFrom, idsOkFrom, gainsOk, allSamplesOk]
  | cons c rest ih =>
      rw [idsOkFrom_cons_iff, gainsOk_cons_iff, allSamplesOk_cons_iff]
      by_cases hid : prevOk prev c.id = true
      · by_cases hg : absLeB c.gain ONE = true
        · by_cases hs : samplesOk c.samples = true
          · rw [validateFrom_cons_none prev c rest hid hg hs, ih (some c.id)]
            have hgprop : absLe c.gain ONE := absLeB_true_iff.mp hg
            have hsp : ∀ x ∈ c.samples, absLe x ONE := (samplesOk_true_iff _).mp hs
            constructor
            · intro h
              rcases h with ⟨hids, hgains, hsamps⟩
              exact ⟨⟨hid, hids⟩, ⟨hgprop, hgains⟩, hsp, hsamps⟩
            · intro h
              rcases h with ⟨⟨_, hids⟩, ⟨_, hgains⟩, _, hsamps⟩
              exact ⟨hids, hgains, hsamps⟩
          · have hsf : samplesOk c.samples = false := by
              cases h : samplesOk c.samples
              · rfl
              · exact absurd h hs
            have hnots : ¬ ∀ x ∈ c.samples, absLe x ONE := by
              intro h
              have htrue : samplesOk c.samples = true := (samplesOk_true_iff _).mpr h
              simp [hsf] at htrue
            rw [validateFrom_sample_error prev c rest hid hg hsf]
            simp [hid, hnots]
        · have hgf : absLeB c.gain ONE = false := by
            cases h : absLeB c.gain ONE
            · rfl
            · exact absurd h hg
          have hnotg : ¬ absLe c.gain ONE := by
            intro h
            have htrue : absLeB c.gain ONE = true := absLeB_true_iff.mpr h
            simp [hgf] at htrue
          rw [validateFrom_gain_error prev c rest hid hgf]
          simp [hid, hnotg]
      · have hidf : prevOk prev c.id = false := by
          cases h : prevOk prev c.id
          · rfl
          · exact absurd h hid
        rw [validateFrom_ids_error prev c rest hidf]
        simp [hid]

/-- 完整校验模型：先查路数上限，再逐条校验。 -/
def validateM (cs : List Contrib) : Option MixError :=
  if cs.length > MAX_VOICES then some .tooManyVoices
  else validateFrom none cs

theorem validateM_none_iff (cs : List Contrib) :
    validateM cs = none ↔
      cs.length ≤ MAX_VOICES ∧ idsOk cs ∧ gainsOk cs ∧ allSamplesOk cs := by
  unfold validateM idsOk
  by_cases hlen : cs.length > MAX_VOICES
  · have hnotle : ¬ cs.length ≤ MAX_VOICES := by omega
    simp [hlen, hnotle]
  · have hle : cs.length ≤ MAX_VOICES := by omega
    simp [hlen, validateFrom_none_iff, hle]

theorem validateM_too_many (cs : List Contrib) (hlen : MAX_VOICES < cs.length) :
    validateM cs = some .tooManyVoices := by
  have hgt : cs.length > MAX_VOICES := hlen
  simp [validateM, hgt]

/-- 单路贡献在位置 `t` 的增益项；样本不足按 0（静音）补齐。 -/
def gainTermAt (c : Contrib) (t : Nat) : Int :=
  match c.samples[t]? with
  | none => 0
  | some x => (x * c.gain + HALF) / ONE

theorem gainTermAt_bounds {c : Contrib} {t : Nat}
    (hg : absLe c.gain ONE) (hs : ∀ x ∈ c.samples, absLe x ONE) :
    absLe (gainTermAt c t) ONE := by
  unfold gainTermAt
  cases h : c.samples[t]? with
  | none => exact zero_bounds
  | some x =>
      have hx : x ∈ c.samples := List.mem_of_getElem? h
      exact rawGain_bounds (hs x hx) hg

/-- 位置 `t` 的总线未钳位累加值。 -/
def mixAccAt (cs : List Contrib) (t : Nat) : Int :=
  sumQ (cs.map (fun c => gainTermAt c t))

theorem mixAccAt_fits_64 (cs : List Contrib) (t : Nat)
    (hlen : cs.length ≤ 64)
    (hg : ∀ c ∈ cs, absLe c.gain ONE)
    (hs : ∀ c ∈ cs, ∀ x ∈ c.samples, absLe x ONE) :
    absLe (mixAccAt cs t) (64 * ONE) := by
  unfold mixAccAt
  have hmap : ∀ c ∈ cs, absLe (gainTermAt c t) ONE := by
    intro c hc
    exact gainTermAt_bounds (hg c hc) (hs c hc)
  have hlen' : (cs.map (fun c => gainTermAt c t)).length ≤ 64 := by
    simpa [List.length_map] using hlen
  have hmap' : ∀ x ∈ cs.map (fun c => gainTermAt c t), absLe x ONE := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨c, hc, rfl⟩
    exact hmap c hc
  exact sumQ_fits_64 (cs.map (fun c => gainTermAt c t)) hlen' hmap'

theorem mixAccAt_in_i64 (cs : List Contrib) (t : Nat)
    (hlen : cs.length ≤ 64)
    (hg : ∀ c ∈ cs, absLe c.gain ONE)
    (hs : ∀ c ∈ cs, ∀ x ∈ c.samples, absLe x ONE) :
    -(9223372036854775808 : Int) < mixAccAt cs t ∧
      mixAccAt cs t < 9223372036854775808 := by
  unfold mixAccAt
  have hmap : ∀ c ∈ cs, absLe (gainTermAt c t) ONE := by
    intro c hc
    exact gainTermAt_bounds (hg c hc) (hs c hc)
  have hlen' : (cs.map (fun c => gainTermAt c t)).length ≤ 64 := by
    simpa [List.length_map] using hlen
  have hmap' : ∀ x ∈ cs.map (fun c => gainTermAt c t), absLe x ONE := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨c, hc, rfl⟩
    exact hmap c hc
  exact sumQ_in_i64 (cs.map (fun c => gainTermAt c t)) hlen' hmap'

/-- 出口一次钳位后的混音样本。 -/
def mixOutAt (cs : List Contrib) (t : Nat) : Int :=
  clip (mixAccAt cs t)

theorem mixOutAt_bounds (cs : List Contrib) (t : Nat) :
    absLe (mixOutAt cs t) ONE := by
  unfold mixOutAt
  exact clip_bounds (mixAccAt cs t)

/-- 逐槽写入模型：从位置 0 起写入 `n` 个谷位。 -/
def writeSlots (cs : List Contrib) (t : Nat) : Nat → List Int
  | 0 => []
  | n + 1 => mixOutAt cs t :: writeSlots cs (t + 1) n

theorem writeSlots_length (cs : List Contrib) (t n : Nat) :
    (writeSlots cs t n).length = n := by
  induction n generalizing t with
  | zero => simp [writeSlots]
  | succ n ih => simp [writeSlots, ih]

theorem writeSlots_bounds (cs : List Contrib) (t n : Nat) :
    ∀ x ∈ writeSlots cs t n, absLe x ONE := by
  induction n generalizing t with
  | zero => simp [writeSlots]
  | succ n ih =>
      intro x hx
      simp only [writeSlots, List.mem_cons] at hx
      rcases hx with rfl | hmem
      · exact mixOutAt_bounds cs t
      · exact ih (t + 1) x hmem

theorem writeSlots_get? (cs : List Contrib) (t n i : Nat) (hi : i < n) :
    (writeSlots cs t n)[i]? = some (mixOutAt cs (t + i)) := by
  induction n generalizing t i with
  | zero => omega
  | succ n ih =>
      cases i with
      | zero => simp [writeSlots]
      | succ i =>
          have hi' : i < n := by omega
          simp only [writeSlots, List.getElem?_cons_succ]
          rw [ih (t + 1) i hi']
          have hsum : t + 1 + i = t + (i + 1) := by omega
          rw [hsum]

/-- `mix_into` 的校验/写入模型：校验失败不改写缓冲区；成功时写满 `buf.length` 个槽位。 -/
def mixIntoModel (cs : List Contrib) (buf : List Int) : Except MixError (List Int) :=
  match validateM cs with
  | some e => .error e
  | none => .ok (writeSlots cs 0 buf.length)

theorem mixIntoModel_error_of_validate (cs : List Contrib) (buf : List Int) (e : MixError)
    (h : validateM cs = some e) :
    mixIntoModel cs buf = .error e := by
  unfold mixIntoModel
  rw [h]

theorem mixIntoModel_error_iff (cs : List Contrib) (buf : List Int) (e : MixError) :
    mixIntoModel cs buf = .error e ↔ validateM cs = some e := by
  unfold mixIntoModel
  cases validateM cs <;> simp

theorem mixIntoModel_ok_iff (cs : List Contrib) (buf : List Int) :
    (∃ out, mixIntoModel cs buf = .ok out) ↔ validateM cs = none := by
  unfold mixIntoModel
  cases validateM cs <;> simp

theorem mixIntoModel_ok_length (cs : List Contrib) (buf : List Int) (out : List Int)
    (h : mixIntoModel cs buf = .ok out) :
    out.length = buf.length := by
  unfold mixIntoModel at h
  cases hv : validateM cs with
  | none =>
      rw [hv] at h
      simp only [Except.ok.injEq] at h
      rw [← h]
      exact writeSlots_length cs 0 buf.length
  | some e =>
      rw [hv] at h
      simp at h

theorem mixIntoModel_ok_bounds (cs : List Contrib) (buf : List Int) (out : List Int)
    (h : mixIntoModel cs buf = .ok out) :
    ∀ x ∈ out, absLe x ONE := by
  unfold mixIntoModel at h
  cases hv : validateM cs with
  | none =>
      rw [hv] at h
      simp only [Except.ok.injEq] at h
      rw [← h]
      exact writeSlots_bounds cs 0 buf.length
  | some e =>
      rw [hv] at h
      simp at h

theorem mixIntoModel_ok_get (cs : List Contrib) (buf out : List Int) (t : Nat)
    (h : mixIntoModel cs buf = .ok out) (ht : t < buf.length) :
    out[t]? = some (mixOutAt cs t) := by
  unfold mixIntoModel at h
  cases hv : validateM cs with
  | none =>
      rw [hv] at h
      simp only [Except.ok.injEq] at h
      rw [← h]
      simpa using writeSlots_get? cs 0 buf.length t ht
  | some e =>
      rw [hv] at h
      simp at h


/-! ## 离线 `mix` 输出长度上限模型 -/

/-- 离线混音最大输出样本数（与 Rust `MAX_MIX_SAMPLES` 一致）。 -/
def maxMixSamples : Nat := 16_777_216

/-- 对应 `try_mix`：长度超限或输入校验失败返回 `none`，否则写入 `len` 个槽位。 -/
def tryMixModel (cs : List Contrib) (len : Nat) : Option (List Int) :=
  if len ≤ maxMixSamples then
    match validateM cs with
    | none => some (writeSlots cs 0 len)
    | some _ => none
  else none

/-- 输出长度超限时 `tryMixModel` 必定拒绝。 -/
theorem tryMixModel_none_of_too_large (cs : List Contrib) (len : Nat)
    (h : maxMixSamples < len) : tryMixModel cs len = none := by
  unfold tryMixModel
  have hnot : ¬ len ≤ maxMixSamples := by omega
  simp [hnot]

/-- `tryMixModel` 成功时输出长度恰为请求长度且不超过上限。 -/
theorem tryMixModel_ok_length (cs : List Contrib) (len : Nat) (out : List Int)
    (h : tryMixModel cs len = some out) : len ≤ maxMixSamples ∧ out.length = len := by
  unfold tryMixModel at h
  split at h
  · rename_i hlen
    cases hv : validateM cs with
    | none =>
        simp only [hv] at h
        simp only [Option.some.injEq] at h
        subst h
        exact ⟨hlen, writeSlots_length cs 0 len⟩
    | some e => simp [hv] at h
  · simp at h

/-- 成功输出逐槽落在 `[-ONE, ONE]`，且错误/超限时包装函数返回空列表。 -/
theorem tryMixModel_ok_bounds (cs : List Contrib) (len : Nat) (out : List Int)
    (h : tryMixModel cs len = some out) : ∀ x ∈ out, absLe x ONE := by
  unfold tryMixModel at h
  split at h
  · cases hv : validateM cs with
    | none =>
        simp only [hv] at h
        simp only [Option.some.injEq] at h
        subst h
        exact writeSlots_bounds cs 0 len
    | some e => simp [hv] at h
  · simp at h

end Yue
