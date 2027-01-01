module

public import Fir.F64Cmp

set_option maxRecDepth 20000

@[expose] public section

noncomputable section

namespace Fir

/-- `required_ripple_den` 在二进制位模式容差 `b` 上的布尔谓词模型：
    在搜索区间 `[1, MAX_GAIN_DEN]` 内调用 `Rational::le_f64`；区间外按 `true`
    扩展，使 `searchMin` 所需的向上封闭性在全体自然数上成立（搜索不会访问
    区间外的点）。 -/
def rippleOKBF64 (r : Nat) (b : F64Bits) : Bool :=
  if maxGainDenNat < r then true
  else if r = 0 then false
  else leF64 1 (2 * r - 1) b

/-- `required_stop_den` 在二进制位模式容差 `b` 上的布尔谓词模型。 -/
def stopOKBF64 (q : Nat) (b : F64Bits) : Bool :=
  if maxGainDenNat < q then true
  else if q = 0 then false
  else leF64 1 q b

/-- `required_slope` 在二进制位模式容差 `b` 上的布尔谓词模型：
    `error_bound_num(pass_n, slope)` 返回的分子直接与 `ERROR_SCALE` 做
    `Rational::le_f64` 比较。 -/
def slopeOKBF64 (passN slope : Nat) (b : F64Bits) : Bool :=
  match errorBoundNum passN slope with
  | none => false
  | some e => leF64 e errorScaleNat b

/-- `required_ripple_den(limit: f64)` 的位级模型。 -/
def requiredRippleDenF64Model (b : F64Bits) : Option Nat :=
  if rippleOKBF64 maxGainDenNat b then
    some (searchMin (fun r => rippleOKBF64 r b) 1 maxGainDenNat)
  else none

/-- `required_stop_den(limit: f64)` 的位级模型。 -/
def requiredStopDenF64Model (b : F64Bits) : Option Nat :=
  if stopOKBF64 maxGainDenNat b then
    some (searchMin (fun q => stopOKBF64 q b) 1 maxGainDenNat)
  else none

/-- `required_slope(pass_n, limit: f64)` 的位级模型。 -/
def requiredSlopeF64Model (passN : Nat) (b : F64Bits) : Option Nat :=
  if slopeOKBF64 passN maxGainDenNat b then
    some (searchMin (fun s => slopeOKBF64 passN s b)
      (minimumSlope passN) maxGainDenNat)
  else none

/-- 搜索区间内，`rippleOKBF64 r b` 与精确有理谓词
    `RippleOK r b.scaled (2^1074)` 等价。 -/
theorem rippleOKBF64_eq_true_iff {r : Nat} {b : F64Bits}
    (hr1 : 1 ≤ r) (hr : r ≤ maxGainDenNat) (hb : b.WellFormed) :
    rippleOKBF64 r b = true ↔
      RippleOK r b.scaled (2 ^ 1074) := by
  have hden0 : 1 ≤ 2 * r - 1 := by omega
  have hden : 2 * r - 1 ≤ 2 ^ 32 - 1 := by
    unfold maxGainDenNat at hr
    have hpow : (2 : Nat) ^ 32 - 1 ≤ 4294967295 := by norm_num
    omega
  have hnum : (1 : Nat) ≤ 2 ^ 32 - 1 := by norm_num
  have hmax : ¬ maxGainDenNat < r := by omega
  have hrne : r ≠ 0 := by omega
  unfold rippleOKBF64 RippleOK ratioLe
  rw [ite_eq_right hmax, ite_eq_right hrne]
  exact leF64_eq_true_iff hnum hden0 hden hb

/-- 搜索区间内，`stopOKBF64 q b` 与精确有理谓词
    `StopOK q b.scaled (2^1074)` 等价。 -/
theorem stopOKBF64_eq_true_iff {q : Nat} {b : F64Bits}
    (hq1 : 1 ≤ q) (hq : q ≤ maxGainDenNat) (hb : b.WellFormed) :
    stopOKBF64 q b = true ↔
      StopOK q b.scaled (2 ^ 1074) := by
  have hden0 : 1 ≤ q := hq1
  have hden : q ≤ 2 ^ 32 - 1 := by
    unfold maxGainDenNat at hq
    have hpow : (2 : Nat) ^ 32 - 1 ≥ 4294967295 := by norm_num
    omega
  have hnum : (1 : Nat) ≤ 2 ^ 32 - 1 := by norm_num
  have hmax : ¬ maxGainDenNat < q := by omega
  have hqne : q ≠ 0 := by omega
  unfold stopOKBF64 StopOK ratioLe
  rw [ite_eq_right hmax, ite_eq_right hqne]
  exact leF64_eq_true_iff hnum hden0 hden hb

/-- `error_bound_num` 返回的分子总是严格小于 `ERROR_SCALE`。 -/
private theorem errorBoundNum_lt_errorScale {passN slope e : Nat}
    (h : errorBoundNum passN slope = some e) : e < errorScaleNat := by
  have hs : 0 < slope := by
    by_contra h0
    have hz : slope = 0 := by omega
    subst hz
    simp [errorBoundNum] at h
  exact ((errorBoundNum_eq_some_iff hs).mp h).2.2

/-- `slopeOKBF64` 与精确有理谓词
    `SlopeOK passN b.scaled (2^1074)` 在全体斜率上等价。 -/
theorem slopeOKBF64_eq_true_iff {passN slope : Nat} {b : F64Bits}
    (hb : b.WellFormed) :
    slopeOKBF64 passN slope b = true ↔
      SlopeOK passN b.scaled (2 ^ 1074) slope := by
  unfold slopeOKBF64 SlopeOK
  cases he : errorBoundNum passN slope with
  | none => simp
  | some e =>
      have hlt := errorBoundNum_lt_errorScale he
      have hden0 : 1 ≤ errorScaleNat := by norm_num [errorScaleNat]
      have hden : errorScaleNat ≤ 2 ^ 32 - 1 := by norm_num [errorScaleNat]
      have hnum : e ≤ 2 ^ 32 - 1 := by
        have : errorScaleNat ≤ 2 ^ 32 - 1 := by norm_num [errorScaleNat]
        omega
      rw [leF64_eq_true_iff hnum hden0 hden hb]
      constructor
      · intro hle
        exact ⟨e, rfl, hle⟩
      · rintro ⟨e', he', hle'⟩
        cases he'
        exact hle'

/-- 布尔形式：`slopeOKBF64` 与 `slopeOKB` 在精确位模式值上逐点相等。 -/
theorem slopeOKBF64_eq_slopeOKB {passN slope : Nat} {b : F64Bits}
    (hb : b.WellFormed) :
    slopeOKBF64 passN slope b =
      slopeOKB passN b.scaled (2 ^ 1074) slope := by
  have hiff : slopeOKBF64 passN slope b = true ↔
      slopeOKB passN b.scaled (2 ^ 1074) slope = true := by
    rw [slopeOKBF64_eq_true_iff hb, ← slopeOKB_eq_true]
  cases h1 : slopeOKBF64 passN slope b <;>
    cases h2 : slopeOKB passN b.scaled (2 ^ 1074) slope <;>
    simp_all

/-- `required_ripple_den` 位级模型正确性：上界检查通过时返回最小满足
    `RippleOK r b.scaled (2^1074)` 的参数。 -/
theorem requiredRippleDenF64Model_leastOK {b : F64Bits}
    (hb : b.WellFormed)
    (hhi : rippleOKBF64 maxGainDenNat b = true) :
    ∃ r, requiredRippleDenF64Model b = some r ∧
      leastOK (fun r => RippleOK r b.scaled (2 ^ 1074)) r := by
  let ok : Nat → Bool := fun r => rippleOKBF64 r b
  have hmono : ∀ a c, a ≤ c → ok a = true → ok c = true := by
    intro a c hac ha
    by_cases hcmax : maxGainDenNat < c
    · unfold ok rippleOKBF64
      rw [ite_eq_left hcmax]
    · have hamax : ¬ maxGainDenNat < a := by omega
      have ha1 : 1 ≤ a := by
        by_contra hlt
        have ha0 : a = 0 := by omega
        have hfalse : ok a = false := by
          unfold ok rippleOKBF64
          rw [ite_eq_right hamax, ite_eq_left ha0]
        rw [hfalse] at ha
        contradiction
      have hc1 : 1 ≤ c := by omega
      have hcMax : c ≤ maxGainDenNat := by omega
      have haR : RippleOK a b.scaled (2 ^ 1074) :=
        (rippleOKBF64_eq_true_iff ha1 (by omega) hb).mp ha
      have hcR : RippleOK c b.scaled (2 ^ 1074) :=
        RippleOK_mono_up ha1 hac haR
      exact (rippleOKBF64_eq_true_iff hc1 hcMax hb).mpr hcR
  have hbelow : ∀ y < 1, ok y = false := by
    intro y hy
    have hy0 : y = 0 := by omega
    unfold ok rippleOKBF64
    rw [ite_eq_right (by omega : ¬ maxGainDenNat < y),
      ite_eq_left hy0]
  have hleast := searchMin_leastOK (lo := 1) (hi := maxGainDenNat) ok hmono
    (by norm_num [maxGainDenNat]) (by simpa [ok] using hhi) hbelow
  let r0 := searchMin ok 1 maxGainDenNat
  refine ⟨r0, ?_, ?_⟩
  · unfold requiredRippleDenF64Model
    rw [ite_eq_left hhi]
  · have hr_ok : ok r0 = true := hleast.1
    have hr1 : 1 ≤ r0 := by
      by_contra hlt
      have h0 : r0 = 0 := by omega
      have hfalse := hbelow r0 (by omega)
      rw [hfalse] at hr_ok
      contradiction
    have hrMax : r0 ≤ maxGainDenNat := hleast.2 maxGainDenNat (by simpa [ok] using hhi)
    have hrR : RippleOK r0 b.scaled (2 ^ 1074) :=
      (rippleOKBF64_eq_true_iff hr1 hrMax hb).mp hr_ok
    refine ⟨hrR, ?_⟩
    intro y hy
    by_cases hymax : y ≤ maxGainDenNat
    · have hy1 : 1 ≤ y := by
        by_contra hlt
        have hy0 : y = 0 := by omega
        subst hy0
        unfold RippleOK ratioLe at hy
        have hLd : 0 < 2 ^ 1074 := Nat.pow_pos (by decide : 0 < 2)
        simp only [Nat.mul_zero] at hy
        omega
      have hyB : ok y = true :=
        (rippleOKBF64_eq_true_iff hy1 hymax hb).mpr hy
      exact hleast.2 y hyB
    · omega

/-- `required_stop_den` 位级模型正确性：上界检查通过时返回最小满足
    `StopOK q b.scaled (2^1074)` 的参数。 -/
theorem requiredStopDenF64Model_leastOK {b : F64Bits}
    (hb : b.WellFormed)
    (hhi : stopOKBF64 maxGainDenNat b = true) :
    ∃ q, requiredStopDenF64Model b = some q ∧
      leastOK (fun q => StopOK q b.scaled (2 ^ 1074)) q := by
  let ok : Nat → Bool := fun q => stopOKBF64 q b
  have hmono : ∀ a c, a ≤ c → ok a = true → ok c = true := by
    intro a c hac ha
    by_cases hcmax : maxGainDenNat < c
    · unfold ok stopOKBF64
      rw [ite_eq_left hcmax]
    · have hamax : ¬ maxGainDenNat < a := by omega
      have ha1 : 1 ≤ a := by
        by_contra hlt
        have ha0 : a = 0 := by omega
        have hfalse : ok a = false := by
          unfold ok stopOKBF64
          rw [ite_eq_right hamax, ite_eq_left ha0]
        rw [hfalse] at ha
        contradiction
      have hc1 : 1 ≤ c := by omega
      have hcMax : c ≤ maxGainDenNat := by omega
      have haR : StopOK a b.scaled (2 ^ 1074) :=
        (stopOKBF64_eq_true_iff ha1 (by omega) hb).mp ha
      have hcR : StopOK c b.scaled (2 ^ 1074) :=
        StopOK_mono_up hac haR
      exact (stopOKBF64_eq_true_iff hc1 hcMax hb).mpr hcR
  have hbelow : ∀ y < 1, ok y = false := by
    intro y hy
    have hy0 : y = 0 := by omega
    unfold ok stopOKBF64
    rw [ite_eq_right (by omega : ¬ maxGainDenNat < y),
      ite_eq_left hy0]
  have hleast := searchMin_leastOK (lo := 1) (hi := maxGainDenNat) ok hmono
    (by norm_num [maxGainDenNat]) (by simpa [ok] using hhi) hbelow
  let q0 := searchMin ok 1 maxGainDenNat
  refine ⟨q0, ?_, ?_⟩
  · unfold requiredStopDenF64Model
    rw [ite_eq_left hhi]
  · have hq_ok : ok q0 = true := hleast.1
    have hq1 : 1 ≤ q0 := by
      by_contra hlt
      have h0 : q0 = 0 := by omega
      have hfalse := hbelow q0 (by omega)
      rw [hfalse] at hq_ok
      contradiction
    have hqMax : q0 ≤ maxGainDenNat :=
      hleast.2 maxGainDenNat (by simpa [ok] using hhi)
    have hqR : StopOK q0 b.scaled (2 ^ 1074) :=
      (stopOKBF64_eq_true_iff hq1 hqMax hb).mp hq_ok
    refine ⟨hqR, ?_⟩
    intro y hy
    by_cases hymax : y ≤ maxGainDenNat
    · have hy1 : 1 ≤ y := by
        by_contra hlt
        have hy0 : y = 0 := by omega
        subst hy0
        unfold StopOK ratioLe at hy
        have hLd : 0 < 2 ^ 1074 := Nat.pow_pos (by decide : 0 < 2)
        simp only [Nat.mul_zero] at hy
        omega
      have hyB : ok y = true :=
        (stopOKBF64_eq_true_iff hy1 hymax hb).mpr hy
      exact hleast.2 y hyB
    · omega

/-- `required_slope` 位级模型正确性：上界检查通过时返回最小满足
    `SlopeOK passN b.scaled (2^1074)` 的参数。 -/
theorem requiredSlopeF64Model_leastOK {passN : Nat} {b : F64Bits}
    (hn : 0 < passN) (hb : b.WellFormed)
    (hhi : slopeOKBF64 passN maxGainDenNat b = true) :
    ∃ s, requiredSlopeF64Model passN b = some s ∧
      leastOK (SlopeOK passN b.scaled (2 ^ 1074)) s := by
  have hhi' : slopeOKB passN b.scaled (2 ^ 1074) maxGainDenNat = true := by
    rw [← slopeOKBF64_eq_slopeOKB hb]
    exact hhi
  obtain ⟨s, hs, hleast⟩ :=
    requiredSlopeRustModel_leastOK (passN := passN)
      (Ln := b.scaled) (Ld := 2 ^ 1074) hn hhi'
  refine ⟨s, ?_, hleast⟩
  have hmodel : requiredSlopeF64Model passN b =
      requiredSlopeRustModel passN b.scaled (2 ^ 1074) := by
    unfold requiredSlopeF64Model requiredSlopeRustModel requiredSlopeModel
    have hpred : (fun s => slopeOKBF64 passN s b) =
        (fun s => slopeOKB passN b.scaled (2 ^ 1074) s) := by
      funext s
      exact slopeOKBF64_eq_slopeOKB hb
    rw [hpred, slopeOKBF64_eq_slopeOKB
      (passN := passN) (slope := maxGainDenNat) hb]
  rw [hmodel]
  exact hs

/-- 端到端通带证书：`required_ripple_den` 的位级 f64 模型成功时，结合
    精确误差分子与整表 `passOKG` 检查，得到整表 `WithinPass`。 -/
theorem certificate_pass_rows_at_rated_band_required_ripple_f64
    {u K num den n r d ripple slope e : Nat}
    {rows : List (List Int)} {δ : Real} {b : F64Bits}
    (hu : 0 < u) (hv : validBand num den)
    (hq : quantizePassCeil num den = some n)
    (hpick : passPickRatio n = some (r, d))
    (hδ : 0 ≤ δ) (ht : 1 ≤ (ripple : Real) * (2 * δ - δ ^ 2))
    (_hrows : rows.length = u)
    (hwell : b.WellFormed)
    (hrippleHi : rippleOKBF64 maxGainDenNat b = true)
    (hrippleModel : requiredRippleDenF64Model b = some ripple)
    (hok : ∀ p < u,
      passOKG u K ((d : Int) - (r : Int)) (r : Int) (d : Int) ripple slope p
        (rowAt rows p) = true)
    (herror : errorBoundNum n slope = some e) :
    ∀ p < u, ∀ ω : Real,
      |ω| ≤ 2 * Real.pi * ((num : Real) / (den : Real)) →
      WithinPass K (frac u p) (rowAt rows p) ω δ slope
        ((e : Real) / (errorScaleNat : Real)) := by
  obtain ⟨s, hmodelS, hleastS⟩ :=
    requiredRippleDenF64Model_leastOK hwell hrippleHi
  have hseq : s = ripple := by
    rw [hmodelS] at hrippleModel
    injection hrippleModel
  rw [hseq] at hleastS
  have hOK : rippleOKB ripple b.scaled (2 ^ 1074) = true :=
    (rippleOKB_eq_true).mpr hleastS.1
  have hLd : 0 < 2 ^ 1074 := Nat.pow_pos (by decide : 0 < 2)
  have hrNat : 0 < ripple := by
    by_contra h0
    have hz : ripple = 0 := by omega
    subst hz
    rw [rippleOKB_zero_false (Ln := b.scaled) hLd] at hOK
    contradiction
  have hr : 0 < (ripple : Real) := by exact_mod_cast hrNat
  exact certificate_pass_rows_at_rated_band_error_bound (u := u) (K := K)
    (num := num) (den := den) (n := n) (r := r) (d := d) (ripple := ripple)
    (slope := slope) (e := e) (rows := rows) (δ := δ)
    hu hv hq hpick hr hδ ht _hrows hok herror

/-- 端到端阻带证书：`required_stop_den` 的位级 f64 模型成功时，结合整表
    `stopOKG` 检查，得到整表阻带幅度界。 -/
theorem certificate_stop_rows_at_rated_band_required_stop_f64
    {u K num den n r d q : Nat}
    {rows : List (List Int)} {ω : Real} {b : F64Bits}
    (hv : validBand num den)
    (hq : quantizeStopFloor num den = some n)
    (hpick : stopPickRatio n = some (r, d))
    (_hrows : rows.length = u)
    (hlen : ∀ p < u, (rowAt rows p).length = 2 * K + 1)
    (hwell : b.WellFormed)
    (hstopHi : stopOKBF64 maxGainDenNat b = true)
    (hstopModel : requiredStopDenF64Model b = some q)
    (hok : ∀ p < u,
      stopOKG ((r : Int) - (d : Int)) (r : Int) (d : Int) q
        (rowAt rows p) = true)
    (hreq : 2 * Real.pi * ((num : Real) / (den : Real)) ≤ |ω|)
    (hpi : |ω| ≤ Real.pi) :
    ∀ p < u, ∀ a : Real,
      ‖H K a (coeff (rowAt rows p)) ω‖ ≤ 1 / (q : Real) := by
  obtain ⟨s, hmodelS, hleastS⟩ :=
    requiredStopDenF64Model_leastOK hwell hstopHi
  have hseq : s = q := by
    rw [hmodelS] at hstopModel
    injection hstopModel
  rw [hseq] at hleastS
  have hOK : stopOKB q b.scaled (2 ^ 1074) = true :=
    (stopOKB_eq_true).mpr hleastS.1
  have hLd : 0 < 2 ^ 1074 := Nat.pow_pos (by decide : 0 < 2)
  have hqNat : 0 < q := by
    by_contra h0
    have hz : q = 0 := by omega
    subst hz
    rw [stopOKB_zero_false (Ln := b.scaled) hLd] at hOK
    contradiction
  exact certificate_stop_rows_at_rated_band (u := u) (K := K) (num := num)
    (den := den) (n := n) (r := r) (d := d) (q := q) (rows := rows)
    hv hq hpick _hrows hqNat hlen hok hreq hpi

/-- 端到端通带证书：`required_slope` 的位级 f64 模型成功时，返回误差分子、
    最小阈值性质与整表 `WithinPass`。 -/
theorem certificate_pass_rows_at_rated_band_required_slope_f64
    {u K num den n r d ripple slope : Nat}
    {rows : List (List Int)} {δ : Real} {b : F64Bits}
    (hu : 0 < u) (hv : validBand num den)
    (hq : quantizePassCeil num den = some n)
    (hpick : passPickRatio n = some (r, d))
    (hr : 0 < (ripple : Real))
    (hδ : 0 ≤ δ) (ht : 1 ≤ (ripple : Real) * (2 * δ - δ ^ 2))
    (_hrows : rows.length = u)
    (hok : ∀ p < u,
      passOKG u K ((d : Int) - (r : Int)) (r : Int) (d : Int) ripple slope p
        (rowAt rows p) = true)
    (hwell : b.WellFormed)
    (hhi : slopeOKBF64 n maxGainDenNat b = true)
    (hmodel : requiredSlopeF64Model n b = some slope) :
    ∃ e, errorBoundNum n slope = some e ∧
      leastOK (SlopeOK n b.scaled (2 ^ 1074)) slope ∧
      ∀ p < u, ∀ ω : Real,
        |ω| ≤ 2 * Real.pi * ((num : Real) / (den : Real)) →
        WithinPass K (frac u p) (rowAt rows p) ω δ slope
          ((e : Real) / (errorScaleNat : Real)) := by
  have hn0 : 0 < n := ((quantizePassCeil_eq_some_iff hv).mp hq).2.1
  obtain ⟨s, hmodelS, hleastS⟩ :=
    requiredSlopeF64Model_leastOK hn0 hwell hhi
  have hseq : s = slope := by
    rw [hmodelS] at hmodel
    injection hmodel
  rw [hseq] at hleastS
  obtain ⟨e, he, _⟩ := hleastS.1
  refine ⟨e, he, hleastS, ?_⟩
  exact certificate_pass_rows_at_rated_band_error_bound (u := u) (K := K)
    (num := num) (den := den) (n := n) (r := r) (d := d) (ripple := ripple)
    (slope := slope) (e := e) (rows := rows) (δ := δ)
    hu hv hq hpick hr hδ ht _hrows hok he

end Fir
