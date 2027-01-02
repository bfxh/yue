module

public import Fir.F64Cmp
public import Fir.RatioCovers

set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false

/-!
`ContinuousCertificate` 的完整字段模型与 `check_spec` 的逐项 `le_f64` /
`ge_f64` 连接。证书的五个有理界使用 `RatBound`（对应 Rust `Rational` 的
`u32` 分子/分母），设计规格使用 `DesignSpecModel`（对应 `DesignSpec` 的
binary64 位模式与可选复误差/阻带字段）。`checkSpecModel` 与 Rust
`ContinuousCertificate::check_spec` 逐分支一致，并把每一项比较归约到
`F64Cmp` 的 `leF64` / `geF64` 位级比较模型。
-/

@[expose] public section

noncomputable section

namespace Fir

/-- Lean model of Rust `Rational { numerator: u32, denominator: u32 }`. -/
structure RatBound where
  num : Nat
  den : Nat
  deriving Repr, DecidableEq

/-- Legal `u32`-range rational: numerator and denominator fit `u32`, denominator
    is nonzero. -/
def RatBound.WellFormed (r : RatBound) : Prop :=
  r.num ≤ 2 ^ 32 - 1 ∧ 1 ≤ r.den ∧ r.den ≤ 2 ^ 32 - 1

/-- `Rational::le_f64` called on this rational bound. -/
def RatBound.leF64 (r : RatBound) (b : F64Bits) : Bool :=
  Fir.leF64 r.num r.den b

/-- `Rational::ge_f64` called on this rational bound. -/
def RatBound.geF64 (r : RatBound) (b : F64Bits) : Bool :=
  Fir.geF64 r.num r.den b

/-- Lean model of Rust `CertifiedStopband`. -/
structure CertifiedStopbandModel where
  lowCycles : RatBound
  highCycles : RatBound
  amplitudeBound : RatBound
  deriving Repr, DecidableEq

/-- Lean model of Rust `ContinuousCertificate`, including all fields. -/
structure ContinuousCertificateModel where
  up : Nat
  down : Nat
  halfLen : Nat
  passbandHigh : RatBound
  passbandRippleBound : RatBound
  passbandComplexErrorBound : RatBound
  passbandDerivativeBound : RatBound
  stopband : Option CertifiedStopbandModel
  deriving Repr, DecidableEq

/-- Lean model of Rust `StopbandSpec`. -/
structure StopRequestModel where
  cycles : F64Bits
  maxGain : F64Bits
  deriving Repr, DecidableEq

/-- Lean model of Rust `DesignSpec` fields compared by `check_spec`. -/
structure DesignSpecModel where
  passbandCycles : F64Bits
  maxPassbandRipple : F64Bits
  maxPassbandComplexError : Option F64Bits
  stopband : Option StopRequestModel
  deriving Repr, DecidableEq

/-- Return `true` when every rational bound and binary64 bit pattern occupies
    its legal `u32` / nonnegative-finite domain. -/
def ContinuousCertificateModel.WellFormed (c : ContinuousCertificateModel) : Prop :=
  c.passbandHigh.WellFormed ∧
  c.passbandRippleBound.WellFormed ∧
  c.passbandComplexErrorBound.WellFormed ∧
  c.passbandDerivativeBound.WellFormed ∧
  ∀ st, c.stopband = some st →
    st.lowCycles.WellFormed ∧ st.highCycles.WellFormed ∧
      st.amplitudeBound.WellFormed

def CertifiedStopbandModel.WellFormed (st : CertifiedStopbandModel) : Prop :=
  st.lowCycles.WellFormed ∧ st.highCycles.WellFormed ∧
    st.amplitudeBound.WellFormed

def DesignSpecModel.WellFormed (s : DesignSpecModel) : Prop :=
  s.passbandCycles.WellFormed ∧
  s.maxPassbandRipple.WellFormed ∧
  (∀ b, s.maxPassbandComplexError = some b → b.WellFormed) ∧
  (∀ st, s.stopband = some st →
    st.cycles.WellFormed ∧ st.maxGain.WellFormed)

/-- Lean mirror of `ContinuousCertificate::check_spec`. -/
def checkSpecModel (cert : ContinuousCertificateModel)
    (spec : DesignSpecModel) : SpecCheckModel :=
  { passbandCovered := cert.passbandHigh.geF64 spec.passbandCycles
    rippleOk := cert.passbandRippleBound.leF64 spec.maxPassbandRipple
    complexOk :=
      match spec.maxPassbandComplexError with
      | none => true
      | some limit => cert.passbandComplexErrorBound.leF64 limit
    stopbandCovered :=
      match cert.stopband, spec.stopband with
      | none, none => true
      | some certified, some requested =>
          certified.lowCycles.leF64 requested.cycles
      | _, _ => false
    stopbandAmplitudeOk :=
      match cert.stopband, spec.stopband with
      | none, none => true
      | some certified, some requested =>
          certified.amplitudeBound.leF64 requested.maxGain
      | _, _ => false }

/-- Build the full certificate field model that `certify_with_mode` assigns
    after the pass/stop maximization: bands are `n/4096` and `stopN/4096`,
    ripple is `1/(2*ripple-1)`, complex error is that same bound on symmetric
    rows and `errNum/ERROR_SCALE` otherwise, derivative bound is `1/slope`, and
    the optional stopband carries `1/q`. -/
def certificateOfCore
    (up down K n stopN : Nat) (rows : List (List ℤ))
    (res : CoreResult) : ContinuousCertificateModel :=
  let rippleBound : RatBound := ⟨1, 2 * res.ripple - 1⟩
  let complexBound : RatBound :=
    if symmetricRow up K rows then rippleBound
    else ⟨res.errNum, errorScaleNat⟩
  { up := up
    down := down
    halfLen := K
    passbandHigh := ⟨n, bandScaleNat⟩
    passbandRippleBound := rippleBound
    passbandComplexErrorBound := complexBound
    passbandDerivativeBound := ⟨1, res.slope⟩
    stopband :=
      match res.stopQ with
      | none => none
      | some q =>
          some { lowCycles := ⟨stopN, bandScaleNat⟩
                 highCycles := ⟨1, 2⟩
                 amplitudeBound := ⟨1, q⟩ } }

/-- Passband coverage comparison reduced to `geF64`. -/
theorem checkSpecModel_passbandCovered_eq_true_iff
    {cert : ContinuousCertificateModel} {spec : DesignSpecModel}
    (hc : cert.passbandHigh.WellFormed)
    (hs : spec.passbandCycles.WellFormed) :
    (checkSpecModel cert spec).passbandCovered = true ↔
      spec.passbandCycles.scaled * cert.passbandHigh.den ≤
        cert.passbandHigh.num * 2 ^ 1074 := by
  unfold checkSpecModel RatBound.geF64
  exact geF64_eq_true_iff hc.1 hc.2.1 hc.2.2 hs

/-- Ripple comparison reduced to `leF64`. -/
theorem checkSpecModel_rippleOk_eq_true_iff
    {cert : ContinuousCertificateModel} {spec : DesignSpecModel}
    (hc : cert.passbandRippleBound.WellFormed)
    (hs : spec.maxPassbandRipple.WellFormed) :
    (checkSpecModel cert spec).rippleOk = true ↔
      cert.passbandRippleBound.num * 2 ^ 1074 ≤
        spec.maxPassbandRipple.scaled * cert.passbandRippleBound.den := by
  unfold checkSpecModel RatBound.leF64
  exact leF64_eq_true_iff hc.1 hc.2.1 hc.2.2 hs

/-- Complex-error comparison: no requested limit passes; otherwise it reduces
    to `leF64` on the certificate complex error bound. -/
theorem checkSpecModel_complexOk_eq_true_iff
    {cert : ContinuousCertificateModel} {spec : DesignSpecModel}
    (hc : cert.passbandComplexErrorBound.WellFormed)
    (hs : ∀ b, spec.maxPassbandComplexError = some b → b.WellFormed) :
    (checkSpecModel cert spec).complexOk = true ↔
      match spec.maxPassbandComplexError with
      | none => True
      | some limit =>
          cert.passbandComplexErrorBound.num * 2 ^ 1074 ≤
            limit.scaled * cert.passbandComplexErrorBound.den := by
  unfold checkSpecModel RatBound.leF64
  cases h : spec.maxPassbandComplexError with
  | none => simp
  | some limit =>
      simp only
      rw [leF64_eq_true_iff hc.1 hc.2.1 hc.2.2 (hs limit h)]

/-- Stopband coverage comparison: both absent passes, both present reduces to
    `leF64` on the certified stop lower bound, and mismatched presence fails. -/
theorem checkSpecModel_stopbandCovered_eq_true_iff
    {cert : ContinuousCertificateModel} {spec : DesignSpecModel}
    (hc : ∀ st, cert.stopband = some st → st.lowCycles.WellFormed)
    (hs : ∀ st, spec.stopband = some st → st.cycles.WellFormed) :
    (checkSpecModel cert spec).stopbandCovered = true ↔
      match cert.stopband, spec.stopband with
      | none, none => True
      | some certified, some requested =>
          certified.lowCycles.num * 2 ^ 1074 ≤
            requested.cycles.scaled * certified.lowCycles.den
      | _, _ => False := by
  unfold checkSpecModel RatBound.leF64
  cases hcst : cert.stopband with
  | none =>
      cases hrst : spec.stopband with
      | none => simp
      | some requested => simp
  | some certified =>
      cases hrst : spec.stopband with
      | none => simp
      | some requested =>
          simp only
          exact leF64_eq_true_iff (hc certified hcst).1 (hc certified hcst).2.1
            (hc certified hcst).2.2 (hs requested hrst)

/-- Stopband amplitude comparison: both absent passes, both present reduces to
    `leF64` on the certified amplitude bound, and mismatched presence fails. -/
theorem checkSpecModel_stopbandAmplitudeOk_eq_true_iff
    {cert : ContinuousCertificateModel} {spec : DesignSpecModel}
    (hc : ∀ st, cert.stopband = some st → st.amplitudeBound.WellFormed)
    (hs : ∀ st, spec.stopband = some st → st.maxGain.WellFormed) :
    (checkSpecModel cert spec).stopbandAmplitudeOk = true ↔
      match cert.stopband, spec.stopband with
      | none, none => True
      | some certified, some requested =>
          certified.amplitudeBound.num * 2 ^ 1074 ≤
            requested.maxGain.scaled * certified.amplitudeBound.den
      | _, _ => False := by
  unfold checkSpecModel RatBound.leF64
  cases hcst : cert.stopband with
  | none =>
      cases hrst : spec.stopband with
      | none => simp
      | some requested => simp
  | some certified =>
      cases hrst : spec.stopband with
      | none => simp
      | some requested =>
          simp only
          exact leF64_eq_true_iff (hc certified hcst).1 (hc certified hcst).2.1
            (hc certified hcst).2.2 (hs requested hrst)

/-- Complete `covers_spec` characterization: all five checks are the exact
    binary64-encoded rational inequalities from `leF64` / `geF64`. -/
theorem checkSpecModel_allOk_eq_true_iff
    {cert : ContinuousCertificateModel} {spec : DesignSpecModel}
    (hc : cert.WellFormed) (hs : spec.WellFormed) :
    (checkSpecModel cert spec).allOk = true ↔
      (spec.passbandCycles.scaled * cert.passbandHigh.den ≤
          cert.passbandHigh.num * 2 ^ 1074) ∧
      (cert.passbandRippleBound.num * 2 ^ 1074 ≤
          spec.maxPassbandRipple.scaled * cert.passbandRippleBound.den) ∧
      (match spec.maxPassbandComplexError with
       | none => True
       | some limit =>
           cert.passbandComplexErrorBound.num * 2 ^ 1074 ≤
             limit.scaled * cert.passbandComplexErrorBound.den) ∧
      (match cert.stopband, spec.stopband with
       | none, none => True
       | some certified, some requested =>
           certified.lowCycles.num * 2 ^ 1074 ≤
             requested.cycles.scaled * certified.lowCycles.den
       | _, _ => False) ∧
      (match cert.stopband, spec.stopband with
       | none, none => True
       | some certified, some requested =>
           certified.amplitudeBound.num * 2 ^ 1074 ≤
             requested.maxGain.scaled * certified.amplitudeBound.den
       | _, _ => False) := by
  unfold SpecCheckModel.allOk
  simp only [Bool.and_eq_true]
  have hpass := checkSpecModel_passbandCovered_eq_true_iff
    (cert := cert) (spec := spec) hc.1 hs.1
  have hrip := checkSpecModel_rippleOk_eq_true_iff
    (cert := cert) (spec := spec) hc.2.1 hs.2.1
  have hcomplex := checkSpecModel_complexOk_eq_true_iff
    (cert := cert) (spec := spec) hc.2.2.1 hs.2.2.1
  have hstopCov := checkSpecModel_stopbandCovered_eq_true_iff
    (cert := cert) (spec := spec)
    (fun st hst => (hc.2.2.2.2 st hst).1) (fun st hst => (hs.2.2.2 st hst).1)
  have hstopAmp := checkSpecModel_stopbandAmplitudeOk_eq_true_iff
    (cert := cert) (spec := spec)
    (fun st hst => (hc.2.2.2.2 st hst).2.2)
    (fun st hst => (hs.2.2.2 st hst).2)
  constructor
  · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
    exact ⟨hpass.mp h1, hrip.mp h2, hcomplex.mp h3, hstopCov.mp h4, hstopAmp.mp h5⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨⟨⟨⟨hpass.mpr h1, hrip.mpr h2⟩, hcomplex.mpr h3⟩, hstopCov.mpr h4⟩,
      hstopAmp.mpr h5⟩

end Fir
