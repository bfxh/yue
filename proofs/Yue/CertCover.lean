import Yue.Basic

/-!
多相 FIR 严格连续证书的频带量化与规格覆盖整数模型。

对应 Rust `crates/yue-resample/src/cert.rs` 与 `lib.rs` 中
`certify_for_spec`、`covers_spec` / `check_spec` 的频带边界比较：
- 通带上界由 `gridCeil` 向上量化到 `1/bandScale` 网格，保证证书频带覆盖请求通带；
- 阻带下界由 `gridFloor` 向下量化，保证证书从请求阻带下界之前开始覆盖阻带。

本文件只建模量化方向与精确交叉相乘比较（`ratLe`），不建模证书整数谓词本身
（后者见研究工程 `research/resample-error-bound/Fir/Certificate.lean`），
也不建模 Rust 浮点位模式或 `u32` 溢出。
-/

namespace Yue

section CertCover

/-- 频带量化分母 `2^12 = 4096`，与 Rust `cert::BAND_SCALE` 一致。 -/
def bandScale : Nat := 4096

/-- 半采样率在网格上的端点 `2048`。 -/
def bandHalf : Nat := 2048

/-- 请求通带上界 `num / den` 的向上量化网格索引。 -/
def gridCeil (num den : Nat) : Nat :=
  (num * bandScale + (den - 1)) / den

/-- 请求阻带下界 `num / den` 的向下量化网格索引。 -/
def gridFloor (num den : Nat) : Nat :=
  (num * bandScale) / den

/-- 精确有理比较 `aNum / aDen ≤ bNum / bDen`，用交叉相乘表示。 -/
def ratLe (aNum aDen bNum bDen : Nat) : Prop :=
  aNum * bDen ≤ bNum * aDen

/-- 降采样阻带规格：下界与最大幅度增益。 -/
structure StopSpecModel where
  lowNum : Nat
  lowDen : Nat
  ampNum : Nat
  ampDen : Nat
deriving DecidableEq, Repr

/-- 用户请求的完整规格模型（复误差可选，阻带可选）。 -/
structure CoverReq where
  passNum : Nat
  passDen : Nat
  rippleNum : Nat
  rippleDen : Nat
  complexReq : Option (Nat × Nat)
  stop : Option StopSpecModel
deriving DecidableEq, Repr

/-- 证书声明的频带端与误差界模型。 -/
structure CertBoundsModel where
  passNum : Nat
  passDen : Nat
  rippleNum : Nat
  rippleDen : Nat
  complexNum : Nat
  complexDen : Nat
  stopLowNum : Nat
  stopLowDen : Nat
  stopAmpNum : Nat
  stopAmpDen : Nat
deriving DecidableEq, Repr

/-- 证书通带上界是否覆盖请求通带上界。 -/
def CertBoundsModel.passCovered (cert : CertBoundsModel) (req : CoverReq) : Prop :=
  ratLe req.passNum req.passDen cert.passNum cert.passDen

/-- 证书通带纹波界是否不超过请求容差。 -/
def CertBoundsModel.rippleOk (cert : CertBoundsModel) (req : CoverReq) : Prop :=
  ratLe cert.rippleNum cert.rippleDen req.rippleNum req.rippleDen

/-- 证书复误差界是否不超过请求容差；未请求复误差时恒成立。 -/
def CertBoundsModel.complexOk (cert : CertBoundsModel) (req : CoverReq) : Prop :=
  match req.complexReq with
  | none => True
  | some bound => ratLe cert.complexNum cert.complexDen bound.1 bound.2

/-- 证书阻带下界是否不高于请求阻带下界；未请求阻带时恒成立。 -/
def CertBoundsModel.stopbandCovered (cert : CertBoundsModel) (req : CoverReq) : Prop :=
  match req.stop with
  | none => True
  | some stop => ratLe cert.stopLowNum cert.stopLowDen stop.lowNum stop.lowDen

/-- 证书阻带幅度界是否不超过请求容差；未请求阻带时恒成立。 -/
def CertBoundsModel.stopbandAmpOk (cert : CertBoundsModel) (req : CoverReq) : Prop :=
  match req.stop with
  | none => True
  | some stop => ratLe cert.stopAmpNum cert.stopAmpDen stop.ampNum stop.ampDen

/-- 证书覆盖并满足请求规格：五项检查的合取（对应 Rust `SpecCheck::all_ok`）。 -/
def CertBoundsModel.covers (cert : CertBoundsModel) (req : CoverReq) : Prop :=
  cert.passCovered req ∧
    cert.rippleOk req ∧
    cert.complexOk req ∧
    cert.stopbandCovered req ∧
    cert.stopbandAmpOk req

/-- 有理比较自反（分母非零仅用于排除退化输入）。 -/
theorem ratLe_refl (num den : Nat) : ratLe num den num den := by
  unfold ratLe
  exact Nat.le_refl (num * den)

/-- 有理比较传递：`a/b ≤ c/d` 且 `c/d ≤ e/f` 推出 `a/b ≤ e/f`（`d > 0`）。 -/
theorem ratLe_trans {a b c d e f : Nat} (hd : 0 < d)
    (h1 : ratLe a b c d) (h2 : ratLe c d e f) : ratLe a b e f := by
  unfold ratLe at h1 h2 ⊢
  have h1f : a * d * f ≤ c * b * f := Nat.mul_le_mul_right f h1
  have h2b : c * f * b ≤ e * d * b := Nat.mul_le_mul_right b h2
  have hchain : a * f * d ≤ e * b * d := by
    calc
      a * f * d = a * d * f := by ac_rfl
      _ ≤ c * b * f := h1f
      _ = c * f * b := by ac_rfl
      _ ≤ e * d * b := h2b
      _ = e * b * d := by ac_rfl
  exact Nat.le_of_mul_le_mul_right hchain hd

/-- 向上量化下界：`num/den ≤ gridCeil(num,den)/bandScale`（`den > 0`）。 -/
theorem gridCeil_mul_ge (num den : Nat) (hden : 0 < den) :
    num * bandScale ≤ gridCeil num den * den := by
  unfold gridCeil
  have hdm := Nat.div_add_mod (num * bandScale + (den - 1)) den
  have hmod := Nat.mod_lt (num * bandScale + (den - 1)) hden
  rw [Nat.mul_comm] at hdm
  omega

/-- 向上量化最小性：任何覆盖请求的网格索引都不小于 `gridCeil`。 -/
theorem gridCeil_minimal (num den bound : Nat) (hden : 0 < den)
    (h : num * bandScale ≤ bound * den) : gridCeil num den ≤ bound := by
  unfold gridCeil
  rw [Nat.div_le_iff_le_mul hden]
  omega

/-- `gridCeil` 证书端点的通带覆盖：请求通带不超过证书通带。 -/
theorem gridCeil_covers (num den : Nat) (hden : 0 < den) :
    ratLe num den (gridCeil num den) bandScale :=
  gridCeil_mul_ge num den hden

/-- 通带上界不超过半采样率时，向上量化端点不超过 `bandHalf`。 -/
theorem gridCeil_le_half (num den : Nat) (hden : 0 < den)
    (h : 2 * num ≤ den) : gridCeil num den ≤ bandHalf := by
  apply gridCeil_minimal num den bandHalf hden
  have hmul := Nat.mul_le_mul_right bandHalf h
  calc
    num * bandScale = num * (2 * bandHalf) := by
      simp [bandScale, bandHalf]
    _ = (2 * num) * bandHalf := by ac_rfl
    _ ≤ den * bandHalf := hmul
    _ = bandHalf * den := by ac_rfl

/-- 向下量化上界：`gridFloor(num,den)/bandScale ≤ num/den`。 -/
theorem gridFloor_mul_le (num den : Nat) :
    gridFloor num den * den ≤ num * bandScale := by
  unfold gridFloor
  exact Nat.div_mul_le_self (num * bandScale) den

/-- 向下量化最大性：任何不超过请求的网格索引都不大于 `gridFloor`。 -/
theorem gridFloor_maximal (num den bound : Nat) (hden : 0 < den)
    (h : bound * den ≤ num * bandScale) : bound ≤ gridFloor num den := by
  unfold gridFloor
  rw [Nat.le_div_iff_mul_le hden]
  exact h

/-- `gridFloor` 证书端点的阻带覆盖：证书阻带下界不超过请求阻带下界。 -/
theorem gridFloor_covers (num den : Nat) :
    ratLe (gridFloor num den) bandScale num den :=
  gridFloor_mul_le num den

/-- 阻带下界不超过半采样率时，向下量化端点不超过 `bandHalf`。 -/
theorem gridFloor_le_half (num den : Nat) (_hden : 0 < den)
    (h : 2 * num ≤ den) : gridFloor num den ≤ bandHalf := by
  unfold gridFloor
  apply Nat.div_le_of_le_mul
  have hmul := Nat.mul_le_mul_right bandHalf h
  calc
    num * bandScale = (2 * num) * bandHalf := by
      rw [show bandScale = 2 * bandHalf by decide]
      ac_rfl
    _ ≤ den * bandHalf := hmul

/-- 同一请求下向下量化端点不超过向上量化端点。 -/
theorem gridFloor_le_gridCeil (num den : Nat) :
    gridFloor num den ≤ gridCeil num den := by
  unfold gridFloor gridCeil
  exact Nat.div_le_div_right (Nat.le_add_right (num * bandScale) (den - 1))

/-- 向上量化关于有理大小单调不减（`den > 0`）。 -/
theorem gridCeil_mono {a b c d : Nat} (hb : 0 < b) (hd : 0 < d)
    (h : ratLe a b c d) : gridCeil a b ≤ gridCeil c d := by
  apply gridCeil_minimal a b (gridCeil c d) hb
  unfold ratLe at h
  have hceil := gridCeil_mul_ge c d hd
  have hstep : a * d * bandScale ≤ c * b * bandScale :=
    Nat.mul_le_mul_right bandScale h
  have hstep2 : c * b * bandScale ≤ gridCeil c d * d * b := by
    have := Nat.mul_le_mul_right b hceil
    calc
      c * b * bandScale = c * bandScale * b := by ac_rfl
      _ ≤ gridCeil c d * d * b := this
  have hchain : a * bandScale * d ≤ gridCeil c d * b * d := by
    calc
      a * bandScale * d = a * d * bandScale := by ac_rfl
      _ ≤ c * b * bandScale := hstep
      _ ≤ gridCeil c d * d * b := hstep2
      _ = gridCeil c d * b * d := by ac_rfl
  exact Nat.le_of_mul_le_mul_right hchain hd

/-- 向下量化关于有理大小单调不减（`b > 0`、`d > 0`）。 -/
theorem gridFloor_mono {a b c d : Nat} (hb : 0 < b) (hd : 0 < d)
    (h : ratLe a b c d) : gridFloor a b ≤ gridFloor c d := by
  apply gridFloor_maximal c d (gridFloor a b) hd
  unfold ratLe at h
  have hfloor := gridFloor_mul_le a b
  have hstep : a * d * bandScale ≤ c * b * bandScale :=
    Nat.mul_le_mul_right bandScale h
  have hchain : gridFloor a b * d * b ≤ c * bandScale * b := by
    have hleft : gridFloor a b * b * d ≤ a * bandScale * d :=
      Nat.mul_le_mul_right d hfloor
    calc
      gridFloor a b * d * b = gridFloor a b * b * d := by ac_rfl
      _ ≤ a * bandScale * d := hleft
      _ = a * d * bandScale := by ac_rfl
      _ ≤ c * b * bandScale := hstep
      _ = c * bandScale * b := by ac_rfl
  exact Nat.le_of_mul_le_mul_right hchain hb

/-- 网格索引 `369` 对应已有精确频带 `369/4096`，上下量化都不改变它。 -/
theorem grid_exact_369 :
    gridCeil 369 4096 = 369 ∧ gridFloor 369 4096 = 369 := by
  decide

/-- 例子 `18/100` 向上量化为 `738/4096`，覆盖请求通带。 -/
theorem gridCeil_example_18_100 : gridCeil 18 100 = 738 := by decide

/-- 例子 `35/100` 向下量化为 `1433/4096`，从请求阻带下界之前开始覆盖。 -/
theorem gridFloor_example_35_100 : gridFloor 35 100 = 1433 := by decide

/-- 例子 `1/2` 量化到 `bandHalf`。 -/
theorem grid_half_exact : gridCeil 1 2 = bandHalf ∧ gridFloor 1 2 = bandHalf := by
  decide

/-- 零请求的向下量化为零。 -/
theorem gridFloor_zero (den : Nat) : gridFloor 0 den = 0 := by
  unfold gridFloor bandScale
  simp

/-- 若证书通带端点为请求的向上量化值，则 `passCovered` 成立。 -/
theorem passCovered_of_gridCeil {req : CoverReq} {cert : CertBoundsModel}
    (hden : 0 < req.passDen)
    (hpass : cert.passNum = gridCeil req.passNum req.passDen)
    (hscale : cert.passDen = bandScale) : cert.passCovered req := by
  unfold CertBoundsModel.passCovered
  rw [hpass, hscale]
  exact gridCeil_covers req.passNum req.passDen hden

/-- 若证书阻带下界端点为请求的向下量化值，则 `stopbandCovered` 成立。 -/
theorem stopbandCovered_of_gridFloor {req : CoverReq} {cert : CertBoundsModel}
    {stop : StopSpecModel} (hstop : req.stop = some stop)
    (hlow : cert.stopLowNum = gridFloor stop.lowNum stop.lowDen)
    (hscale : cert.stopLowDen = bandScale) : cert.stopbandCovered req := by
  unfold CertBoundsModel.stopbandCovered
  rw [hstop]
  simp only
  rw [hlow, hscale]
  exact gridFloor_covers stop.lowNum stop.lowDen

/-- 五项检查合取展开为逐项合取。 -/
theorem covers_iff_components (cert : CertBoundsModel) (req : CoverReq) :
    cert.covers req ↔
      cert.passCovered req ∧
        cert.rippleOk req ∧
        cert.complexOk req ∧
        cert.stopbandCovered req ∧
        cert.stopbandAmpOk req :=
  Iff.rfl

/-- 通带覆盖可向更低的请求通带弱化（传递性实例）。 -/
theorem passCovered_weaken {cert : CertBoundsModel} {reqA reqC : CoverReq}
    (hmid : 0 < reqC.passDen)
    (hac : ratLe reqA.passNum reqA.passDen reqC.passNum reqC.passDen)
    (hcert : cert.passCovered reqC) : cert.passCovered reqA := by
  unfold CertBoundsModel.passCovered at hcert ⊢
  exact ratLe_trans hmid hac hcert

/-- 阻带幅度界可向更宽的请求容差弱化（传递性实例）。 -/
theorem stopbandAmpOk_weaken {cert : CertBoundsModel} {reqA reqC : CoverReq}
    {stopA stopC : StopSpecModel} (hmid : 0 < stopC.ampDen)
    (hA : reqA.stop = some stopA) (hC : reqC.stop = some stopC)
    (hac : ratLe stopC.ampNum stopC.ampDen stopA.ampNum stopA.ampDen)
    (hcert : cert.stopbandAmpOk reqC) : cert.stopbandAmpOk reqA := by
  unfold CertBoundsModel.stopbandAmpOk at hcert ⊢
  rw [hC] at hcert
  rw [hA]
  simp only
  exact ratLe_trans hmid hcert hac

end CertCover

end Yue
