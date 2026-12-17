import Yue.Basic
import Yue.Wire

/-!
C1 64 字节 ABI 解码的字节级错误优先级模型。

复用 `Yue.Wire` 的 `abiV1Bytes`、`fromLE`、`takeN`、`dropN`，按与 Rust
`yue_phys::decode_abi_impulse_v1` 相同的顺序建模：

长度 → 版本 → flags → frame → 保留区 → position 有限性 → normal 有限性 →
energy 有限性 → energy 范围 → normal 单位长度。

浮点有限性、能量范围与法线单位长度以抽象布尔谓词表示，不建模 IEEE-754
位模式、`1e-6` 容差或 Rust 的 `f32` 运算。
-/

namespace Yue

section AbiDecode

/-- C1 解码错误（按校验优先级列出）。 -/
inductive AbiDecodeError where
  | length (got : Nat)
  | version (got : Nat)
  | badFlags (got : Nat)
  | frameRange (frame frameCount : Nat)
  | badReserved
  | nonFinitePosition
  | nonFiniteNormal
  | nonFiniteEnergy
  | energyRange
  | normalNotUnit
deriving DecidableEq, Repr

/-- C1 解码成功后的整数字段模型（浮点字段保留其原始 32 位整数值）。 -/
structure AbiDecoded where
  abiVersion : Nat
  flags : Nat
  frame : Nat
  pos0 : Nat
  pos1 : Nat
  pos2 : Nat
  norm0 : Nat
  norm1 : Nat
  norm2 : Nat
  energy : Nat
  materialId : Nat
deriving DecidableEq, Repr

/-- 从原始字节表按偏移与宽度取一个小端整数字段。 -/
def abiField (bytes : List Nat) (offset width : Nat) : Nat :=
  fromLE (takeN width (dropN offset bytes))

/-- 字节表是否全为零。 -/
def allZero : List Nat → Bool
  | [] => true
  | b :: rest => (b == 0) && allZero rest

/-- `allZero` 为真当且仅当列表中每个字节都为零。 -/
theorem allZero_eq_true_iff : ∀ (xs : List Nat),
    allZero xs = true ↔ ∀ b ∈ xs, b = 0 := by
  intro xs
  induction xs with
  | nil => simp [allZero]
  | cons b rest ih =>
      simp only [allZero, Bool.and_eq_true, beq_iff_eq, List.mem_cons, ih]
      constructor
      · intro h x hx
        rcases hx with rfl | htail
        · exact h.1
        · exact h.2 x htail
      · intro h
        constructor
        · exact h b (by simp)
        · intro x hx
          exact h x (by simp [hx])

/-- 保留区校验：偏移 48 的 4 字节为零，且偏移 52 起的 12 字节全零。 -/
def abiReservedOk (bytes : List Nat) : Bool :=
  (abiField bytes 48 4 == 0) && allZero (takeN 12 (dropN 52 bytes))

/-- 保留区通过当且仅当 `reserved0 == 0` 且 `reserved1[12]` 全零。 -/
theorem abiReservedOk_eq_true_iff (bytes : List Nat) :
    abiReservedOk bytes = true ↔
      abiField bytes 48 4 = 0 ∧ ∀ b ∈ takeN 12 (dropN 52 bytes), b = 0 := by
  simp [abiReservedOk, Bool.and_eq_true, beq_iff_eq, allZero_eq_true_iff]

/-- `position[3]` 三个分量是否都满足抽象有限性谓词。 -/
def abiPositionFinite (bytes : List Nat) (posFinite : Nat → Bool) : Bool :=
  posFinite (abiField bytes 16 4) && posFinite (abiField bytes 20 4) &&
    posFinite (abiField bytes 24 4)

/-- `normal[3]` 三个分量是否都满足抽象有限性谓词。 -/
def abiNormalFinite (bytes : List Nat) (normFinite : Nat → Bool) : Bool :=
  normFinite (abiField bytes 28 4) && normFinite (abiField bytes 32 4) &&
    normFinite (abiField bytes 36 4)

/-- 按与 Rust 实现相同的顺序校验 C1 64 字节结构体。 -/
def abiDecode (bytes : List Nat) (frameCount : Nat)
    (posFinite normFinite energyFinite energyInRange : Nat → Bool)
    (normalUnit : Nat → Nat → Nat → Bool) : Except AbiDecodeError AbiDecoded :=
  if bytes.length ≠ abiV1Bytes then
    .error (.length bytes.length)
  else
    let abiVersion := abiField bytes 0 4
    let flags := abiField bytes 4 4
    let frame := abiField bytes 8 8
    if abiVersion ≠ 1 then
      .error (.version abiVersion)
    else if 1 < flags then
      .error (.badFlags flags)
    else if frameCount ≤ frame then
      .error (.frameRange frame frameCount)
    else if abiReservedOk bytes = false then
      .error .badReserved
    else if abiPositionFinite bytes posFinite = false then
      .error .nonFinitePosition
    else if abiNormalFinite bytes normFinite = false then
      .error .nonFiniteNormal
    else if energyFinite (abiField bytes 40 4) = false then
      .error .nonFiniteEnergy
    else if energyInRange (abiField bytes 40 4) = false then
      .error .energyRange
    else if normalUnit (abiField bytes 28 4) (abiField bytes 32 4)
        (abiField bytes 36 4) = false then
      .error .normalNotUnit
    else
      .ok {
        abiVersion := abiVersion,
        flags := flags,
        frame := frame,
        pos0 := abiField bytes 16 4,
        pos1 := abiField bytes 20 4,
        pos2 := abiField bytes 24 4,
        norm0 := abiField bytes 28 4,
        norm1 := abiField bytes 32 4,
        norm2 := abiField bytes 36 4,
        energy := abiField bytes 40 4,
        materialId := abiField bytes 44 4,
      }

/-- 长度错误优先于其余所有字段校验。 -/
theorem abiDecode_length_priority (bytes : List Nat) (frameCount : Nat)
    (posFinite normFinite energyFinite energyInRange : Nat → Bool)
    (normalUnit : Nat → Nat → Nat → Bool)
    (h : bytes.length ≠ abiV1Bytes) :
    abiDecode bytes frameCount posFinite normFinite energyFinite energyInRange normalUnit =
      .error (.length bytes.length) := by
  simp [abiDecode, h]

/-- 长度正确时，版本错误优先于 flags/frame/保留区/浮点校验。 -/
theorem abiDecode_version_priority (bytes : List Nat) (frameCount : Nat)
    (posFinite normFinite energyFinite energyInRange : Nat → Bool)
    (normalUnit : Nat → Nat → Nat → Bool)
    (hlen : bytes.length = abiV1Bytes) (hversion : abiField bytes 0 4 ≠ 1) :
    abiDecode bytes frameCount posFinite normFinite energyFinite energyInRange normalUnit =
      .error (.version (abiField bytes 0 4)) := by
  simp [abiDecode, hlen, hversion]

/-- 版本正确时，flags 错误优先于 frame/保留区/浮点校验。 -/
theorem abiDecode_flags_priority (bytes : List Nat) (frameCount : Nat)
    (posFinite normFinite energyFinite energyInRange : Nat → Bool)
    (normalUnit : Nat → Nat → Nat → Bool)
    (hlen : bytes.length = abiV1Bytes) (hversion : abiField bytes 0 4 = 1)
    (hflags : 1 < abiField bytes 4 4) :
    abiDecode bytes frameCount posFinite normFinite energyFinite energyInRange normalUnit =
      .error (.badFlags (abiField bytes 4 4)) := by
  simp [abiDecode, hlen, hversion, hflags]

/-- flags 合法时，frame 越界优先于保留区/浮点校验。 -/
theorem abiDecode_frame_priority (bytes : List Nat) (frameCount : Nat)
    (posFinite normFinite energyFinite energyInRange : Nat → Bool)
    (normalUnit : Nat → Nat → Nat → Bool)
    (hlen : bytes.length = abiV1Bytes) (hversion : abiField bytes 0 4 = 1)
    (hflags : ¬ 1 < abiField bytes 4 4)
    (hframe : frameCount ≤ abiField bytes 8 8) :
    abiDecode bytes frameCount posFinite normFinite energyFinite energyInRange normalUnit =
      .error (.frameRange (abiField bytes 8 8) frameCount) := by
  simp [abiDecode, hlen, hversion, hflags, hframe]

/-- 保留区错误优先于 position/normal/energy 的有限性、范围与法线校验。 -/
theorem abiDecode_reserved_priority (bytes : List Nat) (frameCount : Nat)
    (posFinite normFinite energyFinite energyInRange : Nat → Bool)
    (normalUnit : Nat → Nat → Nat → Bool)
    (hlen : bytes.length = abiV1Bytes) (hversion : abiField bytes 0 4 = 1)
    (hflags : ¬ 1 < abiField bytes 4 4)
    (hframe : ¬ frameCount ≤ abiField bytes 8 8)
    (hreserved : abiReservedOk bytes = false) :
    abiDecode bytes frameCount posFinite normFinite energyFinite energyInRange normalUnit =
      .error .badReserved := by
  simp [abiDecode, hlen, hversion, hflags, hframe, hreserved]

/-- position 非有限优先于 normal/energy 校验。 -/
theorem abiDecode_position_priority (bytes : List Nat) (frameCount : Nat)
    (posFinite normFinite energyFinite energyInRange : Nat → Bool)
    (normalUnit : Nat → Nat → Nat → Bool)
    (hlen : bytes.length = abiV1Bytes) (hversion : abiField bytes 0 4 = 1)
    (hflags : ¬ 1 < abiField bytes 4 4)
    (hframe : ¬ frameCount ≤ abiField bytes 8 8)
    (hreserved : abiReservedOk bytes = true)
    (hpos : abiPositionFinite bytes posFinite = false) :
    abiDecode bytes frameCount posFinite normFinite energyFinite energyInRange normalUnit =
      .error .nonFinitePosition := by
  simp [abiDecode, hlen, hversion, hflags, hframe, hreserved, hpos]

/-- normal 非有限优先于 energy 有限性、范围与法线校验。 -/
theorem abiDecode_normal_priority (bytes : List Nat) (frameCount : Nat)
    (posFinite normFinite energyFinite energyInRange : Nat → Bool)
    (normalUnit : Nat → Nat → Nat → Bool)
    (hlen : bytes.length = abiV1Bytes) (hversion : abiField bytes 0 4 = 1)
    (hflags : ¬ 1 < abiField bytes 4 4)
    (hframe : ¬ frameCount ≤ abiField bytes 8 8)
    (hreserved : abiReservedOk bytes = true)
    (hpos : abiPositionFinite bytes posFinite = true)
    (hnorm : abiNormalFinite bytes normFinite = false) :
    abiDecode bytes frameCount posFinite normFinite energyFinite energyInRange normalUnit =
      .error .nonFiniteNormal := by
  simp [abiDecode, hlen, hversion, hflags, hframe, hreserved, hpos, hnorm]

/-- energy 非有限优先于 energy 范围与 normal 单位长度校验。 -/
theorem abiDecode_energy_finite_priority (bytes : List Nat) (frameCount : Nat)
    (posFinite normFinite energyFinite energyInRange : Nat → Bool)
    (normalUnit : Nat → Nat → Nat → Bool)
    (hlen : bytes.length = abiV1Bytes) (hversion : abiField bytes 0 4 = 1)
    (hflags : ¬ 1 < abiField bytes 4 4)
    (hframe : ¬ frameCount ≤ abiField bytes 8 8)
    (hreserved : abiReservedOk bytes = true)
    (hpos : abiPositionFinite bytes posFinite = true)
    (hnorm : abiNormalFinite bytes normFinite = true)
    (henergy : energyFinite (abiField bytes 40 4) = false) :
    abiDecode bytes frameCount posFinite normFinite energyFinite energyInRange normalUnit =
      .error .nonFiniteEnergy := by
  simp [abiDecode, hlen, hversion, hflags, hframe, hreserved, hpos, hnorm, henergy]

/-- energy 范围错误优先于 normal 单位长度校验。 -/
theorem abiDecode_energy_range_priority (bytes : List Nat) (frameCount : Nat)
    (posFinite normFinite energyFinite energyInRange : Nat → Bool)
    (normalUnit : Nat → Nat → Nat → Bool)
    (hlen : bytes.length = abiV1Bytes) (hversion : abiField bytes 0 4 = 1)
    (hflags : ¬ 1 < abiField bytes 4 4)
    (hframe : ¬ frameCount ≤ abiField bytes 8 8)
    (hreserved : abiReservedOk bytes = true)
    (hpos : abiPositionFinite bytes posFinite = true)
    (hnorm : abiNormalFinite bytes normFinite = true)
    (henergy : energyFinite (abiField bytes 40 4) = true)
    (hrange : energyInRange (abiField bytes 40 4) = false) :
    abiDecode bytes frameCount posFinite normFinite energyFinite energyInRange normalUnit =
      .error .energyRange := by
  simp [abiDecode, hlen, hversion, hflags, hframe, hreserved, hpos, hnorm,
    henergy, hrange]

/-- 所有前置检查通过后，normal 单位长度错误是最后一个拒绝分支。 -/
theorem abiDecode_normal_unit_priority (bytes : List Nat) (frameCount : Nat)
    (posFinite normFinite energyFinite energyInRange : Nat → Bool)
    (normalUnit : Nat → Nat → Nat → Bool)
    (hlen : bytes.length = abiV1Bytes) (hversion : abiField bytes 0 4 = 1)
    (hflags : ¬ 1 < abiField bytes 4 4)
    (hframe : ¬ frameCount ≤ abiField bytes 8 8)
    (hreserved : abiReservedOk bytes = true)
    (hpos : abiPositionFinite bytes posFinite = true)
    (hnorm : abiNormalFinite bytes normFinite = true)
    (henergy : energyFinite (abiField bytes 40 4) = true)
    (hrange : energyInRange (abiField bytes 40 4) = true)
    (hunit : normalUnit (abiField bytes 28 4) (abiField bytes 32 4)
        (abiField bytes 36 4) = false) :
    abiDecode bytes frameCount posFinite normFinite energyFinite energyInRange normalUnit =
      .error .normalNotUnit := by
  simp [abiDecode, hlen, hversion, hflags, hframe, hreserved, hpos, hnorm,
    henergy, hrange, hunit]

/-- 所有条件通过时解码成功，且结果逐字段等于对应偏移的小端整数。 -/
theorem abiDecode_ok_of_all (bytes : List Nat) (frameCount : Nat)
    (posFinite normFinite energyFinite energyInRange : Nat → Bool)
    (normalUnit : Nat → Nat → Nat → Bool)
    (hlen : bytes.length = abiV1Bytes) (hversion : abiField bytes 0 4 = 1)
    (hflags : ¬ 1 < abiField bytes 4 4)
    (hframe : ¬ frameCount ≤ abiField bytes 8 8)
    (hreserved : abiReservedOk bytes = true)
    (hpos : abiPositionFinite bytes posFinite = true)
    (hnorm : abiNormalFinite bytes normFinite = true)
    (henergy : energyFinite (abiField bytes 40 4) = true)
    (hrange : energyInRange (abiField bytes 40 4) = true)
    (hunit : normalUnit (abiField bytes 28 4) (abiField bytes 32 4)
        (abiField bytes 36 4) = true) :
    abiDecode bytes frameCount posFinite normFinite energyFinite energyInRange normalUnit =
      .ok {
        abiVersion := abiField bytes 0 4,
        flags := abiField bytes 4 4,
        frame := abiField bytes 8 8,
        pos0 := abiField bytes 16 4,
        pos1 := abiField bytes 20 4,
        pos2 := abiField bytes 24 4,
        norm0 := abiField bytes 28 4,
        norm1 := abiField bytes 32 4,
        norm2 := abiField bytes 36 4,
        energy := abiField bytes 40 4,
        materialId := abiField bytes 44 4,
      } := by
  simp [abiDecode, hlen, hversion, hflags, hframe, hreserved, hpos, hnorm,
    henergy, hrange, hunit]

/-- 解码成功蕴含输入长度恰为 64 字节模型常量。 -/
theorem abiDecode_ok_length (bytes : List Nat) (frameCount : Nat)
    (posFinite normFinite energyFinite energyInRange : Nat → Bool)
    (normalUnit : Nat → Nat → Nat → Bool) (decoded : AbiDecoded)
    (h : abiDecode bytes frameCount posFinite normFinite energyFinite energyInRange normalUnit =
      .ok decoded) :
    bytes.length = abiV1Bytes := by
  by_cases hne : bytes.length = abiV1Bytes
  · exact hne
  · have hi := abiDecode_length_priority bytes frameCount posFinite normFinite energyFinite
      energyInRange normalUnit hne
    rw [h] at hi
    simp at hi

/-- 解码成功蕴含版本字段为 1。 -/
theorem abiDecode_ok_version (bytes : List Nat) (frameCount : Nat)
    (posFinite normFinite energyFinite energyInRange : Nat → Bool)
    (normalUnit : Nat → Nat → Nat → Bool) (decoded : AbiDecoded)
    (h : abiDecode bytes frameCount posFinite normFinite energyFinite energyInRange normalUnit =
      .ok decoded) :
    abiField bytes 0 4 = 1 := by
  by_cases hbad : abiField bytes 0 4 = 1
  · exact hbad
  · have hlen := abiDecode_ok_length bytes frameCount posFinite normFinite energyFinite
      energyInRange normalUnit decoded h
    have hi := abiDecode_version_priority bytes frameCount posFinite normFinite energyFinite
      energyInRange normalUnit hlen hbad
    rw [h] at hi
    simp at hi

/-- 解码成功蕴含 flags 只含未定义位以外的合法位（模型值 ≤ 1）。 -/
theorem abiDecode_ok_flags (bytes : List Nat) (frameCount : Nat)
    (posFinite normFinite energyFinite energyInRange : Nat → Bool)
    (normalUnit : Nat → Nat → Nat → Bool) (decoded : AbiDecoded)
    (h : abiDecode bytes frameCount posFinite normFinite energyFinite energyInRange normalUnit =
      .ok decoded) :
    ¬ 1 < abiField bytes 4 4 := by
  intro hbad
  have hlen := abiDecode_ok_length bytes frameCount posFinite normFinite energyFinite
    energyInRange normalUnit decoded h
  have hver := abiDecode_ok_version bytes frameCount posFinite normFinite energyFinite
    energyInRange normalUnit decoded h
  have hi := abiDecode_flags_priority bytes frameCount posFinite normFinite energyFinite
    energyInRange normalUnit hlen hver hbad
  rw [h] at hi
  simp at hi

/-- 解码成功蕴含 frame 严格小于 frameCount。 -/
theorem abiDecode_ok_frame (bytes : List Nat) (frameCount : Nat)
    (posFinite normFinite energyFinite energyInRange : Nat → Bool)
    (normalUnit : Nat → Nat → Nat → Bool) (decoded : AbiDecoded)
    (h : abiDecode bytes frameCount posFinite normFinite energyFinite energyInRange normalUnit =
      .ok decoded) :
    ¬ frameCount ≤ abiField bytes 8 8 := by
  intro hbad
  have hlen := abiDecode_ok_length bytes frameCount posFinite normFinite energyFinite
    energyInRange normalUnit decoded h
  have hver := abiDecode_ok_version bytes frameCount posFinite normFinite energyFinite
    energyInRange normalUnit decoded h
  have hflags := abiDecode_ok_flags bytes frameCount posFinite normFinite energyFinite
    energyInRange normalUnit decoded h
  have hi := abiDecode_frame_priority bytes frameCount posFinite normFinite energyFinite
    energyInRange normalUnit hlen hver hflags hbad
  rw [h] at hi
  simp at hi

/-- 解码成功蕴含保留区全部为零。 -/
theorem abiDecode_ok_reserved (bytes : List Nat) (frameCount : Nat)
    (posFinite normFinite energyFinite energyInRange : Nat → Bool)
    (normalUnit : Nat → Nat → Nat → Bool) (decoded : AbiDecoded)
    (h : abiDecode bytes frameCount posFinite normFinite energyFinite energyInRange normalUnit =
      .ok decoded) :
    abiReservedOk bytes = true := by
  cases hr : abiReservedOk bytes with
  | true => rfl
  | false =>
      have hlen := abiDecode_ok_length bytes frameCount posFinite normFinite energyFinite
        energyInRange normalUnit decoded h
      have hver := abiDecode_ok_version bytes frameCount posFinite normFinite energyFinite
        energyInRange normalUnit decoded h
      have hflags := abiDecode_ok_flags bytes frameCount posFinite normFinite energyFinite
        energyInRange normalUnit decoded h
      have hframe := abiDecode_ok_frame bytes frameCount posFinite normFinite energyFinite
        energyInRange normalUnit decoded h
      have hi := abiDecode_reserved_priority bytes frameCount posFinite normFinite energyFinite
        energyInRange normalUnit hlen hver hflags hframe hr
      rw [h] at hi
      simp at hi

/-- 解码成功蕴含 position 全部分量通过抽象有限性谓词。 -/
theorem abiDecode_ok_position (bytes : List Nat) (frameCount : Nat)
    (posFinite normFinite energyFinite energyInRange : Nat → Bool)
    (normalUnit : Nat → Nat → Nat → Bool) (decoded : AbiDecoded)
    (h : abiDecode bytes frameCount posFinite normFinite energyFinite energyInRange normalUnit =
      .ok decoded) :
    abiPositionFinite bytes posFinite = true := by
  cases hp : abiPositionFinite bytes posFinite with
  | true => rfl
  | false =>
      have hlen := abiDecode_ok_length bytes frameCount posFinite normFinite energyFinite
        energyInRange normalUnit decoded h
      have hver := abiDecode_ok_version bytes frameCount posFinite normFinite energyFinite
        energyInRange normalUnit decoded h
      have hflags := abiDecode_ok_flags bytes frameCount posFinite normFinite energyFinite
        energyInRange normalUnit decoded h
      have hframe := abiDecode_ok_frame bytes frameCount posFinite normFinite energyFinite
        energyInRange normalUnit decoded h
      have hres := abiDecode_ok_reserved bytes frameCount posFinite normFinite energyFinite
        energyInRange normalUnit decoded h
      have hi := abiDecode_position_priority bytes frameCount posFinite normFinite energyFinite
        energyInRange normalUnit hlen hver hflags hframe hres hp
      rw [h] at hi
      simp at hi

/-- 解码成功蕴含 normal 全部分量通过抽象有限性谓词。 -/
theorem abiDecode_ok_normal (bytes : List Nat) (frameCount : Nat)
    (posFinite normFinite energyFinite energyInRange : Nat → Bool)
    (normalUnit : Nat → Nat → Nat → Bool) (decoded : AbiDecoded)
    (h : abiDecode bytes frameCount posFinite normFinite energyFinite energyInRange normalUnit =
      .ok decoded) :
    abiNormalFinite bytes normFinite = true := by
  cases hn : abiNormalFinite bytes normFinite with
  | true => rfl
  | false =>
      have hlen := abiDecode_ok_length bytes frameCount posFinite normFinite energyFinite
        energyInRange normalUnit decoded h
      have hver := abiDecode_ok_version bytes frameCount posFinite normFinite energyFinite
        energyInRange normalUnit decoded h
      have hflags := abiDecode_ok_flags bytes frameCount posFinite normFinite energyFinite
        energyInRange normalUnit decoded h
      have hframe := abiDecode_ok_frame bytes frameCount posFinite normFinite energyFinite
        energyInRange normalUnit decoded h
      have hres := abiDecode_ok_reserved bytes frameCount posFinite normFinite energyFinite
        energyInRange normalUnit decoded h
      have hpos := abiDecode_ok_position bytes frameCount posFinite normFinite energyFinite
        energyInRange normalUnit decoded h
      have hi := abiDecode_normal_priority bytes frameCount posFinite normFinite energyFinite
        energyInRange normalUnit hlen hver hflags hframe hres hpos hn
      rw [h] at hi
      simp at hi

/-- 解码成功蕴含 energy 有限性与范围校验通过。 -/
theorem abiDecode_ok_energy (bytes : List Nat) (frameCount : Nat)
    (posFinite normFinite energyFinite energyInRange : Nat → Bool)
    (normalUnit : Nat → Nat → Nat → Bool) (decoded : AbiDecoded)
    (h : abiDecode bytes frameCount posFinite normFinite energyFinite energyInRange normalUnit =
      .ok decoded) :
    energyFinite (abiField bytes 40 4) = true ∧
    energyInRange (abiField bytes 40 4) = true := by
  have hlen := abiDecode_ok_length bytes frameCount posFinite normFinite energyFinite
    energyInRange normalUnit decoded h
  have hver := abiDecode_ok_version bytes frameCount posFinite normFinite energyFinite
    energyInRange normalUnit decoded h
  have hflags := abiDecode_ok_flags bytes frameCount posFinite normFinite energyFinite
    energyInRange normalUnit decoded h
  have hframe := abiDecode_ok_frame bytes frameCount posFinite normFinite energyFinite
    energyInRange normalUnit decoded h
  have hres := abiDecode_ok_reserved bytes frameCount posFinite normFinite energyFinite
    energyInRange normalUnit decoded h
  have hpos := abiDecode_ok_position bytes frameCount posFinite normFinite energyFinite
    energyInRange normalUnit decoded h
  have hnorm := abiDecode_ok_normal bytes frameCount posFinite normFinite energyFinite
    energyInRange normalUnit decoded h
  constructor
  · cases he : energyFinite (abiField bytes 40 4) with
    | true => rfl
    | false =>
        have hi := abiDecode_energy_finite_priority bytes frameCount posFinite normFinite
          energyFinite energyInRange normalUnit hlen hver hflags hframe hres hpos hnorm he
        rw [h] at hi
        simp at hi
  · cases hr : energyInRange (abiField bytes 40 4) with
    | true => rfl
    | false =>
        cases he : energyFinite (abiField bytes 40 4) with
        | false =>
            have hi := abiDecode_energy_finite_priority bytes frameCount posFinite normFinite
              energyFinite energyInRange normalUnit hlen hver hflags hframe hres hpos hnorm he
            rw [h] at hi
            simp at hi
        | true =>
            have hi := abiDecode_energy_range_priority bytes frameCount posFinite normFinite
              energyFinite energyInRange normalUnit hlen hver hflags hframe hres hpos hnorm
              he hr
            rw [h] at hi
            simp at hi

/-- 解码成功蕴含 normal 单位长度谓词通过。 -/
theorem abiDecode_ok_normal_unit (bytes : List Nat) (frameCount : Nat)
    (posFinite normFinite energyFinite energyInRange : Nat → Bool)
    (normalUnit : Nat → Nat → Nat → Bool) (decoded : AbiDecoded)
    (h : abiDecode bytes frameCount posFinite normFinite energyFinite energyInRange normalUnit =
      .ok decoded) :
    normalUnit (abiField bytes 28 4) (abiField bytes 32 4) (abiField bytes 36 4) = true := by
  cases hu : normalUnit (abiField bytes 28 4) (abiField bytes 32 4)
      (abiField bytes 36 4) with
  | true => rfl
  | false =>
      have hlen := abiDecode_ok_length bytes frameCount posFinite normFinite energyFinite
        energyInRange normalUnit decoded h
      have hver := abiDecode_ok_version bytes frameCount posFinite normFinite energyFinite
        energyInRange normalUnit decoded h
      have hflags := abiDecode_ok_flags bytes frameCount posFinite normFinite energyFinite
        energyInRange normalUnit decoded h
      have hframe := abiDecode_ok_frame bytes frameCount posFinite normFinite energyFinite
        energyInRange normalUnit decoded h
      have hres := abiDecode_ok_reserved bytes frameCount posFinite normFinite energyFinite
        energyInRange normalUnit decoded h
      have hpos := abiDecode_ok_position bytes frameCount posFinite normFinite energyFinite
        energyInRange normalUnit decoded h
      have hnorm := abiDecode_ok_normal bytes frameCount posFinite normFinite energyFinite
        energyInRange normalUnit decoded h
      have henergy := abiDecode_ok_energy bytes frameCount posFinite normFinite energyFinite
        energyInRange normalUnit decoded h
      have hi := abiDecode_normal_unit_priority bytes frameCount posFinite normFinite
        energyFinite energyInRange normalUnit hlen hver hflags hframe hres hpos hnorm
        henergy.1 henergy.2 hu
      rw [h] at hi
      simp at hi

/-- 解码成功蕴含所有字段级前置条件同时成立。 -/
theorem abiDecode_ok_values (bytes : List Nat) (frameCount : Nat)
    (posFinite normFinite energyFinite energyInRange : Nat → Bool)
    (normalUnit : Nat → Nat → Nat → Bool) (decoded : AbiDecoded)
    (h : abiDecode bytes frameCount posFinite normFinite energyFinite energyInRange normalUnit =
      .ok decoded) :
    abiPositionFinite bytes posFinite = true ∧
    abiNormalFinite bytes normFinite = true ∧
    energyFinite (abiField bytes 40 4) = true ∧
    energyInRange (abiField bytes 40 4) = true ∧
    normalUnit (abiField bytes 28 4) (abiField bytes 32 4) (abiField bytes 36 4) = true := by
  have hpos := abiDecode_ok_position bytes frameCount posFinite normFinite energyFinite
    energyInRange normalUnit decoded h
  have hnorm := abiDecode_ok_normal bytes frameCount posFinite normFinite energyFinite
    energyInRange normalUnit decoded h
  have henergy := abiDecode_ok_energy bytes frameCount posFinite normFinite energyFinite
    energyInRange normalUnit decoded h
  have hunit := abiDecode_ok_normal_unit bytes frameCount posFinite normFinite energyFinite
    energyInRange normalUnit decoded h
  exact ⟨hpos, hnorm, henergy.1, henergy.2, hunit⟩

end AbiDecode

end Yue