import Yue.Basic

/-!
`yue-abi` C 导出错误码映射的离散模型：把 `PhysError` 的九类分支标签
映射到 `YuePhysImpulseV1` 的稳定负数返回码（0 成功，-1..-8 对应
`YUE_PHYS_ERR_*`）。只建模错误码常量与映射函数的取值，不建模指针、
内存布局或 Rust 的 `match` 编译结果。
-/

namespace Yue

/-- C ABI 返回码的抽象枚举（与 `yue-abi` 常量一一对应）。 -/
inductive AbiResult where
  | ok
  | length
  | version
  | flags
  | frame
  | reserved
  | nonFinite
  | energy
  | normal
  deriving DecidableEq, Repr

/-- 返回码映射到整数：成功为 `0`，其余为稳定负数。 -/
def AbiResult.code : AbiResult → Int
  | .ok => 0
  | .length => -1
  | .version => -2
  | .flags => -3
  | .frame => -4
  | .reserved => -5
  | .nonFinite => -6
  | .energy => -7
  | .normal => -8

/-- `PhysError` 进入 C ABI 映射的标签（字段值抽象为 `Nat`）。 -/
inductive PhysErrorTag where
  | abiLength (got : Nat)
  | unsupportedVersion (v : Nat)
  | abiBadFlags (f : Nat)
  | frameOutOfRange (frame count : Nat)
  | abiBadReserved
  | nonFinite (field : Nat)
  | energyOutOfRange
  | normalNotUnit
  | other
  deriving DecidableEq, Repr

/-- 与 `yue_abi::phys_error_code` 相同的匹配顺序；未列出的错误回退到 `-1`。 -/
def physToAbi : PhysErrorTag → AbiResult
  | .abiLength _ => .length
  | .unsupportedVersion _ => .version
  | .abiBadFlags _ => .flags
  | .frameOutOfRange _ _ => .frame
  | .abiBadReserved => .reserved
  | .nonFinite _ => .nonFinite
  | .energyOutOfRange => .energy
  | .normalNotUnit => .normal
  | .other => .length

theorem abiCode_ok : AbiResult.code .ok = 0 := rfl

/-- 除成功外所有错误码均为负数。 -/
theorem abiCode_negative_of_ne_ok (r : AbiResult) (h : r ≠ .ok) : AbiResult.code r < 0 := by
  cases r <;> first | exact absurd rfl h | decide

/-- 返回码互不相同（错误码可区分，不会把两类错误混为一谈）。 -/
theorem abiCode_injective (a b : AbiResult) (h : a.code = b.code) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

/-- 八类显式错误与回退分支的码值逐一核对。 -/
theorem physToAbi_codes :
    (physToAbi (.abiLength 3)).code = -1 ∧
    (physToAbi (.unsupportedVersion 9)).code = -2 ∧
    (physToAbi (.abiBadFlags 4)).code = -3 ∧
    (physToAbi (.frameOutOfRange 9 4)).code = -4 ∧
    (physToAbi .abiBadReserved).code = -5 ∧
    (physToAbi (.nonFinite 2)).code = -6 ∧
    (physToAbi .energyOutOfRange).code = -7 ∧
    (physToAbi .normalNotUnit).code = -8 := by
  decide

/-- 非 ABI 专属错误回退到 `-1`（对齐 Rust 的 `_ => YUE_PHYS_ERR_LENGTH`）。 -/
theorem physToAbi_other_fallback : (physToAbi .other).code = -1 := rfl

/-- 任何 `PhysErrorTag` 都不会映射为成功。 -/
theorem physToAbi_never_ok (t : PhysErrorTag) : physToAbi t ≠ .ok := by
  cases t <;> simp [physToAbi]

end Yue
