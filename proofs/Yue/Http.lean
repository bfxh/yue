import Yue.Basic

/-!
HTTP 响应头安全边界的离散模型：逐字符控制/格式字符拒绝（对应
`yue_bank::remote::is_unsafe_log_char` 与 `read_head` 的整行扫描），以及
三位十进制状态码的严格 ASCII 数字判定。只建模字符码点与布尔判定，
不建模 UTF-8 解码、字节长度上限或 TCP 读取。
-/

namespace Yue

/-- 控制字符：C0（`< 0x20`）与 DEL/C1（`0x7f..0x9f`）。 -/
def isControlChar (c : Nat) : Bool :=
  decide (c < 0x20) || decide (0x7f ≤ c ∧ c ≤ 0x9f)

/-- 日志/头注入高风险格式字符：零宽、双向控制、行/段分隔与 BOM。 -/
def isFormatChar (c : Nat) : Bool :=
  decide (0x200b ≤ c ∧ c ≤ 0x200f) ||
  decide (0x2028 ≤ c ∧ c ≤ 0x202e) ||
  decide (0x2060 ≤ c ∧ c ≤ 0x2069) ||
  decide (c = 0xfeff)

/-- 与 Rust `is_unsafe_log_char` 对应的拒绝谓词。 -/
def unsafeHeaderChar (c : Nat) : Bool :=
  isControlChar c || isFormatChar c

/-- 任意一段字符全部安全。 -/
def allSafeChars : List Nat → Bool
  | [] => true
  | c :: cs => (!unsafeHeaderChar c) && allSafeChars cs

theorem allSafeChars_append (xs ys : List Nat) :
    allSafeChars (xs ++ ys) = (allSafeChars xs && allSafeChars ys) := by
  induction xs with
  | nil => simp [allSafeChars]
  | cons c cs ih =>
      simp only [List.cons_append, allSafeChars, ih, Bool.and_assoc]

/-- 头文本中出现任一不安全字符（ESC、双向覆盖、行分隔符等）即整段拒绝。 -/
theorem header_rejects_unsafe_char (xs ys : List Nat) (c : Nat)
    (h : unsafeHeaderChar c = true) : allSafeChars (xs ++ c :: ys) = false := by
  rw [allSafeChars_append]
  simp only [allSafeChars, h, Bool.not_true, Bool.false_and, Bool.and_false]

/-- 可打印 ASCII（`0x20..0x7e`）不被控制/格式字符规则拒绝。 -/
theorem printable_ascii_safe (c : Nat) (hlo : 0x20 ≤ c) (hhi : c < 0x7f) :
    unsafeHeaderChar c = false := by
  unfold unsafeHeaderChar isControlChar isFormatChar
  have h1 : ¬ c < 0x20 := by omega
  have h2 : ¬ (0x7f ≤ c ∧ c ≤ 0x9f) := by omega
  have h3 : ¬ (c = 0xfeff) := by omega
  have h4 : ¬ (0x200b ≤ c ∧ c ≤ 0x200f) := by omega
  have h5 : ¬ (0x2028 ≤ c ∧ c ≤ 0x202e) := by omega
  have h6 : ¬ (0x2060 ≤ c ∧ c ≤ 0x2069) := by omega
  simp [h1, h2, h3, h4, h5, h6]

/-- ESC（U+001B）被拒绝（对齐 Rust 测试 `read_head_rejects_control_characters_in_response`）。 -/
theorem esc_is_unsafe : unsafeHeaderChar 0x1b = true := by decide

/-- 双向覆盖 U+202E 被拒绝（对齐 Rust 测试 `read_head_rejects_lenient_numbers_bidi_and_bad_status`）。 -/
theorem bidi_override_is_unsafe : unsafeHeaderChar 0x202e = true := by decide

/-- 三位状态码的严格十进制数字判定（不接受符号、空白或非 ASCII 数字）。 -/
def isStatusDigit (c : Nat) : Bool := decide (48 ≤ c ∧ c ≤ 57)

/-- 状态码必须恰好三位 ASCII 数字。 -/
def status3 : List Nat → Bool
  | [a, b, c] => isStatusDigit a && isStatusDigit b && isStatusDigit c
  | _ => false

theorem status3_200 : status3 [50, 48, 48] = true := by decide

theorem status3_rejects_plus200 : status3 [43, 50, 48, 48] = false := by decide

theorem status3_rejects_two_digits : status3 [50, 48] = false := by decide

theorem status3_rejects_non_digit : status3 [50, 48, 65] = false := by decide

end Yue
