import Yue.Basic
import Yue.Wire

/-!
`YFR1` PCM16 参考帧容器的字节级校验模型。

复用 `Yue.Wire` 的 `takeN`/`dropN`/`fromLE`，按与 Rust
`yue_codec::frame::parse_packet` 相同的顺序建模：

头部长度（26）→ 魔数 `YFR1` → 版本(=1) → 格式(=1 PCM16) → 保留字节(=0) →
配置匹配（声道/采样率/每声道样本数）→ 载荷长度匹配 →
总长度截断/尾随 → CRC32 → `decode_into` 的序号匹配。

CRC32 以抽象函数 `crc : List Nat → List Nat → Nat` 表示，不建模多项式、
检错性质或 Rust 字节切片实现。
-/

namespace Yue

section FrameWire

/-- `YFR1` 魔数 ASCII 字节。 -/
def yfr1Magic : List Nat := [0x59, 0x46, 0x52, 0x31]

/-- `YFR1` 固定头部长度。 -/
def yfr1HeaderBytes : Nat := 26

/-- `YFR1` CRC 之前的头部前缀长度。 -/
def yfr1PrefixBytes : Nat := 22

/-- `YFR1` 头部字段宽度表（magic/version/format/channels/reserved/rate/samples/index/payload_len/crc）。 -/
def yfr1Widths : List Nat := [4, 1, 1, 1, 1, 4, 2, 4, 4, 4]

/-- 头部字段宽度之和为 26。 -/
theorem yfr1Widths_sum : yfr1Widths.sum = yfr1HeaderBytes := by
  decide

/-- 固定帧配置的整数字段模型。 -/
structure YfrConfig where
  sampleRate : Nat
  channels : Nat
  samplesPerChannel : Nat
deriving DecidableEq, Repr

/-- 配置要求的 PCM16 载荷字节数。 -/
def yfrExpectedPayload (cfg : YfrConfig) : Nat :=
  cfg.channels * cfg.samplesPerChannel * 2

/-- 从原始字节表按偏移与宽度取小端整数字段。 -/
def yfrField (bytes : List Nat) (offset width : Nat) : Nat :=
  fromLE (takeN width (dropN offset bytes))

/-- 帧头声道/采样率/每声道样本数是否与配置一致。 -/
def yfrConfigOk (bytes : List Nat) (cfg : YfrConfig) : Bool :=
  (yfrField bytes 6 1 == cfg.channels) &&
    (yfrField bytes 8 4 == cfg.sampleRate) &&
    (yfrField bytes 12 2 == cfg.samplesPerChannel)

/-- `YFR1` 校验/解码错误（按出现顺序列出；`outOfOrder` 来自 `decode_into` 的序号检查）。 -/
inductive FrameWireError where
  | truncated (expected got : Nat)
  | badMagic
  | badVersion (got : Nat)
  | badFormat (got : Nat)
  | badReserved (got : Nat)
  | configMismatch
  | payloadSize (expected got : Nat)
  | trailingBytes (expected got : Nat)
  | badCrc (expected got : Nat)
  | outOfOrder (expected got : Nat)
deriving DecidableEq, Repr

/-- 解析成功后的头部摘要。 -/
structure YfrParsed where
  frameIndex : Nat
  payloadLen : Nat
deriving DecidableEq, Repr

/-- 按 Rust `parse_packet` 的顺序校验并解析 `YFR1` 包。 -/
def parseYfr1 (bytes : List Nat) (cfg : YfrConfig)
    (crc : List Nat → List Nat → Nat) : Except FrameWireError YfrParsed :=
  if bytes.length < yfr1HeaderBytes then
    .error (.truncated yfr1HeaderBytes bytes.length)
  else if takeN 4 bytes ≠ yfr1Magic then
    .error .badMagic
  else if yfrField bytes 4 1 ≠ 1 then
    .error (.badVersion (yfrField bytes 4 1))
  else if yfrField bytes 5 1 ≠ 1 then
    .error (.badFormat (yfrField bytes 5 1))
  else if yfrField bytes 7 1 ≠ 0 then
    .error (.badReserved (yfrField bytes 7 1))
  else if yfrConfigOk bytes cfg = false then
    .error .configMismatch
  else
    let payloadLen := yfrField bytes 18 4
    let expectedPayload := yfrExpectedPayload cfg
    if payloadLen ≠ expectedPayload then
      .error (.payloadSize expectedPayload payloadLen)
    else
      let total := yfr1HeaderBytes + payloadLen
      if bytes.length < total then
        .error (.truncated total bytes.length)
      else if total < bytes.length then
        .error (.trailingBytes total bytes.length)
      else
        let expectedCrc := yfrField bytes 22 4
        let actualCrc := crc (takeN yfr1PrefixBytes bytes) (dropN yfr1HeaderBytes bytes)
        if actualCrc ≠ expectedCrc then
          .error (.badCrc expectedCrc actualCrc)
        else
          .ok {
            frameIndex := yfrField bytes 14 4,
            payloadLen := payloadLen,
          }

/-- 在 `parseYfr1` 通过后检查帧序号是否等于期待序号。 -/
def decodeYfr1 (bytes : List Nat) (cfg : YfrConfig)
    (crc : List Nat → List Nat → Nat) (expectedIndex : Nat) :
    Except FrameWireError YfrParsed :=
  match parseYfr1 bytes cfg crc with
  | .error e => .error e
  | .ok p =>
      if p.frameIndex ≠ expectedIndex then
        .error (.outOfOrder expectedIndex p.frameIndex)
      else
        .ok p

/-- 头部长度不足时首先返回 `truncated`，优先于魔数与后续校验。 -/
theorem parseYfr1_truncated_header_priority (bytes : List Nat) (cfg : YfrConfig)
    (crc : List Nat → List Nat → Nat) (h : bytes.length < yfr1HeaderBytes) :
    parseYfr1 bytes cfg crc =
      .error (.truncated yfr1HeaderBytes bytes.length) := by
  simp [parseYfr1, h]

/-- 头部长度足够而魔数不为 `YFR1` 时返回 `badMagic`，优先于版本及后续校验。 -/
theorem parseYfr1_bad_magic_priority (bytes : List Nat) (cfg : YfrConfig)
    (crc : List Nat → List Nat → Nat)
    (hlen : ¬ bytes.length < yfr1HeaderBytes)
    (hmagic : takeN 4 bytes ≠ yfr1Magic) :
    parseYfr1 bytes cfg crc = .error .badMagic := by
  simp [parseYfr1, hlen, hmagic]

/-- 魔数合法而版本字节不为 1 时返回 `badVersion`，优先于格式/保留/配置/长度/CRC。 -/
theorem parseYfr1_bad_version_priority (bytes : List Nat) (cfg : YfrConfig)
    (crc : List Nat → List Nat → Nat)
    (hlen : ¬ bytes.length < yfr1HeaderBytes)
    (hmagic : takeN 4 bytes = yfr1Magic)
    (hversion : yfrField bytes 4 1 ≠ 1) :
    parseYfr1 bytes cfg crc = .error (.badVersion (yfrField bytes 4 1)) := by
  simp [parseYfr1, hlen, hmagic, hversion]

/-- 版本合法而格式字节不为 1 时返回 `badFormat`，优先于保留/配置/长度/CRC。 -/
theorem parseYfr1_bad_format_priority (bytes : List Nat) (cfg : YfrConfig)
    (crc : List Nat → List Nat → Nat)
    (hlen : ¬ bytes.length < yfr1HeaderBytes)
    (hmagic : takeN 4 bytes = yfr1Magic)
    (hversion : yfrField bytes 4 1 = 1)
    (hformat : yfrField bytes 5 1 ≠ 1) :
    parseYfr1 bytes cfg crc = .error (.badFormat (yfrField bytes 5 1)) := by
  simp [parseYfr1, hlen, hmagic, hversion, hformat]

/-- 格式合法而保留字节非零时返回 `badReserved`，优先于配置/长度/CRC。 -/
theorem parseYfr1_bad_reserved_priority (bytes : List Nat) (cfg : YfrConfig)
    (crc : List Nat → List Nat → Nat)
    (hlen : ¬ bytes.length < yfr1HeaderBytes)
    (hmagic : takeN 4 bytes = yfr1Magic)
    (hversion : yfrField bytes 4 1 = 1)
    (hformat : yfrField bytes 5 1 = 1)
    (hreserved : yfrField bytes 7 1 ≠ 0) :
    parseYfr1 bytes cfg crc = .error (.badReserved (yfrField bytes 7 1)) := by
  simp [parseYfr1, hlen, hmagic, hversion, hformat, hreserved]

/-- 配置不匹配优先于载荷长度/总长度/CRC 校验。 -/
theorem parseYfr1_config_priority (bytes : List Nat) (cfg : YfrConfig)
    (crc : List Nat → List Nat → Nat)
    (hlen : ¬ bytes.length < yfr1HeaderBytes)
    (hmagic : takeN 4 bytes = yfr1Magic)
    (hversion : yfrField bytes 4 1 = 1)
    (hformat : yfrField bytes 5 1 = 1)
    (hreserved : yfrField bytes 7 1 = 0)
    (hconfig : yfrConfigOk bytes cfg = false) :
    parseYfr1 bytes cfg crc = .error .configMismatch := by
  simp [parseYfr1, hlen, hmagic, hversion, hformat, hreserved, hconfig]

/-- 载荷长度不等于配置值优先于总长度与 CRC 校验。 -/
theorem parseYfr1_payload_size_priority (bytes : List Nat) (cfg : YfrConfig)
    (crc : List Nat → List Nat → Nat)
    (hlen : ¬ bytes.length < yfr1HeaderBytes)
    (hmagic : takeN 4 bytes = yfr1Magic)
    (hversion : yfrField bytes 4 1 = 1)
    (hformat : yfrField bytes 5 1 = 1)
    (hreserved : yfrField bytes 7 1 = 0)
    (hconfig : yfrConfigOk bytes cfg = true)
    (hpayload : yfrField bytes 18 4 ≠ yfrExpectedPayload cfg) :
    parseYfr1 bytes cfg crc =
      .error (.payloadSize (yfrExpectedPayload cfg) (yfrField bytes 18 4)) := by
  simp [parseYfr1, hlen, hmagic, hversion, hformat, hreserved, hconfig, hpayload]

/-- 载荷长度正确但总长度不足时返回 `truncated`，优先于 CRC。 -/
theorem parseYfr1_truncated_body_priority (bytes : List Nat) (cfg : YfrConfig)
    (crc : List Nat → List Nat → Nat)
    (hlen : ¬ bytes.length < yfr1HeaderBytes)
    (hmagic : takeN 4 bytes = yfr1Magic)
    (hversion : yfrField bytes 4 1 = 1)
    (hformat : yfrField bytes 5 1 = 1)
    (hreserved : yfrField bytes 7 1 = 0)
    (hconfig : yfrConfigOk bytes cfg = true)
    (hpayload : yfrField bytes 18 4 = yfrExpectedPayload cfg)
    (htotal : bytes.length < yfr1HeaderBytes + yfrExpectedPayload cfg) :
    parseYfr1 bytes cfg crc =
      .error (.truncated (yfr1HeaderBytes + yfrExpectedPayload cfg) bytes.length) := by
  simp [parseYfr1, hlen, hmagic, hversion, hformat, hreserved, hconfig, hpayload, htotal]

/-- 载荷长度正确但总长度多出字节时返回 `trailingBytes`，优先于 CRC。 -/
theorem parseYfr1_trailing_priority (bytes : List Nat) (cfg : YfrConfig)
    (crc : List Nat → List Nat → Nat)
    (hlen : ¬ bytes.length < yfr1HeaderBytes)
    (hmagic : takeN 4 bytes = yfr1Magic)
    (hversion : yfrField bytes 4 1 = 1)
    (hformat : yfrField bytes 5 1 = 1)
    (hreserved : yfrField bytes 7 1 = 0)
    (hconfig : yfrConfigOk bytes cfg = true)
    (hpayload : yfrField bytes 18 4 = yfrExpectedPayload cfg)
    (hnotrunc : ¬ bytes.length < yfr1HeaderBytes + yfrExpectedPayload cfg)
    (htotal : yfr1HeaderBytes + yfrExpectedPayload cfg < bytes.length) :
    parseYfr1 bytes cfg crc =
      .error (.trailingBytes (yfr1HeaderBytes + yfrExpectedPayload cfg) bytes.length) := by
  simp [parseYfr1, hlen, hmagic, hversion, hformat, hreserved, hconfig, hpayload,
    hnotrunc, htotal]

/-- 头部与长度全部合法而 CRC 不匹配时返回 `badCrc`。 -/
theorem parseYfr1_bad_crc_priority (bytes : List Nat) (cfg : YfrConfig)
    (crc : List Nat → List Nat → Nat)
    (hlen : ¬ bytes.length < yfr1HeaderBytes)
    (hmagic : takeN 4 bytes = yfr1Magic)
    (hversion : yfrField bytes 4 1 = 1)
    (hformat : yfrField bytes 5 1 = 1)
    (hreserved : yfrField bytes 7 1 = 0)
    (hconfig : yfrConfigOk bytes cfg = true)
    (hpayload : yfrField bytes 18 4 = yfrExpectedPayload cfg)
    (hbody : ¬ yfr1HeaderBytes + yfrExpectedPayload cfg < bytes.length)
    (hnotrunc : ¬ bytes.length < yfr1HeaderBytes + yfrExpectedPayload cfg)
    (hcrc : crc (takeN yfr1PrefixBytes bytes) (dropN yfr1HeaderBytes bytes) ≠
      yfrField bytes 22 4) :
    parseYfr1 bytes cfg crc =
      .error (.badCrc (yfrField bytes 22 4)
        (crc (takeN yfr1PrefixBytes bytes) (dropN yfr1HeaderBytes bytes))) := by
  simp [parseYfr1, hlen, hmagic, hversion, hformat, hreserved, hconfig, hpayload,
    hnotrunc, hbody, hcrc]

/-- 所有校验通过时返回成功，序号与载荷长度等于头部字段。 -/
theorem parseYfr1_ok_of_all (bytes : List Nat) (cfg : YfrConfig)
    (crc : List Nat → List Nat → Nat)
    (hlen : ¬ bytes.length < yfr1HeaderBytes)
    (hmagic : takeN 4 bytes = yfr1Magic)
    (hversion : yfrField bytes 4 1 = 1)
    (hformat : yfrField bytes 5 1 = 1)
    (hreserved : yfrField bytes 7 1 = 0)
    (hconfig : yfrConfigOk bytes cfg = true)
    (hpayload : yfrField bytes 18 4 = yfrExpectedPayload cfg)
    (hnotrunc : ¬ bytes.length < yfr1HeaderBytes + yfrExpectedPayload cfg)
    (hbody : ¬ yfr1HeaderBytes + yfrExpectedPayload cfg < bytes.length)
    (hcrc : crc (takeN yfr1PrefixBytes bytes) (dropN yfr1HeaderBytes bytes) =
      yfrField bytes 22 4) :
    parseYfr1 bytes cfg crc =
      .ok {
        frameIndex := yfrField bytes 14 4,
        payloadLen := yfrExpectedPayload cfg,
      } := by
  simp [parseYfr1, hlen, hmagic, hversion, hformat, hreserved, hconfig, hpayload,
    hnotrunc, hbody, hcrc]

/-- 解析成功蕴含头部长度至少为 26。 -/
theorem parseYfr1_ok_length_ge (bytes : List Nat) (cfg : YfrConfig)
    (crc : List Nat → List Nat → Nat) (p : YfrParsed)
    (h : parseYfr1 bytes cfg crc = .ok p) :
    ¬ bytes.length < yfr1HeaderBytes := by
  by_cases hlt : bytes.length < yfr1HeaderBytes
  · have hi := parseYfr1_truncated_header_priority bytes cfg crc hlt
    rw [h] at hi
    simp at hi
  · exact hlt

/-- 解析成功蕴含魔数为 `YFR1`。 -/
theorem parseYfr1_ok_magic (bytes : List Nat) (cfg : YfrConfig)
    (crc : List Nat → List Nat → Nat) (p : YfrParsed)
    (h : parseYfr1 bytes cfg crc = .ok p) :
    takeN 4 bytes = yfr1Magic := by
  by_cases hmagic : takeN 4 bytes = yfr1Magic
  · exact hmagic
  · have hlen := parseYfr1_ok_length_ge bytes cfg crc p h
    have hi := parseYfr1_bad_magic_priority bytes cfg crc hlen hmagic
    rw [h] at hi
    simp at hi

/-- 解析成功蕴含版本字段为 1。 -/
theorem parseYfr1_ok_version (bytes : List Nat) (cfg : YfrConfig)
    (crc : List Nat → List Nat → Nat) (p : YfrParsed)
    (h : parseYfr1 bytes cfg crc = .ok p) :
    yfrField bytes 4 1 = 1 := by
  by_cases hv : yfrField bytes 4 1 = 1
  · exact hv
  · have hlen := parseYfr1_ok_length_ge bytes cfg crc p h
    have hmagic := parseYfr1_ok_magic bytes cfg crc p h
    have hi := parseYfr1_bad_version_priority bytes cfg crc hlen hmagic hv
    rw [h] at hi
    simp at hi

/-- 解析成功蕴含格式字段为 1（PCM16）。 -/
theorem parseYfr1_ok_format (bytes : List Nat) (cfg : YfrConfig)
    (crc : List Nat → List Nat → Nat) (p : YfrParsed)
    (h : parseYfr1 bytes cfg crc = .ok p) :
    yfrField bytes 5 1 = 1 := by
  by_cases hf : yfrField bytes 5 1 = 1
  · exact hf
  · have hlen := parseYfr1_ok_length_ge bytes cfg crc p h
    have hmagic := parseYfr1_ok_magic bytes cfg crc p h
    have hver := parseYfr1_ok_version bytes cfg crc p h
    have hi := parseYfr1_bad_format_priority bytes cfg crc hlen hmagic hver hf
    rw [h] at hi
    simp at hi

/-- 解析成功蕴含保留字节为 0。 -/
theorem parseYfr1_ok_reserved (bytes : List Nat) (cfg : YfrConfig)
    (crc : List Nat → List Nat → Nat) (p : YfrParsed)
    (h : parseYfr1 bytes cfg crc = .ok p) :
    yfrField bytes 7 1 = 0 := by
  by_cases hr : yfrField bytes 7 1 = 0
  · exact hr
  · have hlen := parseYfr1_ok_length_ge bytes cfg crc p h
    have hmagic := parseYfr1_ok_magic bytes cfg crc p h
    have hver := parseYfr1_ok_version bytes cfg crc p h
    have hfmt := parseYfr1_ok_format bytes cfg crc p h
    have hi := parseYfr1_bad_reserved_priority bytes cfg crc hlen hmagic hver hfmt hr
    rw [h] at hi
    simp at hi

/-- 解析成功蕴含声道/采样率/每声道样本数与配置一致。 -/
theorem parseYfr1_ok_config (bytes : List Nat) (cfg : YfrConfig)
    (crc : List Nat → List Nat → Nat) (p : YfrParsed)
    (h : parseYfr1 bytes cfg crc = .ok p) :
    yfrConfigOk bytes cfg = true := by
  cases hc : yfrConfigOk bytes cfg with
  | true => rfl
  | false =>
      have hlen := parseYfr1_ok_length_ge bytes cfg crc p h
      have hmagic := parseYfr1_ok_magic bytes cfg crc p h
      have hver := parseYfr1_ok_version bytes cfg crc p h
      have hfmt := parseYfr1_ok_format bytes cfg crc p h
      have hres := parseYfr1_ok_reserved bytes cfg crc p h
      have hi := parseYfr1_config_priority bytes cfg crc hlen hmagic hver hfmt hres hc
      rw [h] at hi
      simp at hi

/-- 解析成功蕴含头部声明的载荷长度等于配置计算值。 -/
theorem parseYfr1_ok_payload (bytes : List Nat) (cfg : YfrConfig)
    (crc : List Nat → List Nat → Nat) (p : YfrParsed)
    (h : parseYfr1 bytes cfg crc = .ok p) :
    yfrField bytes 18 4 = yfrExpectedPayload cfg := by
  by_cases hp : yfrField bytes 18 4 = yfrExpectedPayload cfg
  · exact hp
  · have hlen := parseYfr1_ok_length_ge bytes cfg crc p h
    have hmagic := parseYfr1_ok_magic bytes cfg crc p h
    have hver := parseYfr1_ok_version bytes cfg crc p h
    have hfmt := parseYfr1_ok_format bytes cfg crc p h
    have hres := parseYfr1_ok_reserved bytes cfg crc p h
    have hcfg := parseYfr1_ok_config bytes cfg crc p h
    have hi := parseYfr1_payload_size_priority bytes cfg crc hlen hmagic hver hfmt hres hcfg hp
    rw [h] at hi
    simp at hi

/-- 解析成功蕴含总字节数恰好为 `26 + 配置载荷长度`。 -/
theorem parseYfr1_ok_total_length (bytes : List Nat) (cfg : YfrConfig)
    (crc : List Nat → List Nat → Nat) (p : YfrParsed)
    (h : parseYfr1 bytes cfg crc = .ok p) :
    bytes.length = yfr1HeaderBytes + yfrExpectedPayload cfg := by
  by_cases hlt : bytes.length < yfr1HeaderBytes + yfrExpectedPayload cfg
  · have hlen := parseYfr1_ok_length_ge bytes cfg crc p h
    have hmagic := parseYfr1_ok_magic bytes cfg crc p h
    have hver := parseYfr1_ok_version bytes cfg crc p h
    have hfmt := parseYfr1_ok_format bytes cfg crc p h
    have hres := parseYfr1_ok_reserved bytes cfg crc p h
    have hcfg := parseYfr1_ok_config bytes cfg crc p h
    have hpay := parseYfr1_ok_payload bytes cfg crc p h
    have hi := parseYfr1_truncated_body_priority bytes cfg crc hlen hmagic hver hfmt hres hcfg hpay hlt
    rw [h] at hi
    simp at hi
  · by_cases hgt : yfr1HeaderBytes + yfrExpectedPayload cfg < bytes.length
    · have hlen := parseYfr1_ok_length_ge bytes cfg crc p h
      have hmagic := parseYfr1_ok_magic bytes cfg crc p h
      have hver := parseYfr1_ok_version bytes cfg crc p h
      have hfmt := parseYfr1_ok_format bytes cfg crc p h
      have hres := parseYfr1_ok_reserved bytes cfg crc p h
      have hcfg := parseYfr1_ok_config bytes cfg crc p h
      have hpay := parseYfr1_ok_payload bytes cfg crc p h
      have hi := parseYfr1_trailing_priority bytes cfg crc hlen hmagic hver hfmt hres hcfg hpay
        (by omega) hgt
      rw [h] at hi
      simp at hi
    · omega

/-- 解析成功蕴含 CRC 前缀与载荷的抽象校验值等于头部 CRC 字段。 -/
theorem parseYfr1_ok_crc (bytes : List Nat) (cfg : YfrConfig)
    (crc : List Nat → List Nat → Nat) (p : YfrParsed)
    (h : parseYfr1 bytes cfg crc = .ok p) :
    crc (takeN yfr1PrefixBytes bytes) (dropN yfr1HeaderBytes bytes) =
      yfrField bytes 22 4 := by
  by_cases hc : crc (takeN yfr1PrefixBytes bytes) (dropN yfr1HeaderBytes bytes) =
      yfrField bytes 22 4
  · exact hc
  · have hlen := parseYfr1_ok_length_ge bytes cfg crc p h
    have hmagic := parseYfr1_ok_magic bytes cfg crc p h
    have hver := parseYfr1_ok_version bytes cfg crc p h
    have hfmt := parseYfr1_ok_format bytes cfg crc p h
    have hres := parseYfr1_ok_reserved bytes cfg crc p h
    have hcfg := parseYfr1_ok_config bytes cfg crc p h
    have hpay := parseYfr1_ok_payload bytes cfg crc p h
    have htotal := parseYfr1_ok_total_length bytes cfg crc p h
    have hi := parseYfr1_bad_crc_priority bytes cfg crc hlen hmagic hver hfmt hres hcfg hpay
      (by omega) (by omega) hc
    rw [h] at hi
    simp at hi

/-- 解析失败错误优先于序号检查：`decodeYfr1` 原样返回解析错误。 -/
theorem decodeYfr1_parse_error_priority (bytes : List Nat) (cfg : YfrConfig)
    (crc : List Nat → List Nat → Nat) (expectedIndex : Nat) (e : FrameWireError)
    (h : parseYfr1 bytes cfg crc = .error e) :
    decodeYfr1 bytes cfg crc expectedIndex = .error e := by
  simp [decodeYfr1, h]

/-- 解析通过而序号不匹配时返回 `outOfOrder`。 -/
theorem decodeYfr1_outOfOrder_priority (bytes : List Nat) (cfg : YfrConfig)
    (crc : List Nat → List Nat → Nat) (expectedIndex : Nat) (p : YfrParsed)
    (h : parseYfr1 bytes cfg crc = .ok p) (hidx : p.frameIndex ≠ expectedIndex) :
    decodeYfr1 bytes cfg crc expectedIndex =
      .error (.outOfOrder expectedIndex p.frameIndex) := by
  simp [decodeYfr1, h, hidx]

/-- 解析通过且序号匹配时返回解析结果。 -/
theorem decodeYfr1_ok_of_parse (bytes : List Nat) (cfg : YfrConfig)
    (crc : List Nat → List Nat → Nat) (expectedIndex : Nat) (p : YfrParsed)
    (h : parseYfr1 bytes cfg crc = .ok p) (hidx : p.frameIndex = expectedIndex) :
    decodeYfr1 bytes cfg crc expectedIndex = .ok p := by
  simp [decodeYfr1, h, hidx]

/-- `decodeYfr1` 成功蕴含头部声明的帧序号等于期待序号。 -/
theorem decodeYfr1_ok_frame_index (bytes : List Nat) (cfg : YfrConfig)
    (crc : List Nat → List Nat → Nat) (expectedIndex : Nat) (p : YfrParsed)
    (h : decodeYfr1 bytes cfg crc expectedIndex = .ok p) :
    p.frameIndex = expectedIndex := by
  unfold decodeYfr1 at h
  cases hp : parseYfr1 bytes cfg crc with
  | error e =>
      rw [hp] at h
      simp at h
  | ok parsed =>
      rw [hp] at h
      by_cases hidx : parsed.frameIndex = expectedIndex
      · simp only [hidx, ne_eq, not_true_eq_false, ↓reduceIte, Except.ok.injEq] at h
        subst h
        exact hidx
      · simp [hidx] at h

/-- `decodeYfr1` 成功蕴含底层 `parseYfr1` 成功。 -/
theorem decodeYfr1_ok_parse (bytes : List Nat) (cfg : YfrConfig)
    (crc : List Nat → List Nat → Nat) (expectedIndex : Nat) (p : YfrParsed)
    (h : decodeYfr1 bytes cfg crc expectedIndex = .ok p) :
    parseYfr1 bytes cfg crc = .ok p := by
  unfold decodeYfr1 at h
  cases hp : parseYfr1 bytes cfg crc with
  | error e =>
      rw [hp] at h
      simp at h
  | ok parsed =>
      rw [hp] at h
      by_cases hidx : parsed.frameIndex = expectedIndex
      · simp only [hidx, ne_eq, not_true_eq_false, ↓reduceIte, Except.ok.injEq] at h
        simp [h]
      · simp [hidx] at h

end FrameWire

end Yue