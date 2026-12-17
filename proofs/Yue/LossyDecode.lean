import Yue.Wire

namespace Yue

section LossyDecode

/-- IMA ADPCM 载荷字节数：`ceil(sampleCount / 2)`。 -/
def imaPayloadBytes (sampleCount : Nat) : Nat := (sampleCount + 1) / 2

/-- IMA 载荷为 0 字节当且仅当一帧样本数为 0。 -/
theorem imaPayloadBytes_zero_iff (s : Nat) : imaPayloadBytes s = 0 ↔ s = 0 := by
  unfold imaPayloadBytes
  omega

/-- 一帧有样本时 IMA 载荷至少 1 字节。 -/
theorem imaPayloadBytes_pos (s : Nat) (h : 0 < s) : 0 < imaPayloadBytes s := by
  unfold imaPayloadBytes
  omega

/-- 偶数样本的 IMA 载荷恰为一半。 -/
theorem imaPayloadBytes_even (k : Nat) : imaPayloadBytes (2 * k) = k := by
  unfold imaPayloadBytes
  omega

/-- 奇数样本的 IMA 载荷为向上取整的一半。 -/
theorem imaPayloadBytes_odd (k : Nat) : imaPayloadBytes (2 * k + 1) = k + 1 := by
  unfold imaPayloadBytes
  omega

/-- IMA 载荷容量至少容纳全部样本的半字节，且不会多出超过 1 个半字节。 -/
theorem imaPayloadBytes_bounds (s : Nat) :
    s ≤ 2 * imaPayloadBytes s ∧ 2 * imaPayloadBytes s ≤ s + 1 := by
  unfold imaPayloadBytes
  omega

/-- `YLA1` 解码错误：容器校验错误、序号错、IMA 后端载荷长度错。 -/
inductive LossyDecodeError where
  | wire (error : WireError)
  | outOfOrder (expected got : Nat)
  | wrongPayloadSize (expected got : Nat)
  deriving DecidableEq, Repr

/-- `YLA1` 解码成功后的关键字段（整数模型）。 -/
structure LossyDecoded where
  frameIndex : Nat
  payloadLen : Nat
  totalLen : Nat
  deriving DecidableEq, Repr

/-- `YLA1` 解码模型：`parse_packet` 完整校验 → 序号匹配 → IMA 载荷长度匹配 → 成功。 -/
def decodeYla1
    (maxWord : Nat) (cfg : WireConfig)
    (expectedFormat expectedIndex expectedPayloadBytes actualCrc : Nat)
    (bytes : List Nat) : Except LossyDecodeError LossyDecoded :=
  match parseAndValidate maxWord cfg expectedFormat bytes.length actualCrc bytes with
  | .error e => .error (.wire e)
  | .ok (hdr, total) =>
      if hdr.frameIndex ≠ expectedIndex then
        .error (.outOfOrder expectedIndex hdr.frameIndex)
      else if hdr.payloadLen ≠ expectedPayloadBytes then
        .error (.wrongPayloadSize expectedPayloadBytes hdr.payloadLen)
      else
        .ok {
          frameIndex := hdr.frameIndex
          payloadLen := hdr.payloadLen
          totalLen := total
        }

/-- IMA 解码模型：期待载荷长度由配置的 `channels * samplesPerChannel` 计算。 -/
def decodeYla1Ima
    (maxWord : Nat) (cfg : WireConfig)
    (expectedFormat expectedIndex actualCrc : Nat)
    (bytes : List Nat) : Except LossyDecodeError LossyDecoded :=
  decodeYla1 maxWord cfg expectedFormat expectedIndex
    (imaPayloadBytes (cfg.channels * cfg.samplesPerChannel)) actualCrc bytes

/-- 容器层返回 `parseAndValidate` 的错误时，`decodeYla1` 原样包装为 `wire` 错误。 -/
theorem decodeYla1_wire_error_priority
    (maxWord : Nat) (cfg : WireConfig)
    (expectedFormat expectedIndex expectedPayloadBytes actualCrc : Nat)
    (bytes : List Nat) (e : WireError)
    (h : parseAndValidate maxWord cfg expectedFormat bytes.length actualCrc bytes = .error e) :
    decodeYla1 maxWord cfg expectedFormat expectedIndex expectedPayloadBytes actualCrc bytes =
      .error (.wire e) := by
  unfold decodeYla1
  rw [h]

/-- 输入不足 26 字节时，头长错误优先于任何字段/序号/载荷长度检查。 -/
theorem decodeYla1_short_truncated
    (maxWord : Nat) (cfg : WireConfig)
    (expectedFormat expectedIndex expectedPayloadBytes actualCrc : Nat)
    (bytes : List Nat) (h : bytes.length < yla1HeaderBytes) :
    decodeYla1 maxWord cfg expectedFormat expectedIndex expectedPayloadBytes actualCrc bytes =
      .error (.wire (.truncated yla1HeaderBytes bytes.length)) := by
  unfold decodeYla1
  rw [parseAndValidate_short_truncated maxWord cfg expectedFormat bytes.length actualCrc bytes h]

/-- 头长足够但魔数错误时返回 `BadMagic`，优先于其余错误。 -/
theorem decodeYla1_bad_magic
    (maxWord : Nat) (cfg : WireConfig)
    (expectedFormat expectedIndex expectedPayloadBytes actualCrc : Nat)
    (bytes : List Nat) (hge : yla1HeaderBytes ≤ bytes.length)
    (hm : takeN 4 bytes ≠ yla1Magic) :
    decodeYla1 maxWord cfg expectedFormat expectedIndex expectedPayloadBytes actualCrc bytes =
      .error (.wire .badMagic) := by
  unfold decodeYla1
  rw [parseAndValidate_bad_magic_of_bytes maxWord cfg expectedFormat bytes.length actualCrc
    bytes hge hm]

/-- 魔数正确但版本错误时返回 `BadVersion`，优先于格式/保留/配置/长度/CRC/序号。 -/
theorem decodeYla1_bad_version
    (maxWord : Nat) (cfg : WireConfig)
    (expectedFormat expectedIndex expectedPayloadBytes actualCrc : Nat)
    (bytes : List Nat) (hge : yla1HeaderBytes ≤ bytes.length)
    (hm : takeN 4 bytes = yla1Magic) (hv : wireByteAt bytes 4 ≠ 1) :
    decodeYla1 maxWord cfg expectedFormat expectedIndex expectedPayloadBytes actualCrc bytes =
      .error (.wire (.badVersion (wireByteAt bytes 4))) := by
  unfold decodeYla1
  rw [parseAndValidate_bad_version_of_bytes maxWord cfg expectedFormat bytes.length actualCrc
    bytes hge hm hv]

/-- 魔数与版本正确但格式错误时返回 `BadFormat`。 -/
theorem decodeYla1_bad_format
    (maxWord : Nat) (cfg : WireConfig)
    (expectedFormat expectedIndex expectedPayloadBytes actualCrc : Nat)
    (bytes : List Nat) (hge : yla1HeaderBytes ≤ bytes.length)
    (hm : takeN 4 bytes = yla1Magic) (hv : wireByteAt bytes 4 = 1)
    (hf : wireByteAt bytes 5 ≠ expectedFormat) :
    decodeYla1 maxWord cfg expectedFormat expectedIndex expectedPayloadBytes actualCrc bytes =
      .error (.wire (.badFormat (wireByteAt bytes 5))) := by
  unfold decodeYla1
  rw [parseAndValidate_bad_format_of_bytes maxWord cfg expectedFormat bytes.length actualCrc
    bytes hge hm hv hf]

/-- 前四项正确但保留字节非零时返回 `BadReserved`。 -/
theorem decodeYla1_bad_reserved
    (maxWord : Nat) (cfg : WireConfig)
    (expectedFormat expectedIndex expectedPayloadBytes actualCrc : Nat)
    (bytes : List Nat) (hge : yla1HeaderBytes ≤ bytes.length)
    (hm : takeN 4 bytes = yla1Magic) (hv : wireByteAt bytes 4 = 1)
    (hf : wireByteAt bytes 5 = expectedFormat) (hr : wireByteAt bytes 7 ≠ 0) :
    decodeYla1 maxWord cfg expectedFormat expectedIndex expectedPayloadBytes actualCrc bytes =
      .error (.wire (.badReserved (wireByteAt bytes 7))) := by
  unfold decodeYla1
  rw [parseAndValidate_bad_reserved_of_bytes maxWord cfg expectedFormat bytes.length actualCrc
    bytes hge hm hv hf hr]

/-- 头部五项中配置不匹配时返回 `ConfigMismatch`，优先于长度/CRC/序号。 -/
theorem decodeYla1_config_mismatch
    (maxWord : Nat) (cfg : WireConfig)
    (expectedFormat expectedIndex expectedPayloadBytes actualCrc : Nat)
    (bytes : List Nat) (hge : yla1HeaderBytes ≤ bytes.length)
    (hm : takeN 4 bytes = yla1Magic) (hv : wireByteAt bytes 4 = 1)
    (hf : wireByteAt bytes 5 = expectedFormat) (hr : wireByteAt bytes 7 = 0)
    (hc : ¬ (wireByteAt bytes 6 = cfg.channels ∧
      wireWordAt bytes 8 4 = cfg.sampleRate ∧
      wireWordAt bytes 12 2 = cfg.samplesPerChannel)) :
    decodeYla1 maxWord cfg expectedFormat expectedIndex expectedPayloadBytes actualCrc bytes =
      .error (.wire .configMismatch) := by
  unfold decodeYla1
  rw [parseAndValidate_config_mismatch_of_bytes maxWord cfg expectedFormat bytes.length
    actualCrc bytes hge hm hv hf hr hc]

/-- 头部字节全合法时，长度截断/尾随错误先于 CRC、序号与载荷长度检查。 -/
theorem decodeYla1_packet_len_error_priority
    (maxWord : Nat) (cfg : WireConfig)
    (expectedFormat expectedIndex expectedPayloadBytes actualCrc : Nat)
    (bytes : List Nat) (e : WireError)
    (hge : yla1HeaderBytes ≤ bytes.length)
    (hok : validateHeader cfg expectedFormat (wireHeaderOfBytes bytes) = none)
    (hlen : checkPacketLen maxWord bytes.length (wireWordAt bytes 18 4) = .error e) :
    decodeYla1 maxWord cfg expectedFormat expectedIndex expectedPayloadBytes actualCrc bytes =
      .error (.wire e) := by
  unfold decodeYla1
  rw [parseAndValidate_truncated_priority_of_bytes maxWord cfg expectedFormat bytes.length
    actualCrc bytes e hge hok hlen]

/-- 包短于声明总长时返回 `Truncated`，优先于 CRC/序号。 -/
theorem decodeYla1_truncated_body_priority
    (maxWord : Nat) (cfg : WireConfig)
    (expectedFormat expectedIndex expectedPayloadBytes actualCrc : Nat)
    (bytes : List Nat) (hge : yla1HeaderBytes ≤ bytes.length)
    (hok : validateHeader cfg expectedFormat (wireHeaderOfBytes bytes) = none)
    (hshort : yla1HeaderBytes + wireWordAt bytes 18 4 ≤ maxWord ∧
      bytes.length < yla1HeaderBytes + wireWordAt bytes 18 4) :
    decodeYla1 maxWord cfg expectedFormat expectedIndex expectedPayloadBytes actualCrc bytes =
      .error (.wire (.truncated (yla1HeaderBytes + wireWordAt bytes 18 4) bytes.length)) := by
  have hlen : checkPacketLen maxWord bytes.length (wireWordAt bytes 18 4) =
      .error (.truncated (yla1HeaderBytes + wireWordAt bytes 18 4) bytes.length) :=
    checkPacketLen_short_truncated maxWord bytes.length (wireWordAt bytes 18 4)
      hshort.1 hshort.2
  exact decodeYla1_packet_len_error_priority maxWord cfg expectedFormat expectedIndex
    expectedPayloadBytes actualCrc bytes
    (.truncated (yla1HeaderBytes + wireWordAt bytes 18 4) bytes.length)
    hge hok hlen

/-- 包长于声明总长时返回 `TrailingBytes`，优先于 CRC/序号。 -/
theorem decodeYla1_trailing_priority
    (maxWord : Nat) (cfg : WireConfig)
    (expectedFormat expectedIndex expectedPayloadBytes actualCrc : Nat)
    (bytes : List Nat) (hge : yla1HeaderBytes ≤ bytes.length)
    (hok : validateHeader cfg expectedFormat (wireHeaderOfBytes bytes) = none)
    (hlong : yla1HeaderBytes + wireWordAt bytes 18 4 ≤ maxWord ∧
      yla1HeaderBytes + wireWordAt bytes 18 4 < bytes.length) :
    decodeYla1 maxWord cfg expectedFormat expectedIndex expectedPayloadBytes actualCrc bytes =
      .error (.wire (.trailingBytes (yla1HeaderBytes + wireWordAt bytes 18 4) bytes.length)) := by
  unfold decodeYla1
  rw [parseAndValidate_trailing_priority_of_bytes maxWord cfg expectedFormat bytes.length
    actualCrc bytes hge hok hlong]

/-- 头部与长度合法但 CRC 不匹配时返回 `BadCrc`，优先于序号与载荷长度。 -/
theorem decodeYla1_bad_crc_priority
    (maxWord : Nat) (cfg : WireConfig)
    (expectedFormat expectedIndex expectedPayloadBytes actualCrc : Nat)
    (bytes : List Nat) (hge : yla1HeaderBytes ≤ bytes.length)
    (hok : validateHeader cfg expectedFormat (wireHeaderOfBytes bytes) = none)
    (hpacket : bytes.length = yla1HeaderBytes + wireWordAt bytes 18 4)
    (hmax : yla1HeaderBytes + wireWordAt bytes 18 4 ≤ maxWord)
    (hcrc : wireWordAt bytes 22 4 ≠ actualCrc) :
    decodeYla1 maxWord cfg expectedFormat expectedIndex expectedPayloadBytes actualCrc bytes =
      .error (.wire (.badCrc (wireWordAt bytes 22 4) actualCrc)) := by
  have hl : checkPacketLen maxWord bytes.length (wireWordAt bytes 18 4) =
      .ok (yla1HeaderBytes + wireWordAt bytes 18 4) :=
    checkPacketLen_ok maxWord bytes.length (wireWordAt bytes 18 4) hmax hpacket
  unfold decodeYla1
  rw [parseAndValidate_bad_crc_of_bytes maxWord cfg expectedFormat bytes.length actualCrc
    bytes hge hok hl hcrc]

/-- 容器层全部通过时，`decodeYla1` 只剩序号与载荷长度两个判断。 -/
theorem decodeYla1_of_wire_ok
    (maxWord : Nat) (cfg : WireConfig)
    (expectedFormat expectedIndex expectedPayloadBytes actualCrc : Nat)
    (bytes : List Nat) (hdr : WireHeader) (total : Nat)
    (h : parseAndValidate maxWord cfg expectedFormat bytes.length actualCrc bytes =
      .ok (hdr, total)) :
    decodeYla1 maxWord cfg expectedFormat expectedIndex expectedPayloadBytes actualCrc bytes =
      if hdr.frameIndex ≠ expectedIndex then
        .error (.outOfOrder expectedIndex hdr.frameIndex)
      else if hdr.payloadLen ≠ expectedPayloadBytes then
        .error (.wrongPayloadSize expectedPayloadBytes hdr.payloadLen)
      else
        .ok {
          frameIndex := hdr.frameIndex
          payloadLen := hdr.payloadLen
          totalLen := total
        } := by
  unfold decodeYla1
  rw [h]

/-- 容器层通过但序号不匹配时返回 `OutOfOrder`，优先于载荷长度与后端解码。 -/
theorem decodeYla1_outOfOrder_priority
    (maxWord : Nat) (cfg : WireConfig)
    (expectedFormat expectedIndex expectedPayloadBytes actualCrc : Nat)
    (bytes : List Nat) (hdr : WireHeader) (total : Nat)
    (h : parseAndValidate maxWord cfg expectedFormat bytes.length actualCrc bytes =
      .ok (hdr, total))
    (hframe : hdr.frameIndex ≠ expectedIndex) :
    decodeYla1 maxWord cfg expectedFormat expectedIndex expectedPayloadBytes actualCrc bytes =
      .error (.outOfOrder expectedIndex hdr.frameIndex) := by
  rw [decodeYla1_of_wire_ok maxWord cfg expectedFormat expectedIndex expectedPayloadBytes
    actualCrc bytes hdr total h]
  simp [hframe]

/-- 字节级全合法但帧序号不匹配时返回 `OutOfOrder`。 -/
theorem decodeYla1_outOfOrder_of_bytes
    (maxWord : Nat) (cfg : WireConfig)
    (expectedFormat expectedIndex expectedPayloadBytes actualCrc : Nat)
    (bytes : List Nat) (hge : yla1HeaderBytes ≤ bytes.length)
    (hok : validateHeader cfg expectedFormat (wireHeaderOfBytes bytes) = none)
    (hpacket : bytes.length = yla1HeaderBytes + wireWordAt bytes 18 4)
    (hmax : yla1HeaderBytes + wireWordAt bytes 18 4 ≤ maxWord)
    (hcrc : wireWordAt bytes 22 4 = actualCrc)
    (hframe : wireWordAt bytes 14 4 ≠ expectedIndex) :
    decodeYla1 maxWord cfg expectedFormat expectedIndex expectedPayloadBytes actualCrc bytes =
      .error (.outOfOrder expectedIndex (wireWordAt bytes 14 4)) := by
  have hw := parseAndValidate_ok_of_bytes maxWord cfg expectedFormat bytes.length actualCrc
    bytes hge hok hpacket hmax hcrc
  rw [decodeYla1_of_wire_ok maxWord cfg expectedFormat expectedIndex expectedPayloadBytes
    actualCrc bytes (wireHeaderOfBytes bytes) (yla1HeaderBytes + wireWordAt bytes 18 4) hw]
  simp [wireHeaderOfBytes, hframe]

/-- 容器层与序号均通过但载荷长度与预期不符时返回 `WrongPayloadSize`。 -/
theorem decodeYla1_wrongPayloadSize_priority
    (maxWord : Nat) (cfg : WireConfig)
    (expectedFormat expectedIndex expectedPayloadBytes actualCrc : Nat)
    (bytes : List Nat) (hdr : WireHeader) (total : Nat)
    (h : parseAndValidate maxWord cfg expectedFormat bytes.length actualCrc bytes =
      .ok (hdr, total))
    (hframe : hdr.frameIndex = expectedIndex)
    (hpay : hdr.payloadLen ≠ expectedPayloadBytes) :
    decodeYla1 maxWord cfg expectedFormat expectedIndex expectedPayloadBytes actualCrc bytes =
      .error (.wrongPayloadSize expectedPayloadBytes hdr.payloadLen) := by
  rw [decodeYla1_of_wire_ok maxWord cfg expectedFormat expectedIndex expectedPayloadBytes
    actualCrc bytes hdr total h]
  simp [hframe, hpay]

/-- 字节级全合法且序号匹配，但载荷长度与预期不符时返回 `WrongPayloadSize`。 -/
theorem decodeYla1_wrongPayloadSize_of_bytes
    (maxWord : Nat) (cfg : WireConfig)
    (expectedFormat expectedIndex expectedPayloadBytes actualCrc : Nat)
    (bytes : List Nat) (hge : yla1HeaderBytes ≤ bytes.length)
    (hok : validateHeader cfg expectedFormat (wireHeaderOfBytes bytes) = none)
    (hpacket : bytes.length = yla1HeaderBytes + wireWordAt bytes 18 4)
    (hmax : yla1HeaderBytes + wireWordAt bytes 18 4 ≤ maxWord)
    (hcrc : wireWordAt bytes 22 4 = actualCrc)
    (hframe : wireWordAt bytes 14 4 = expectedIndex)
    (hpay : wireWordAt bytes 18 4 ≠ expectedPayloadBytes) :
    decodeYla1 maxWord cfg expectedFormat expectedIndex expectedPayloadBytes actualCrc bytes =
      .error (.wrongPayloadSize expectedPayloadBytes (wireWordAt bytes 18 4)) := by
  have hw := parseAndValidate_ok_of_bytes maxWord cfg expectedFormat bytes.length actualCrc
    bytes hge hok hpacket hmax hcrc
  rw [decodeYla1_of_wire_ok maxWord cfg expectedFormat expectedIndex expectedPayloadBytes
    actualCrc bytes (wireHeaderOfBytes bytes) (yla1HeaderBytes + wireWordAt bytes 18 4) hw]
  simp [wireHeaderOfBytes, hframe, hpay]

/-- 容器层、序号与载荷长度全部通过时解码成功并返回解析结果。 -/
theorem decodeYla1_ok_of_all
    (maxWord : Nat) (cfg : WireConfig)
    (expectedFormat expectedIndex expectedPayloadBytes actualCrc : Nat)
    (bytes : List Nat) (hdr : WireHeader) (total : Nat)
    (h : parseAndValidate maxWord cfg expectedFormat bytes.length actualCrc bytes =
      .ok (hdr, total))
    (hframe : hdr.frameIndex = expectedIndex)
    (hpay : hdr.payloadLen = expectedPayloadBytes) :
    decodeYla1 maxWord cfg expectedFormat expectedIndex expectedPayloadBytes actualCrc bytes =
      .ok {
        frameIndex := hdr.frameIndex
        payloadLen := hdr.payloadLen
        totalLen := total
      } := by
  rw [decodeYla1_of_wire_ok maxWord cfg expectedFormat expectedIndex expectedPayloadBytes
    actualCrc bytes hdr total h]
  simp [hframe, hpay]

/-- 字节级全部条件满足且序号/载荷长度匹配时解码成功。 -/
theorem decodeYla1_ok_of_bytes
    (maxWord : Nat) (cfg : WireConfig)
    (expectedFormat expectedIndex expectedPayloadBytes actualCrc : Nat)
    (bytes : List Nat) (hge : yla1HeaderBytes ≤ bytes.length)
    (hok : validateHeader cfg expectedFormat (wireHeaderOfBytes bytes) = none)
    (hpacket : bytes.length = yla1HeaderBytes + wireWordAt bytes 18 4)
    (hmax : yla1HeaderBytes + wireWordAt bytes 18 4 ≤ maxWord)
    (hcrc : wireWordAt bytes 22 4 = actualCrc)
    (hframe : wireWordAt bytes 14 4 = expectedIndex)
    (hpay : wireWordAt bytes 18 4 = expectedPayloadBytes) :
    decodeYla1 maxWord cfg expectedFormat expectedIndex expectedPayloadBytes actualCrc bytes =
      .ok {
        frameIndex := wireWordAt bytes 14 4
        payloadLen := wireWordAt bytes 18 4
        totalLen := yla1HeaderBytes + wireWordAt bytes 18 4
      } := by
  have hw := parseAndValidate_ok_of_bytes maxWord cfg expectedFormat bytes.length actualCrc
    bytes hge hok hpacket hmax hcrc
  rw [decodeYla1_of_wire_ok maxWord cfg expectedFormat expectedIndex expectedPayloadBytes
    actualCrc bytes (wireHeaderOfBytes bytes) (yla1HeaderBytes + wireWordAt bytes 18 4) hw]
  simp [wireHeaderOfBytes, hframe, hpay]

/-- 拆出 `parseAndValidate` 成功的全部字段条件（含头长与总长关系）。 -/
theorem parseAndValidate_ok_props
    (maxWord : Nat) (cfg : WireConfig)
    (expectedFormat packetLen actualCrc : Nat)
    (bytes : List Nat) (hdr : WireHeader) (total : Nat)
    (h : parseAndValidate maxWord cfg expectedFormat packetLen actualCrc bytes =
      .ok (hdr, total)) :
    hdr.magic = yla1Magic ∧ hdr.version = 1 ∧ hdr.format = expectedFormat ∧
      hdr.reserved = 0 ∧ hdr.channels = cfg.channels ∧
      hdr.sampleRate = cfg.sampleRate ∧
      hdr.samplesPerChannel = cfg.samplesPerChannel ∧
      yla1HeaderBytes + hdr.payloadLen ≤ maxWord ∧
      packetLen = yla1HeaderBytes + hdr.payloadLen ∧
      hdr.crc = actualCrc ∧
      total = yla1HeaderBytes + hdr.payloadLen := by
  unfold parseAndValidate at h
  cases hp : parseWireHeader bytes with
  | error e => simp [hp] at h
  | ok parsed =>
      cases hv : validatePacket maxWord cfg expectedFormat packetLen actualCrc parsed with
      | error e => simp [hp, hv] at h
      | ok got =>
          simp only [hp, hv, Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          exact (validatePacket_ok_iff maxWord cfg expectedFormat packetLen actualCrc got parsed).mp hv

/-- 拆出 `decodeYla1` 成功时的解析结果、输出字段与序号/载荷匹配条件。 -/
theorem decodeYla1_ok_components
    (maxWord : Nat) (cfg : WireConfig)
    (expectedFormat expectedIndex expectedPayloadBytes actualCrc : Nat)
    (bytes : List Nat) (d : LossyDecoded)
    (hd : decodeYla1 maxWord cfg expectedFormat expectedIndex expectedPayloadBytes actualCrc bytes =
      .ok d) :
    ∃ hdr total, parseAndValidate maxWord cfg expectedFormat bytes.length actualCrc bytes =
        .ok (hdr, total) ∧
      d.frameIndex = hdr.frameIndex ∧ d.payloadLen = hdr.payloadLen ∧ d.totalLen = total ∧
      hdr.frameIndex = expectedIndex ∧ hdr.payloadLen = expectedPayloadBytes := by
  unfold decodeYla1 at hd
  cases hp : parseAndValidate maxWord cfg expectedFormat bytes.length actualCrc bytes with
  | error e => simp [hp] at hd
  | ok res =>
      rcases res with ⟨hdr, total⟩
      by_cases hf : hdr.frameIndex ≠ expectedIndex
      · simp [hp, hf] at hd
      · by_cases hpay : hdr.payloadLen ≠ expectedPayloadBytes
        · simp [hp, hf, hpay] at hd
        · simp only [hp, hf, hpay, ↓reduceIte, Except.ok.injEq] at hd
          have hd' : d = {
              frameIndex := hdr.frameIndex
              payloadLen := hdr.payloadLen
              totalLen := total
            } := hd.symm
          rw [hd']
          refine ⟨hdr, total, rfl, rfl, rfl, rfl, ?_, ?_⟩
          · exact Decidable.byContradiction fun hne => hf hne
          · exact Decidable.byContradiction fun hne => hpay hne

/-- 若 `parseAndValidate` 成功且长度至少 26，则解析头必等于字节抽取函数。 -/
theorem wireHeaderOfBytes_eq_of_parse_ok
    (maxWord : Nat) (cfg : WireConfig)
    (expectedFormat packetLen actualCrc : Nat)
    (bytes : List Nat) (hdr : WireHeader) (total : Nat)
    (hp : parseAndValidate maxWord cfg expectedFormat packetLen actualCrc bytes =
      .ok (hdr, total))
    (hge : yla1HeaderBytes ≤ bytes.length) :
    wireHeaderOfBytes bytes = hdr := by
  unfold parseAndValidate at hp
  rw [parseWireHeader_eq_ok_of_ge bytes hge] at hp
  cases hv : validatePacket maxWord cfg expectedFormat packetLen actualCrc
      (wireHeaderOfBytes bytes) with
  | error e => simp [hv] at hp
  | ok got => simp [hv] at hp; exact hp.1

/-- 解码成功必然对应容器层解析校验成功。 -/
theorem decodeYla1_ok_parse
    (maxWord : Nat) (cfg : WireConfig)
    (expectedFormat expectedIndex expectedPayloadBytes actualCrc : Nat)
    (bytes : List Nat) (d : LossyDecoded)
    (hd : decodeYla1 maxWord cfg expectedFormat expectedIndex expectedPayloadBytes actualCrc bytes =
      .ok d) :
    ∃ hdr total, parseAndValidate maxWord cfg expectedFormat bytes.length actualCrc bytes =
      .ok (hdr, total) := by
  rcases decodeYla1_ok_components maxWord cfg expectedFormat expectedIndex
    expectedPayloadBytes actualCrc bytes d hd with ⟨hdr, total, hp, _⟩
  exact ⟨hdr, total, hp⟩

/-- 解码成功的帧序号必须等于期待序号。 -/
theorem decodeYla1_ok_frameIndex
    (maxWord : Nat) (cfg : WireConfig)
    (expectedFormat expectedIndex expectedPayloadBytes actualCrc : Nat)
    (bytes : List Nat) (d : LossyDecoded)
    (hd : decodeYla1 maxWord cfg expectedFormat expectedIndex expectedPayloadBytes actualCrc bytes =
      .ok d) :
    d.frameIndex = expectedIndex := by
  rcases decodeYla1_ok_components maxWord cfg expectedFormat expectedIndex
    expectedPayloadBytes actualCrc bytes d hd with ⟨hdr, total, hp, hfi, _, _, hframe, _⟩
  rw [hfi, hframe]

/-- 解码成功的载荷长度必须等于后端预期载荷字节数。 -/
theorem decodeYla1_ok_payloadLen
    (maxWord : Nat) (cfg : WireConfig)
    (expectedFormat expectedIndex expectedPayloadBytes actualCrc : Nat)
    (bytes : List Nat) (d : LossyDecoded)
    (hd : decodeYla1 maxWord cfg expectedFormat expectedIndex expectedPayloadBytes actualCrc bytes =
      .ok d) :
    d.payloadLen = expectedPayloadBytes := by
  rcases decodeYla1_ok_components maxWord cfg expectedFormat expectedIndex
    expectedPayloadBytes actualCrc bytes d hd with ⟨hdr, total, hp, _, hpl, _, _, hpay⟩
  rw [hpl, hpay]

/-- 解码成功的总长度等于 `26 + payload_len`。 -/
theorem decodeYla1_ok_totalLen
    (maxWord : Nat) (cfg : WireConfig)
    (expectedFormat expectedIndex expectedPayloadBytes actualCrc : Nat)
    (bytes : List Nat) (d : LossyDecoded)
    (hd : decodeYla1 maxWord cfg expectedFormat expectedIndex expectedPayloadBytes actualCrc bytes =
      .ok d) :
    d.totalLen = yla1HeaderBytes + d.payloadLen := by
  rcases decodeYla1_ok_components maxWord cfg expectedFormat expectedIndex
    expectedPayloadBytes actualCrc bytes d hd with ⟨hdr, total, hp, _, hpl, htl, _, _⟩
  rcases parseAndValidate_ok_props maxWord cfg expectedFormat bytes.length actualCrc
    bytes hdr total hp with ⟨_, _, _, _, _, _, _, _, _, _, htot⟩
  rw [htl, htot, hpl]

/-- 解码成功蕴含输入长度恰为 `26 + payload_len`。 -/
theorem decodeYla1_ok_input_length
    (maxWord : Nat) (cfg : WireConfig)
    (expectedFormat expectedIndex expectedPayloadBytes actualCrc : Nat)
    (bytes : List Nat) (d : LossyDecoded)
    (hd : decodeYla1 maxWord cfg expectedFormat expectedIndex expectedPayloadBytes actualCrc bytes =
      .ok d) :
    bytes.length = yla1HeaderBytes + d.payloadLen := by
  rcases decodeYla1_ok_components maxWord cfg expectedFormat expectedIndex
    expectedPayloadBytes actualCrc bytes d hd with ⟨hdr, total, hp, _, hpl, _, _, _⟩
  rcases parseAndValidate_ok_props maxWord cfg expectedFormat bytes.length actualCrc
    bytes hdr total hp with ⟨_, _, _, _, _, _, _, _, hlen, _, _⟩
  rw [hlen, hpl]

/-- 解码成功蕴含输入长度至少为 26。 -/
theorem decodeYla1_ok_length_ge
    (maxWord : Nat) (cfg : WireConfig)
    (expectedFormat expectedIndex expectedPayloadBytes actualCrc : Nat)
    (bytes : List Nat) (d : LossyDecoded)
    (hd : decodeYla1 maxWord cfg expectedFormat expectedIndex expectedPayloadBytes actualCrc bytes =
      .ok d) :
    yla1HeaderBytes ≤ bytes.length := by
  have hl := decodeYla1_ok_input_length maxWord cfg expectedFormat expectedIndex
    expectedPayloadBytes actualCrc bytes d hd
  omega

/-- 解码成功蕴含魔数字段等于 `YLA1`。 -/
theorem decodeYla1_ok_magic
    (maxWord : Nat) (cfg : WireConfig)
    (expectedFormat expectedIndex expectedPayloadBytes actualCrc : Nat)
    (bytes : List Nat) (d : LossyDecoded)
    (hd : decodeYla1 maxWord cfg expectedFormat expectedIndex expectedPayloadBytes actualCrc bytes =
      .ok d) :
    (wireHeaderOfBytes bytes).magic = yla1Magic := by
  rcases decodeYla1_ok_components maxWord cfg expectedFormat expectedIndex
    expectedPayloadBytes actualCrc bytes d hd with ⟨hdr, total, hp, _, _, _, _, _⟩
  have hge := decodeYla1_ok_length_ge maxWord cfg expectedFormat expectedIndex
    expectedPayloadBytes actualCrc bytes d hd
  have hhdr := wireHeaderOfBytes_eq_of_parse_ok maxWord cfg expectedFormat bytes.length
    actualCrc bytes hdr total hp hge
  rcases parseAndValidate_ok_props maxWord cfg expectedFormat bytes.length actualCrc
    bytes hdr total hp with ⟨hm, _, _, _, _, _, _, _, _, _, _⟩
  rw [hhdr]
  exact hm

/-- 解码成功蕴含版本字段为 1。 -/
theorem decodeYla1_ok_version
    (maxWord : Nat) (cfg : WireConfig)
    (expectedFormat expectedIndex expectedPayloadBytes actualCrc : Nat)
    (bytes : List Nat) (d : LossyDecoded)
    (hd : decodeYla1 maxWord cfg expectedFormat expectedIndex expectedPayloadBytes actualCrc bytes =
      .ok d) :
    (wireHeaderOfBytes bytes).version = 1 := by
  rcases decodeYla1_ok_components maxWord cfg expectedFormat expectedIndex
    expectedPayloadBytes actualCrc bytes d hd with ⟨hdr, total, hp, _, _, _, _, _⟩
  have hge := decodeYla1_ok_length_ge maxWord cfg expectedFormat expectedIndex
    expectedPayloadBytes actualCrc bytes d hd
  have hhdr := wireHeaderOfBytes_eq_of_parse_ok maxWord cfg expectedFormat bytes.length
    actualCrc bytes hdr total hp hge
  rcases parseAndValidate_ok_props maxWord cfg expectedFormat bytes.length actualCrc
    bytes hdr total hp with ⟨_, hv, _, _, _, _, _, _, _, _, _⟩
  rw [hhdr]
  exact hv

/-- 解码成功蕴含格式字段等于期待格式。 -/
theorem decodeYla1_ok_format
    (maxWord : Nat) (cfg : WireConfig)
    (expectedFormat expectedIndex expectedPayloadBytes actualCrc : Nat)
    (bytes : List Nat) (d : LossyDecoded)
    (hd : decodeYla1 maxWord cfg expectedFormat expectedIndex expectedPayloadBytes actualCrc bytes =
      .ok d) :
    (wireHeaderOfBytes bytes).format = expectedFormat := by
  rcases decodeYla1_ok_components maxWord cfg expectedFormat expectedIndex
    expectedPayloadBytes actualCrc bytes d hd with ⟨hdr, total, hp, _, _, _, _, _⟩
  have hge := decodeYla1_ok_length_ge maxWord cfg expectedFormat expectedIndex
    expectedPayloadBytes actualCrc bytes d hd
  have hhdr := wireHeaderOfBytes_eq_of_parse_ok maxWord cfg expectedFormat bytes.length
    actualCrc bytes hdr total hp hge
  rcases parseAndValidate_ok_props maxWord cfg expectedFormat bytes.length actualCrc
    bytes hdr total hp with ⟨_, _, hfmt, _, _, _, _, _, _, _, _⟩
  rw [hhdr]
  exact hfmt

/-- 解码成功蕴含保留字段为 0。 -/
theorem decodeYla1_ok_reserved
    (maxWord : Nat) (cfg : WireConfig)
    (expectedFormat expectedIndex expectedPayloadBytes actualCrc : Nat)
    (bytes : List Nat) (d : LossyDecoded)
    (hd : decodeYla1 maxWord cfg expectedFormat expectedIndex expectedPayloadBytes actualCrc bytes =
      .ok d) :
    (wireHeaderOfBytes bytes).reserved = 0 := by
  rcases decodeYla1_ok_components maxWord cfg expectedFormat expectedIndex
    expectedPayloadBytes actualCrc bytes d hd with ⟨hdr, total, hp, _, _, _, _, _⟩
  have hge := decodeYla1_ok_length_ge maxWord cfg expectedFormat expectedIndex
    expectedPayloadBytes actualCrc bytes d hd
  have hhdr := wireHeaderOfBytes_eq_of_parse_ok maxWord cfg expectedFormat bytes.length
    actualCrc bytes hdr total hp hge
  rcases parseAndValidate_ok_props maxWord cfg expectedFormat bytes.length actualCrc
    bytes hdr total hp with ⟨_, _, _, hres, _, _, _, _, _, _, _⟩
  rw [hhdr]
  exact hres

/-- 解码成功蕴含配置字段与解码器配置一致。 -/
theorem decodeYla1_ok_config
    (maxWord : Nat) (cfg : WireConfig)
    (expectedFormat expectedIndex expectedPayloadBytes actualCrc : Nat)
    (bytes : List Nat) (d : LossyDecoded)
    (hd : decodeYla1 maxWord cfg expectedFormat expectedIndex expectedPayloadBytes actualCrc bytes =
      .ok d) :
    (wireHeaderOfBytes bytes).channels = cfg.channels ∧
      (wireHeaderOfBytes bytes).sampleRate = cfg.sampleRate ∧
      (wireHeaderOfBytes bytes).samplesPerChannel = cfg.samplesPerChannel := by
  rcases decodeYla1_ok_components maxWord cfg expectedFormat expectedIndex
    expectedPayloadBytes actualCrc bytes d hd with ⟨hdr, total, hp, _, _, _, _, _⟩
  have hge := decodeYla1_ok_length_ge maxWord cfg expectedFormat expectedIndex
    expectedPayloadBytes actualCrc bytes d hd
  have hhdr := wireHeaderOfBytes_eq_of_parse_ok maxWord cfg expectedFormat bytes.length
    actualCrc bytes hdr total hp hge
  rcases parseAndValidate_ok_props maxWord cfg expectedFormat bytes.length actualCrc
    bytes hdr total hp with ⟨_, _, _, _, hch, hsr, hspc, _, _, _, _⟩
  rw [hhdr]
  exact ⟨hch, hsr, hspc⟩

/-- 解码成功蕴含 CRC 字段等于重算校验值。 -/
theorem decodeYla1_ok_crc
    (maxWord : Nat) (cfg : WireConfig)
    (expectedFormat expectedIndex expectedPayloadBytes actualCrc : Nat)
    (bytes : List Nat) (d : LossyDecoded)
    (hd : decodeYla1 maxWord cfg expectedFormat expectedIndex expectedPayloadBytes actualCrc bytes =
      .ok d) :
    (wireHeaderOfBytes bytes).crc = actualCrc := by
  rcases decodeYla1_ok_components maxWord cfg expectedFormat expectedIndex
    expectedPayloadBytes actualCrc bytes d hd with ⟨hdr, total, hp, _, _, _, _, _⟩
  have hge := decodeYla1_ok_length_ge maxWord cfg expectedFormat expectedIndex
    expectedPayloadBytes actualCrc bytes d hd
  have hhdr := wireHeaderOfBytes_eq_of_parse_ok maxWord cfg expectedFormat bytes.length
    actualCrc bytes hdr total hp hge
  rcases parseAndValidate_ok_props maxWord cfg expectedFormat bytes.length actualCrc
    bytes hdr total hp with ⟨_, _, _, _, _, _, _, _, _, hcrc, _⟩
  rw [hhdr]
  exact hcrc

/-- IMA 解码成功蕴含载荷长度等于 `ceil(channels * samplesPerChannel / 2)`。 -/
theorem decodeYla1Ima_ok_payloadBytes
    (maxWord : Nat) (cfg : WireConfig)
    (expectedFormat expectedIndex actualCrc : Nat)
    (bytes : List Nat) (d : LossyDecoded)
    (hd : decodeYla1Ima maxWord cfg expectedFormat expectedIndex actualCrc bytes = .ok d) :
    d.payloadLen = imaPayloadBytes (cfg.channels * cfg.samplesPerChannel) := by
  unfold decodeYla1Ima at hd
  exact decodeYla1_ok_payloadLen maxWord cfg expectedFormat expectedIndex
    (imaPayloadBytes (cfg.channels * cfg.samplesPerChannel)) actualCrc bytes d hd

/-- IMA 解码遇到序号错时优先返回 `OutOfOrder`，不会走到载荷长度/后端解码。 -/
theorem decodeYla1Ima_outOfOrder_priority
    (maxWord : Nat) (cfg : WireConfig)
    (expectedFormat expectedIndex actualCrc : Nat)
    (bytes : List Nat) (hdr : WireHeader) (total : Nat)
    (h : parseAndValidate maxWord cfg expectedFormat bytes.length actualCrc bytes =
      .ok (hdr, total))
    (hframe : hdr.frameIndex ≠ expectedIndex) :
    decodeYla1Ima maxWord cfg expectedFormat expectedIndex actualCrc bytes =
      .error (.outOfOrder expectedIndex hdr.frameIndex) := by
  unfold decodeYla1Ima
  exact decodeYla1_outOfOrder_priority maxWord cfg expectedFormat expectedIndex
    (imaPayloadBytes (cfg.channels * cfg.samplesPerChannel)) actualCrc bytes hdr total h hframe

/-- IMA 解码在容器与序号通过后，载荷长度不等于配置计算值时返回 `WrongPayloadSize`。 -/
theorem decodeYla1Ima_wrongPayloadSize_priority
    (maxWord : Nat) (cfg : WireConfig)
    (expectedFormat expectedIndex actualCrc : Nat)
    (bytes : List Nat) (hdr : WireHeader) (total : Nat)
    (h : parseAndValidate maxWord cfg expectedFormat bytes.length actualCrc bytes =
      .ok (hdr, total))
    (hframe : hdr.frameIndex = expectedIndex)
    (hpay : hdr.payloadLen ≠ imaPayloadBytes (cfg.channels * cfg.samplesPerChannel)) :
    decodeYla1Ima maxWord cfg expectedFormat expectedIndex actualCrc bytes =
      .error (.wrongPayloadSize (imaPayloadBytes (cfg.channels * cfg.samplesPerChannel))
        hdr.payloadLen) := by
  unfold decodeYla1Ima
  exact decodeYla1_wrongPayloadSize_priority maxWord cfg expectedFormat expectedIndex
    (imaPayloadBytes (cfg.channels * cfg.samplesPerChannel)) actualCrc bytes hdr total h hframe hpay

end LossyDecode

end Yue
