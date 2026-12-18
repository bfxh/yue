import Yue.Basic
import Yue.Frame
import Yue.FrameWire
import Yue.LossyDecode

/-!
`YFR1`/`YLA1` 解码状态机与副作用模型。

- 状态包含期待序号 `expectedIndex` 与已输出样本缓冲 `samples`；
- 容器/序号/载荷检查失败时返回错误，且后状态与输入状态**逐字段相等**（不改输出、不推进序号）；
- 解码成功时追加重建样本，并把期待序号推进到 32 位回绕的 `nextIndex`；
- `conceal` 成功时追加 `sampleCount` 个 0 并推进期待序号，失败同样保持状态不变；
- 所有转移保持 `expectedIndex < 2^32` 不变量。
-/

namespace Yue

section FrameState

/-- 解码器的抽象状态：期待序号 + 已经写入输出缓冲的样本。 -/
structure FrameState where
  expectedIndex : Nat
  samples : List Int
deriving DecidableEq, Repr

/-- 一次帧操作的元信息（对应 Rust `FrameInfo` 的整数模型）。 -/
structure FrameStepInfo where
  frameIndex : Nat
  payloadBytes : Nat
  concealed : Bool
deriving DecidableEq, Repr

/-- 带副作用的操作结果：返回结果和操作后的完整状态。 -/
structure FrameStepResult (ε : Type) where
  result : Except ε FrameStepInfo
  state : FrameState

/-- 32 位期待序号仍落在合法范围内。 -/
def FrameState.Valid (st : FrameState) : Prop := st.expectedIndex < 4294967296

/-- Rust `PcmFrameDecoder::decode_into` 的参考模型：成功追加 `decoded`，失败完全不动状态。 -/
def decodeYfr1Step (bytes : List Nat) (cfg : YfrConfig)
    (crc : List Nat → List Nat → Nat) (decoded : List Int) (st : FrameState) :
    FrameStepResult FrameWireError :=
  match decodeYfr1 bytes cfg crc st.expectedIndex with
  | .error e => { result := .error e, state := st }
  | .ok p =>
      { result := .ok { frameIndex := p.frameIndex, payloadBytes := p.payloadLen, concealed := false },
        state := { expectedIndex := nextIndex st.expectedIndex,
                   samples := st.samples ++ decoded } }

/-- 把 `decodeYla1`/`decodeYla1Ima` 的结果套上状态转移。 -/
def applyLossyResult (res : Except LossyDecodeError LossyDecoded)
    (decoded : List Int) (st : FrameState) : FrameStepResult LossyDecodeError :=
  match res with
  | .error e => { result := .error e, state := st }
  | .ok d =>
      { result := .ok { frameIndex := d.frameIndex, payloadBytes := d.payloadLen, concealed := false },
        state := { expectedIndex := nextIndex st.expectedIndex,
                   samples := st.samples ++ decoded } }

/-- Rust `LossyDecoder::decode_into` 的参考模型（由调用方给出预期载荷字节数）。 -/
def decodeYla1Step (maxWord : Nat) (cfg : WireConfig)
    (expectedFormat expectedPayloadBytes actualCrc : Nat)
    (bytes : List Nat) (decoded : List Int) (st : FrameState) :
    FrameStepResult LossyDecodeError :=
  applyLossyResult
    (decodeYla1 maxWord cfg expectedFormat st.expectedIndex expectedPayloadBytes actualCrc bytes)
    decoded st

/-- IMA 配置下的 `YLA1` 解码状态转移。 -/
def decodeYla1ImaStep (maxWord : Nat) (cfg : WireConfig)
    (expectedFormat actualCrc : Nat)
    (bytes : List Nat) (decoded : List Int) (st : FrameState) :
    FrameStepResult LossyDecodeError :=
  applyLossyResult
    (decodeYla1Ima maxWord cfg expectedFormat st.expectedIndex actualCrc bytes)
    decoded st

/-- `conceal` 的参考模型：`failure = none` 追加静音并推进序号；`some code` 保持状态不变。 -/
def concealStep (sampleCount : Nat) (failure : Option Nat) (st : FrameState) :
    FrameStepResult Nat :=
  match failure with
  | some code => { result := .error code, state := st }
  | none =>
      { result := .ok { frameIndex := st.expectedIndex, payloadBytes := 0, concealed := true },
        state := { expectedIndex := nextIndex st.expectedIndex,
                   samples := st.samples ++ List.replicate sampleCount (0 : Int) } }

/-- `nextIndex` 始终落在 32 位范围内。 -/
theorem nextIndex_lt (i : Nat) : nextIndex i < 4294967296 := by
  unfold nextIndex
  exact Nat.mod_lt _ (by decide)

/-- 合法状态下，下一序号要么严格 `+1`，要么在 `u32::MAX` 后回绕到 0。 -/
theorem nextIndex_cases (i : Nat) (h : i < 4294967296) :
    nextIndex i = if i = 4294967295 then 0 else i + 1 := by
  by_cases hmax : i = 4294967295
  · subst hmax
    simp [nextIndex_wraps]
  · have hlt : i + 1 < 4294967296 := by omega
    simp only [hmax, ite_false, nextIndex]
    exact Nat.mod_eq_of_lt hlt

/-- 状态转移保持 32 位期待序号不变量。 -/
theorem nextIndex_valid (i : Nat) : nextIndex i < 4294967296 := nextIndex_lt i

/-- 解码成功（按 `decodeYfr1` 成功）时，结果元信息、追加输出与序号推进的完整刻画。 -/
theorem decodeYfr1Step_ok_of_decode (bytes : List Nat) (cfg : YfrConfig)
    (crc : List Nat → List Nat → Nat) (decoded : List Int) (st : FrameState)
    (p : YfrParsed) (h : decodeYfr1 bytes cfg crc st.expectedIndex = .ok p) :
    (decodeYfr1Step bytes cfg crc decoded st).result =
        .ok { frameIndex := p.frameIndex, payloadBytes := p.payloadLen, concealed := false } ∧
      (decodeYfr1Step bytes cfg crc decoded st).state =
        { expectedIndex := nextIndex st.expectedIndex, samples := st.samples ++ decoded } := by
  unfold decodeYfr1Step
  rw [h]
  exact And.intro rfl rfl

/-- 解码失败时结果保留原错误，且状态（输出缓冲与期待序号）逐字段保持不变。 -/
theorem decodeYfr1Step_error_preserves (bytes : List Nat) (cfg : YfrConfig)
    (crc : List Nat → List Nat → Nat) (decoded : List Int) (st : FrameState)
    (e : FrameWireError) (h : decodeYfr1 bytes cfg crc st.expectedIndex = .error e) :
    (decodeYfr1Step bytes cfg crc decoded st).result = .error e ∧
      (decodeYfr1Step bytes cfg crc decoded st).state = st := by
  unfold decodeYfr1Step
  rw [h]
  exact And.intro rfl rfl

/-- `YLA1` 解码成功时，结果元信息、追加输出与序号推进的完整刻画。 -/
theorem applyLossyResult_ok (res : Except LossyDecodeError LossyDecoded)
    (decoded : List Int) (st : FrameState) (d : LossyDecoded)
    (h : res = .ok d) :
    (applyLossyResult res decoded st).result =
        .ok { frameIndex := d.frameIndex, payloadBytes := d.payloadLen, concealed := false } ∧
      (applyLossyResult res decoded st).state =
        { expectedIndex := nextIndex st.expectedIndex, samples := st.samples ++ decoded } := by
  subst h
  exact And.intro rfl rfl

/-- `YLA1` 解码失败时（容器错误、序号错、载荷长度错），状态逐字段保持不变。 -/
theorem applyLossyResult_error_preserves (res : Except LossyDecodeError LossyDecoded)
    (decoded : List Int) (st : FrameState) (e : LossyDecodeError)
    (h : res = .error e) :
    (applyLossyResult res decoded st).result = .error e ∧
      (applyLossyResult res decoded st).state = st := by
  subst h
  exact And.intro rfl rfl

/-- 容器错误、序号错、载荷长度错都不改动输出缓冲和期待序号。 -/
theorem decodeYla1Step_error_preserves (maxWord : Nat) (cfg : WireConfig)
    (expectedFormat expectedPayloadBytes actualCrc : Nat)
    (bytes : List Nat) (decoded : List Int) (st : FrameState)
    (e : LossyDecodeError)
    (h : decodeYla1 maxWord cfg expectedFormat st.expectedIndex expectedPayloadBytes actualCrc bytes =
      .error e) :
    (decodeYla1Step maxWord cfg expectedFormat expectedPayloadBytes actualCrc bytes decoded st).result =
        .error e ∧
      (decodeYla1Step maxWord cfg expectedFormat expectedPayloadBytes actualCrc bytes decoded st).state =
        st := by
  unfold decodeYla1Step
  exact applyLossyResult_error_preserves _ decoded st e h

/-- `YLA1` 成功时追加输出并推进期待序号。 -/
theorem decodeYla1Step_ok (maxWord : Nat) (cfg : WireConfig)
    (expectedFormat expectedPayloadBytes actualCrc : Nat)
    (bytes : List Nat) (decoded : List Int) (st : FrameState) (d : LossyDecoded)
    (h : decodeYla1 maxWord cfg expectedFormat st.expectedIndex expectedPayloadBytes actualCrc bytes =
      .ok d) :
    (decodeYla1Step maxWord cfg expectedFormat expectedPayloadBytes actualCrc bytes decoded st).result =
        .ok { frameIndex := d.frameIndex, payloadBytes := d.payloadLen, concealed := false } ∧
      (decodeYla1Step maxWord cfg expectedFormat expectedPayloadBytes actualCrc bytes decoded st).state =
        { expectedIndex := nextIndex st.expectedIndex, samples := st.samples ++ decoded } := by
  unfold decodeYla1Step
  exact applyLossyResult_ok _ decoded st d h

/-- 成功结果中的帧序号等于操作前的期待序号。 -/
theorem decodeYfr1Step_ok_frame_index (bytes : List Nat) (cfg : YfrConfig)
    (crc : List Nat → List Nat → Nat) (decoded : List Int) (st : FrameState)
    (info : FrameStepInfo)
    (h : (decodeYfr1Step bytes cfg crc decoded st).result = .ok info) :
    info.frameIndex = st.expectedIndex := by
  unfold decodeYfr1Step at h
  split at h
  · simp at h
  · rename_i p hp
    simp only [Except.ok.injEq] at h
    rw [← h]
    exact decodeYfr1_ok_frame_index bytes cfg crc st.expectedIndex p hp

/-- `YLA1` 成功结果的帧序号等于操作前的期待序号。 -/
theorem decodeYla1Step_ok_frame_index (maxWord : Nat) (cfg : WireConfig)
    (expectedFormat expectedPayloadBytes actualCrc : Nat)
    (bytes : List Nat) (decoded : List Int) (st : FrameState) (info : FrameStepInfo)
    (h : (decodeYla1Step maxWord cfg expectedFormat expectedPayloadBytes actualCrc bytes decoded
      st).result = .ok info) :
    info.frameIndex = st.expectedIndex := by
  unfold decodeYla1Step at h
  cases hd : decodeYla1 maxWord cfg expectedFormat st.expectedIndex expectedPayloadBytes actualCrc
      bytes with
  | error e =>
      rw [hd] at h
      simp [applyLossyResult] at h
  | ok d =>
      rw [hd] at h
      simp only [applyLossyResult] at h
      have hinfo : info = { frameIndex := d.frameIndex, payloadBytes := d.payloadLen, concealed := false } := by
        injection h with h'
        exact h'.symm
      rw [hinfo]
      exact decodeYla1_ok_frameIndex maxWord cfg expectedFormat st.expectedIndex
        expectedPayloadBytes actualCrc bytes d hd

/-- 成功推进序号：合法状态不是最大序号时严格 `+1`，最大序号后回绕为 0。 -/
theorem decodeYfr1Step_ok_advance_cases (bytes : List Nat) (cfg : YfrConfig)
    (crc : List Nat → List Nat → Nat) (decoded : List Int) (st : FrameState)
    (p : YfrParsed) (hok : decodeYfr1 bytes cfg crc st.expectedIndex = .ok p)
    (hvalid : st.expectedIndex < 4294967296) :
    (decodeYfr1Step bytes cfg crc decoded st).state.expectedIndex =
      if st.expectedIndex = 4294967295 then 0 else st.expectedIndex + 1 := by
  rw [(decodeYfr1Step_ok_of_decode bytes cfg crc decoded st p hok).2]
  exact nextIndex_cases st.expectedIndex hvalid

/-- `YLA1` 成功推进序号：合法状态不是最大序号时严格 `+1`，最大序号后回绕为 0。 -/
theorem decodeYla1Step_ok_advance_cases (maxWord : Nat) (cfg : WireConfig)
    (expectedFormat expectedPayloadBytes actualCrc : Nat)
    (bytes : List Nat) (decoded : List Int) (st : FrameState) (d : LossyDecoded)
    (hok : decodeYla1 maxWord cfg expectedFormat st.expectedIndex expectedPayloadBytes actualCrc
      bytes = .ok d)
    (hvalid : st.expectedIndex < 4294967296) :
    (decodeYla1Step maxWord cfg expectedFormat expectedPayloadBytes actualCrc bytes decoded
      st).state.expectedIndex =
      if st.expectedIndex = 4294967295 then 0 else st.expectedIndex + 1 := by
  rw [(decodeYla1Step_ok maxWord cfg expectedFormat expectedPayloadBytes actualCrc bytes decoded
    st d hok).2]
  exact nextIndex_cases st.expectedIndex hvalid

/-- `conceal` 失败时不追加任何样本、不推进期待序号。 -/
theorem concealStep_failure_preserves (sampleCount : Nat) (st : FrameState) (code : Nat) :
    (concealStep sampleCount (some code) st).result = .error code ∧
      (concealStep sampleCount (some code) st).state = st := by
  simp [concealStep]

/-- `conceal` 成功时追加 `sampleCount` 个静音样本并推进期待序号。 -/
theorem concealStep_ok (sampleCount : Nat) (st : FrameState) :
    (concealStep sampleCount none st).result =
        .ok { frameIndex := st.expectedIndex, payloadBytes := 0, concealed := true } ∧
      (concealStep sampleCount none st).state =
        { expectedIndex := nextIndex st.expectedIndex,
          samples := st.samples ++ List.replicate sampleCount (0 : Int) } := by
  simp [concealStep]

/-- `conceal` 成功时的序号推进规则：非最大严格 `+1`，最大后回绕到 0。 -/
theorem concealStep_ok_advance_cases (sampleCount : Nat) (st : FrameState)
    (hvalid : st.expectedIndex < 4294967296) :
    (concealStep sampleCount none st).state.expectedIndex =
      if st.expectedIndex = 4294967295 then 0 else st.expectedIndex + 1 := by
  rw [(concealStep_ok sampleCount st).2]
  exact nextIndex_cases st.expectedIndex hvalid

/-- `conceal` 成功后输出长度恰增加 `sampleCount`，且前缀样本不变。 -/
theorem concealStep_ok_length_and_prefix (sampleCount : Nat) (st : FrameState) :
    (concealStep sampleCount none st).state.samples.length = st.samples.length + sampleCount ∧
      (concealStep sampleCount none st).state.samples.take st.samples.length = st.samples := by
  rw [(concealStep_ok sampleCount st).2]
  constructor
  · simp [List.length_append]
  · simp

/-- `YFR1` 状态转移保持 32 位期待序号不变量。 -/
theorem decodeYfr1Step_preserves_valid (bytes : List Nat) (cfg : YfrConfig)
    (crc : List Nat → List Nat → Nat) (decoded : List Int) (st : FrameState)
    (hvalid : st.expectedIndex < 4294967296) :
    (decodeYfr1Step bytes cfg crc decoded st).state.Valid := by
  unfold FrameState.Valid decodeYfr1Step
  split
  · exact hvalid
  · exact nextIndex_valid st.expectedIndex

/-- `YLA1` 状态转移保持 32 位期待序号不变量。 -/
theorem decodeYla1Step_preserves_valid (maxWord : Nat) (cfg : WireConfig)
    (expectedFormat expectedPayloadBytes actualCrc : Nat)
    (bytes : List Nat) (decoded : List Int) (st : FrameState)
    (hvalid : st.expectedIndex < 4294967296) :
    (decodeYla1Step maxWord cfg expectedFormat expectedPayloadBytes actualCrc bytes decoded
      st).state.Valid := by
  unfold FrameState.Valid decodeYla1Step applyLossyResult
  split
  · exact hvalid
  · exact nextIndex_valid st.expectedIndex

/-- `conceal` 成功或失败都保持 32 位期待序号不变量。 -/
theorem concealStep_preserves_valid (sampleCount : Nat) (failure : Option Nat) (st : FrameState)
    (hvalid : st.expectedIndex < 4294967296) :
    (concealStep sampleCount failure st).state.Valid := by
  unfold FrameState.Valid concealStep
  cases failure with
  | none => exact nextIndex_valid st.expectedIndex
  | some code => exact hvalid

end FrameState


section EncodeState

/-- 编码器侧的可观察状态：下一帧序号与已写输出字节。 -/
structure EncodeState where
  nextIndex : Nat
  outBytes : List Nat
deriving DecidableEq, Repr

/-- 编码器状态合法条件与解码侧一致：序号在 `[0, 2^32)`。 -/
def EncodeState.Valid (st : EncodeState) : Prop :=
  st.nextIndex < 4294967296

/-- 单步编码结果：错误码与状态（失败时状态不变）。 -/
structure EncodeStepResult (ε : Type) where
  result : Except ε FrameStepInfo
  state : EncodeState

/-- 模型化 YFR1/YLA1 适配层编码一步：
- `failure = some code`：返回错误，输出与序号保持原样；
- `failure = none`：把 `frameBytes` 追加到输出，返回帧信息并推进序号。 -/
def encodeStep (frameBytes : List Nat) (failure : Option Nat)
    (st : EncodeState) : EncodeStepResult Nat :=
  match failure with
  | some code =>
      { result := .error code
        state := st }
  | none =>
      { result := .ok
          { frameIndex := st.nextIndex
            payloadBytes := frameBytes.length
            concealed := false }
        state :=
          { nextIndex := nextIndex st.nextIndex
            outBytes := st.outBytes ++ frameBytes } }

/-- 编码失败不改输出缓冲与期待序号。 -/
theorem encodeStep_failure_preserves (frameBytes : List Nat) (code : Nat)
    (st : EncodeState) :
    (encodeStep frameBytes (some code) st).result = .error code ∧
      (encodeStep frameBytes (some code) st).state = st := by
  simp [encodeStep]

/-- 编码成功追加整帧、推进序号并报告原序号。 -/
theorem encodeStep_ok (frameBytes : List Nat) (st : EncodeState) :
    (encodeStep frameBytes none st).result =
        .ok
          { frameIndex := st.nextIndex
            payloadBytes := frameBytes.length
            concealed := false } ∧
      (encodeStep frameBytes none st).state =
        { nextIndex := nextIndex st.nextIndex
          outBytes := st.outBytes ++ frameBytes } := by
  simp [encodeStep]

/-- 编码成功时序号严格 +1，`u32::MAX` 后回绕到 0。 -/
theorem encodeStep_ok_advance_cases (frameBytes : List Nat)
    (st : EncodeState) (hst : st.Valid) :
    (encodeStep frameBytes none st).state.nextIndex =
      if st.nextIndex = 4294967295 then 0 else st.nextIndex + 1 := by
  simp only [encodeStep]
  exact nextIndex_cases st.nextIndex (show st.nextIndex < 4294967296 from hst)

/-- 编码成功后输出缓冲保留原前缀并追加全部帧字节。 -/
theorem encodeStep_ok_prefix_and_length (frameBytes : List Nat)
    (st : EncodeState) (_prefix : List Nat) :
    (encodeStep frameBytes none st).state.outBytes =
        st.outBytes ++ frameBytes ∧
      (encodeStep frameBytes none st).state.outBytes.length =
        st.outBytes.length + frameBytes.length := by
  simp [encodeStep]

/-- 编码步骤保持序号合法。 -/
theorem encodeStep_preserves_valid (frameBytes : List Nat)
    (failure : Option Nat) (st : EncodeState) (hst : st.Valid) :
    (encodeStep frameBytes failure st).state.Valid := by
  cases failure with
  | some code =>
      simp only [encodeStep]
      exact hst
  | none =>
      simp only [encodeStep]
      exact nextIndex_valid st.nextIndex

end EncodeState

end Yue
