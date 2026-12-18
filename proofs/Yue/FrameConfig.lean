import Yue.Basic

/-!
`FrameConfig::validate` 的整数边界模型。

Rust `yue_codec::frame::FrameConfig::validate` 接受：
采样率 `1..=192000`、声道数 `1..=2`、每声道样本数 `1..=5760`。
模型进一步证明合法配置下的总样本数与 PCM16 载荷字节数上界，保证 `payload_bytes`
不会溢出 `u32`。
-/

namespace Yue

section FrameConfig

/-- 与 Rust `MAX_SAMPLE_RATE` 一致。 -/
def maxFrameSampleRate : Nat := 192000

/-- 与 Rust `MAX_FRAME_SAMPLES` 一致。 -/
def maxSamplesPerChannel : Nat := 5760

/-- 参考容器 PcmFrame 支持的最大声道数。 -/
def maxFrameChannels : Nat := 2

/-- 最大合法配置的一帧总样本数。 -/
def maxSampleCount : Nat := 11520

/-- 最大合法配置的 PCM16 载荷字节数。 -/
def maxPcmPayloadBytes : Nat := 23040

/-- 配置边界模型。 -/
structure FrameConfigModel where
  sampleRate : Nat
  channels : Nat
  samplesPerChannel : Nat
deriving DecidableEq, Repr

/-- 对应 `FrameConfig::validate` 的合法性条件。 -/
def FrameConfigModel.Valid (cfg : FrameConfigModel) : Prop :=
  1 ≤ cfg.sampleRate ∧ cfg.sampleRate ≤ maxFrameSampleRate ∧
    1 ≤ cfg.channels ∧ cfg.channels ≤ maxFrameChannels ∧
    1 ≤ cfg.samplesPerChannel ∧ cfg.samplesPerChannel ≤ maxSamplesPerChannel

/-- 一帧交错样本总数。 -/
def FrameConfigModel.sampleCount (cfg : FrameConfigModel) : Nat :=
  cfg.channels * cfg.samplesPerChannel

/-- 一帧 PCM16 载荷字节数。 -/
def FrameConfigModel.payloadBytes (cfg : FrameConfigModel) : Nat :=
  cfg.sampleCount * 2

/-- 合法配置的采样率在 `1..=192000`。 -/
theorem valid_rate_bounds (cfg : FrameConfigModel) (h : cfg.Valid) :
    1 ≤ cfg.sampleRate ∧ cfg.sampleRate ≤ maxFrameSampleRate := by
  rcases h with ⟨hr0, hr1, _, _, _, _⟩
  exact ⟨hr0, hr1⟩

/-- 合法配置声道数只能是 1 或 2。 -/
theorem valid_channels_cases (cfg : FrameConfigModel) (h : cfg.Valid) :
    cfg.channels = 1 ∨ cfg.channels = 2 := by
  rcases h with ⟨_, _, hc0, hc1, _, _⟩
  unfold maxFrameChannels at hc1
  omega

/-- 合法配置每声道样本数在 `1..=5760`。 -/
theorem valid_samples_bounds (cfg : FrameConfigModel) (h : cfg.Valid) :
    1 ≤ cfg.samplesPerChannel ∧ cfg.samplesPerChannel ≤ maxSamplesPerChannel := by
  rcases h with ⟨_, _, _, _, hs0, hs1⟩
  exact ⟨hs0, hs1⟩

/-- 合法配置一帧总样本数为正。 -/
theorem valid_sample_count_pos (cfg : FrameConfigModel) (h : cfg.Valid) :
    0 < cfg.sampleCount := by
  unfold FrameConfigModel.sampleCount
  have hc := (valid_samples_bounds cfg h).1
  have hch := valid_channels_cases cfg h
  rcases hch with hch | hch <;> rw [hch] <;> omega

/-- 合法配置一帧总样本数不超过 11520。 -/
theorem valid_sample_count_le (cfg : FrameConfigModel) (h : cfg.Valid) :
    cfg.sampleCount ≤ maxSampleCount := by
  unfold FrameConfigModel.sampleCount
  have hs := (valid_samples_bounds cfg h).2
  rcases valid_channels_cases cfg h with hch | hch
  · rw [hch]
    have hs' : cfg.samplesPerChannel ≤ 5760 := by
      simpa [maxSamplesPerChannel] using hs
    simp [maxSampleCount]
    omega
  · rw [hch]
    have hs' : cfg.samplesPerChannel ≤ 5760 := by
      simpa [maxSamplesPerChannel] using hs
    have hmul : 2 * cfg.samplesPerChannel ≤ 2 * 5760 :=
      Nat.mul_le_mul_left 2 hs'
    have htarget : 2 * cfg.samplesPerChannel ≤ 11520 := by simpa using hmul
    simpa [maxSampleCount] using htarget

/-- 合法配置 PCM16 载荷字节数为正。 -/
theorem valid_payload_bytes_pos (cfg : FrameConfigModel) (h : cfg.Valid) :
    0 < cfg.payloadBytes := by
  unfold FrameConfigModel.payloadBytes
  exact Nat.mul_pos (valid_sample_count_pos cfg h) (by decide)

/-- 合法配置 PCM16 载荷字节数不超过 23040。 -/
theorem valid_payload_bytes_le (cfg : FrameConfigModel) (h : cfg.Valid) :
    cfg.payloadBytes ≤ maxPcmPayloadBytes := by
  unfold FrameConfigModel.payloadBytes
  have hle := valid_sample_count_le cfg h
  have hmul : cfg.sampleCount * 2 ≤ maxSampleCount * 2 := Nat.mul_le_mul_right 2 hle
  simpa [maxPcmPayloadBytes, maxSampleCount] using hmul

/-- 合法配置载荷字节数严格小于 `u32::MAX`，`u32` 转换不会失败。 -/
theorem valid_payload_bytes_lt_u32 (cfg : FrameConfigModel) (h : cfg.Valid) :
    cfg.payloadBytes < 4294967296 :=
  Nat.lt_of_le_of_lt (valid_payload_bytes_le cfg h) (by decide)

/-- 最大合法配置通过校验，总样本 11520、载荷 23040 字节。 -/
theorem max_config_valid :
    FrameConfigModel.Valid
        { sampleRate := maxFrameSampleRate
          channels := maxFrameChannels
          samplesPerChannel := maxSamplesPerChannel } ∧
      FrameConfigModel.sampleCount
          { sampleRate := maxFrameSampleRate
            channels := maxFrameChannels
            samplesPerChannel := maxSamplesPerChannel } = maxSampleCount ∧
      FrameConfigModel.payloadBytes
          { sampleRate := maxFrameSampleRate
            channels := maxFrameChannels
            samplesPerChannel := maxSamplesPerChannel } = maxPcmPayloadBytes := by
  unfold FrameConfigModel.Valid FrameConfigModel.sampleCount FrameConfigModel.payloadBytes
  decide

/-- 采样率为 0 被拒绝。 -/
theorem zero_rate_rejected :
    ¬ (FrameConfigModel.mk 0 1 1).Valid := by
  unfold FrameConfigModel.Valid
  decide

/-- 采样率 192001 被拒绝。 -/
theorem over_rate_rejected :
    ¬ (FrameConfigModel.mk 192001 1 1).Valid := by
  unfold FrameConfigModel.Valid
  decide

/-- 声道数 0 被拒绝。 -/
theorem zero_channels_rejected :
    ¬ (FrameConfigModel.mk 48000 0 1).Valid := by
  unfold FrameConfigModel.Valid
  decide

/-- 声道数 3 被拒绝。 -/
theorem three_channels_rejected :
    ¬ (FrameConfigModel.mk 48000 3 1).Valid := by
  unfold FrameConfigModel.Valid
  decide

/-- 每声道样本数 0 被拒绝。 -/
theorem zero_samples_rejected :
    ¬ (FrameConfigModel.mk 48000 1 0).Valid := by
  unfold FrameConfigModel.Valid
  decide

/-- 每声道样本数 5761 被拒绝。 -/
theorem over_samples_rejected :
    ¬ (FrameConfigModel.mk 48000 1 5761).Valid := by
  unfold FrameConfigModel.Valid
  decide

end FrameConfig

end Yue
