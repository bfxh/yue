//! 混合进制数据面：5 个三进制位 / 字节，以及 12×8×32×5 参数帧。

#![forbid(unsafe_code)]
//!
//! 参数帧把四个字段按混合进制拼成一个 14 bit 码位：
//! `code = 音级 + 12 * (八度 + 8 * (力度 + 32 * 奏法))`。
//! 合法码位是 `0..15360`，`15360..16384` 是保留区，解码时必须拒绝。

use std::fmt;

/// 一个字节里 5 个三进制位的合法状态数：`3^5 = 243`。
pub const TRIT_BYTE_STATES: u8 = 243;

/// 参数帧合法状态数：`12 * 8 * 32 * 5 = 15360`。
pub const PARAM_FRAME_STATES: u16 = 15_360;

/// 参数帧码位宽度（bit）。
pub const PARAM_FRAME_BITS: u8 = 14;

/// 混合进制打包/解包错误。
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PackError {
    /// 字段或三进制位超出值域。
    DigitOutOfRange,
    /// 码位落在保留区（`>= 243` 或 `>= 15360`）。
    ReservedCode,
}

impl fmt::Display for PackError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::DigitOutOfRange => f.write_str("mixed-radix digit out of range"),
            Self::ReservedCode => f.write_str("reserved mixed-radix code"),
        }
    }
}

impl std::error::Error for PackError {}

/// 把一个字节展开成 5 个三进制位（低位在前）。
///
/// # Errors
///
/// `byte >= 243` 落在保留区，返回 [`PackError::ReservedCode`]。
pub fn unpack_trits(byte: u8) -> Result<[u8; 5], PackError> {
    if byte >= TRIT_BYTE_STATES {
        return Err(PackError::ReservedCode);
    }
    let mut n = u16::from(byte);
    let mut out = [0u8; 5];
    for slot in &mut out {
        *slot = (n % 3) as u8;
        n /= 3;
    }
    Ok(out)
}

/// 把 5 个三进制位（低位在前）打包成一个字节。
///
/// # Errors
///
/// 任一位 `>= 3` 时返回 [`PackError::DigitOutOfRange`]。
pub fn pack_trits(trits: [u8; 5]) -> Result<u8, PackError> {
    let mut value = 0u16;
    let mut weight = 1u16;
    for t in trits {
        if t >= 3 {
            return Err(PackError::DigitOutOfRange);
        }
        value += u16::from(t) * weight;
        weight *= 3;
    }
    Ok(value as u8)
}

/// 混合进制参数帧：音级 12 × 八度 8 × 力度 32 × 奏法 5。
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ParamFrame {
    /// 音级，值域 `0..12`。
    pub pitch_class: u8,
    /// 八度，值域 `0..8`。
    pub octave: u8,
    /// 力度，值域 `0..32`。
    pub velocity: u8,
    /// 奏法，值域 `0..5`。
    pub articulation: u8,
}

impl ParamFrame {
    /// 构造并校验一帧。
    ///
    /// # Errors
    ///
    /// 任一字段超出值域时返回 [`PackError::DigitOutOfRange`]。
    pub fn new(
        pitch_class: u8,
        octave: u8,
        velocity: u8,
        articulation: u8,
    ) -> Result<Self, PackError> {
        let frame = Self {
            pitch_class,
            octave,
            velocity,
            articulation,
        };
        frame.validate()?;
        Ok(frame)
    }

    /// 校验字段值域。
    ///
    /// # Errors
    ///
    /// 任一字段超出值域时返回 [`PackError::DigitOutOfRange`]。
    pub fn validate(self) -> Result<(), PackError> {
        if self.pitch_class >= 12
            || self.octave >= 8
            || self.velocity >= 32
            || self.articulation >= 5
        {
            return Err(PackError::DigitOutOfRange);
        }
        Ok(())
    }

    /// 编成 14 bit 范围内的混合进制码位（`0..15360`）。
    ///
    /// # Errors
    ///
    /// 字段超出值域时返回 [`PackError::DigitOutOfRange`]。
    pub fn encode(self) -> Result<u16, PackError> {
        self.validate()?;
        let pitch = u16::from(self.pitch_class);
        let octave = u16::from(self.octave);
        let velocity = u16::from(self.velocity);
        let articulation = u16::from(self.articulation);
        Ok(pitch + 12 * (octave + 8 * (velocity + 32 * articulation)))
    }

    /// 从混合进制码位解码。
    ///
    /// # Errors
    ///
    /// `code >= 15360` 落在保留区，返回 [`PackError::ReservedCode`]。
    pub fn decode(code: u16) -> Result<Self, PackError> {
        if code >= PARAM_FRAME_STATES {
            return Err(PackError::ReservedCode);
        }
        Ok(Self {
            pitch_class: (code % 12) as u8,
            octave: ((code / 12) % 8) as u8,
            velocity: ((code / 96) % 32) as u8,
            articulation: (code / 3_072) as u8,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn trits_all_243_bytes_roundtrip() {
        for byte in 0..TRIT_BYTE_STATES {
            let digits = unpack_trits(byte).unwrap();
            assert!(digits.iter().all(|&d| d < 3));
            assert_eq!(pack_trits(digits), Ok(byte));
        }
    }

    #[test]
    fn trits_reject_reserved_and_bad_digit() {
        for byte in TRIT_BYTE_STATES..=u8::MAX {
            assert_eq!(unpack_trits(byte), Err(PackError::ReservedCode));
        }
        for bad in 3..=u8::MAX {
            assert_eq!(
                pack_trits([bad, 0, 0, 0, 0]),
                Err(PackError::DigitOutOfRange)
            );
        }
    }

    #[test]
    fn params_all_15360_codes_roundtrip() {
        for code in 0..PARAM_FRAME_STATES {
            let frame = ParamFrame::decode(code).unwrap();
            assert!(frame.pitch_class < 12);
            assert!(frame.octave < 8);
            assert!(frame.velocity < 32);
            assert!(frame.articulation < 5);
            assert_eq!(frame.encode(), Ok(code));
            assert!(code < (1u16 << PARAM_FRAME_BITS));
        }
    }

    #[test]
    fn params_all_frames_are_distinct() {
        let mut seen = vec![false; usize::from(PARAM_FRAME_STATES)];
        let mut count = 0usize;
        for pitch_class in 0..12 {
            for octave in 0..8 {
                for velocity in 0..32 {
                    for articulation in 0..5 {
                        let frame =
                            ParamFrame::new(pitch_class, octave, velocity, articulation).unwrap();
                        let code = frame.encode().unwrap();
                        assert_eq!(ParamFrame::decode(code), Ok(frame));
                        assert!(!seen[usize::from(code)], "duplicate code {code}");
                        seen[usize::from(code)] = true;
                        count += 1;
                    }
                }
            }
        }
        assert_eq!(count, 15_360);
        assert!(seen.into_iter().all(|hit| hit));
    }

    #[test]
    fn params_reject_reserved_codes() {
        for code in PARAM_FRAME_STATES..=u16::MAX {
            assert_eq!(ParamFrame::decode(code), Err(PackError::ReservedCode));
        }
        assert!(ParamFrame::decode(PARAM_FRAME_STATES - 1).is_ok());
    }

    #[test]
    fn params_reject_out_of_range_fields() {
        let base = ParamFrame::new(11, 7, 31, 4).unwrap();
        assert!(base.validate().is_ok());
        assert_eq!(
            ParamFrame::new(12, 0, 0, 0),
            Err(PackError::DigitOutOfRange)
        );
        assert_eq!(
            ParamFrame::new(0, 8, 0, 0),
            Err(PackError::DigitOutOfRange)
        );
        assert_eq!(
            ParamFrame::new(0, 0, 32, 0),
            Err(PackError::DigitOutOfRange)
        );
        assert_eq!(
            ParamFrame::new(0, 0, 0, 5),
            Err(PackError::DigitOutOfRange)
        );
        let invalid = ParamFrame {
            pitch_class: 12,
            ..base
        };
        assert_eq!(invalid.encode(), Err(PackError::DigitOutOfRange));
        assert_eq!(invalid.validate(), Err(PackError::DigitOutOfRange));
    }
}
