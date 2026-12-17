//! 总线混音：定点、固定顺序、饱和。
//!
//! 三条硬约定：
//! 1. 累加用 `i64`，输出前饱和回 `Q31` 范围——溢出不可能，削波显式。
//! 2. 贡献按 `id` 升序累加，**与输入顺序、线程数无关**。
//! 3. 分段渲染（`mix_slice`）拼起来必须等于整段渲染，这是并行确定性的最小判据。

#![forbid(unsafe_code)]
#![warn(missing_docs)]

use std::fmt;

use yue_core::ONE;

/// 单个总线允许的最大贡献路数：保证 `i64` 累加不溢出。
pub const MAX_VOICES: usize = 64;
/// 离线混音（`mix`/`mix_slice`/`try_mix`/`try_mix_slice`）允许的最大输出长度。
/// 16M 个 `i32` 输出（64 MiB），避免攻击者传入超大 `len` 触发容量溢出或巨额分配。
pub const MAX_MIX_SAMPLES: usize = 16_777_216;

/// `mix_into` / `mix_slice_into` 的输入校验错误。
///
/// 校验发生在写入输出缓冲区之前，出错时 `out` 保持不变。
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MixError {
    /// 贡献数超过 [`MAX_VOICES`]。
    TooManyVoices,
    /// `id` 不是严格升序（重复 id 也属于此类）。
    IdsNotStrictlyIncreasing,
    /// 增益不在 `[-ONE, ONE]`。
    GainOutOfRange,
    /// 任一样本不在 `[-ONE, ONE]`。
    SampleOutOfRange,
    /// 输出长度超过 [`MAX_MIX_SAMPLES`]。
    TooLarge {
        /// 长度上限。
        limit: usize,
        /// 请求的长度。
        got: usize,
    },
    /// 输出或累加缓冲区分配失败。
    AllocationFailed,
}

impl fmt::Display for MixError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let msg = match self {
            Self::TooManyVoices => "too many contributions (limit is 64)",
            Self::IdsNotStrictlyIncreasing => "contribution ids must be strictly increasing",
            Self::GainOutOfRange => "gain outside [-ONE, ONE]",
            Self::SampleOutOfRange => "sample outside [-ONE, ONE]",
            Self::TooLarge { .. } => "mix output length exceeds limit",
            Self::AllocationFailed => "mix allocation failed",
        };
        f.write_str(msg)
    }
}

impl std::error::Error for MixError {}

fn validate(contribs: &[Contribution<'_>]) -> Result<(), MixError> {
    if contribs.len() > MAX_VOICES {
        return Err(MixError::TooManyVoices);
    }
    let mut prev: Option<u32> = None;
    for c in contribs {
        if let Some(p) = prev {
            if c.id <= p {
                return Err(MixError::IdsNotStrictlyIncreasing);
            }
        }
        prev = Some(c.id);
        if !(-ONE..=ONE).contains(&c.gain) {
            return Err(MixError::GainOutOfRange);
        }
        if c.samples.iter().any(|&x| !(-ONE..=ONE).contains(&x)) {
            return Err(MixError::SampleOutOfRange);
        }
    }
    Ok(())
}

fn validate_unordered(contribs: &[Contribution<'_>]) -> Result<(), MixError> {
    if contribs.len() > MAX_VOICES {
        return Err(MixError::TooManyVoices);
    }
    for (i, c) in contribs.iter().enumerate() {
        if !(-ONE..=ONE).contains(&c.gain) {
            return Err(MixError::GainOutOfRange);
        }
        if c.samples.iter().any(|&x| !(-ONE..=ONE).contains(&x)) {
            return Err(MixError::SampleOutOfRange);
        }
        for prev in &contribs[..i] {
            if prev.id == c.id {
                return Err(MixError::IdsNotStrictlyIncreasing);
            }
        }
    }
    Ok(())
}

/// 一条语音对总线的贡献。
#[derive(Clone, Copy, Debug)]
pub struct Contribution<'a> {
    /// 稳定 id（决定累加顺序）。
    pub id: u32,
    /// Q31 增益。
    pub gain: i32,
    /// Q31 样本。
    pub samples: &'a [i32],
}

fn accumulate(
    contribs: &[Contribution<'_>],
    start: usize,
    len: usize,
) -> Result<Vec<i64>, MixError> {
    let mut acc = Vec::new();
    acc.try_reserve_exact(len)
        .map_err(|_| MixError::AllocationFailed)?;
    acc.resize(len, 0i64);
    let mut order: Vec<usize> = (0..contribs.len()).collect();
    order.sort_by_key(|&i| contribs[i].id);
    for idx in order {
        let c = &contribs[idx];
        let usable = c.samples.len().saturating_sub(start).min(len);
        for t in 0..usable {
            let x = i64::from(c.samples[start + t]);
            let g = i64::from(c.gain);
            acc[t] += (x * g + (1 << 29)) >> 30;
        }
    }
    Ok(acc)
}

fn saturate(acc: &[i64]) -> Result<Vec<i32>, MixError> {
    let mut out = Vec::new();
    out.try_reserve_exact(acc.len())
        .map_err(|_| MixError::AllocationFailed)?;
    for &v in acc {
        out.push(v.clamp(-i64::from(ONE), i64::from(ONE)) as i32);
    }
    Ok(out)
}

/// 可失败版本的整段混音：校验输入（路数 ≤ [`MAX_VOICES`]、id 唯一、增益与
/// 样本在 `[-ONE, ONE]`）、限制 `len ≤ MAX_MIX_SAMPLES`，分配失败返回错误。
///
/// # Errors
///
/// 输入非法、输出过长或分配失败时返回 [`MixError`]。
pub fn try_mix(contribs: &[Contribution<'_>], len: usize) -> Result<Vec<i32>, MixError> {
    if len > MAX_MIX_SAMPLES {
        return Err(MixError::TooLarge {
            limit: MAX_MIX_SAMPLES,
            got: len,
        });
    }
    validate_unordered(contribs)?;
    let acc = accumulate(contribs, 0, len)?;
    saturate(&acc)
}

/// 可失败版本的分段混音，语义同 [`mix_slice`]。
///
/// # Errors
///
/// 输入非法、输出过长或分配失败时返回 [`MixError`]。
pub fn try_mix_slice(
    contribs: &[Contribution<'_>],
    start: usize,
    len: usize,
) -> Result<Vec<i32>, MixError> {
    if len > MAX_MIX_SAMPLES {
        return Err(MixError::TooLarge {
            limit: MAX_MIX_SAMPLES,
            got: len,
        });
    }
    validate_unordered(contribs)?;
    let acc = accumulate(contribs, start, len)?;
    saturate(&acc)
}

/// 整段混音。`len` 是输出长度；样本不够的贡献按静音补齐。
///
/// 输入非法、`len > MAX_MIX_SAMPLES` 或分配失败时返回空向量而不 panic；需要
/// 区分错误时使用 [`try_mix`]。
#[must_use]
pub fn mix(contribs: &[Contribution<'_>], len: usize) -> Vec<i32> {
    try_mix(contribs, len).unwrap_or_default()
}

/// 只混 `[start, start+len)` 这一段，用于并行分段。
///
/// 错误处理同 [`mix`]；需要区分错误时使用 [`try_mix_slice`]。
#[must_use]
pub fn mix_slice(contribs: &[Contribution<'_>], start: usize, len: usize) -> Vec<i32> {
    try_mix_slice(contribs, start, len).unwrap_or_default()
}

/// 把整段混音写入调用方提供的缓冲区；零堆分配，可在音频回调里调用。
///
/// 与 [`mix`] 的数值语义相同，但要求 `contribs` 已按 `id` **严格升序**排列，
/// 且路数不超过 [`MAX_VOICES`]、增益与样本都在 `[-ONE, ONE]` 内；校验失败时
/// 返回 [`MixError`] 且不改动 `out`。
///
/// # Errors
///
/// 输入不满足上述契约时返回对应的 [`MixError`]。
pub fn mix_into(contribs: &[Contribution<'_>], out: &mut [i32]) -> Result<(), MixError> {
    validate(contribs)?;
    for (t, slot) in out.iter_mut().enumerate() {
        let mut acc: i64 = 0;
        for c in contribs {
            if let Some(&x) = c.samples.get(t) {
                acc += (i64::from(x) * i64::from(c.gain) + (1 << 29)) >> 30;
            }
        }
        *slot = acc.clamp(-i64::from(ONE), i64::from(ONE)) as i32;
    }
    Ok(())
}

/// 把 `[start, start + out.len())` 分段混音写入 `out`；零堆分配。
///
/// 数值语义与 [`mix_slice`] 相同，输入契约与错误语义同 [`mix_into`]。
///
/// # Errors
///
/// 输入不满足 [`mix_into`] 描述的契约时返回对应的 [`MixError`]。
pub fn mix_slice_into(
    contribs: &[Contribution<'_>],
    start: usize,
    out: &mut [i32],
) -> Result<(), MixError> {
    validate(contribs)?;
    for (t, slot) in out.iter_mut().enumerate() {
        let mut acc: i64 = 0;
        if let Some(pos) = start.checked_add(t) {
            for c in contribs {
                if let Some(&x) = c.samples.get(pos) {
                    acc += (i64::from(x) * i64::from(c.gain) + (1 << 29)) >> 30;
                }
            }
        }
        *slot = acc.clamp(-i64::from(ONE), i64::from(ONE)) as i32;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn v(id: u32, gain: i32, xs: &[i32]) -> Contribution<'_> {
        Contribution {
            id,
            gain,
            samples: xs,
        }
    }

    #[test]
    fn single_unity_gain_is_identity() {
        let xs = [0, ONE / 2, -ONE / 2, ONE, -ONE];
        let out = mix(&[v(1, ONE, &xs)], xs.len());
        assert_eq!(out, xs.to_vec());
    }

    #[test]
    fn mix_order_does_not_matter() {
        let a = [ONE / 3, -ONE / 4, 100];
        let b = [-ONE / 5, ONE / 6, -200];
        let c = [ONE / 7, 0, 300];
        let out1 = mix(
            &[v(3, ONE / 2, &c), v(1, ONE / 2, &a), v(2, ONE / 2, &b)],
            3,
        );
        let out2 = mix(
            &[v(1, ONE / 2, &a), v(2, ONE / 2, &b), v(3, ONE / 2, &c)],
            3,
        );
        assert_eq!(out1, out2);
    }

    #[test]
    fn clip_is_explicit_and_bounded() {
        let loud = [ONE, ONE, -ONE, -ONE];
        let out = mix(&[v(1, ONE, &loud), v(2, ONE, &loud), v(3, ONE, &loud)], 4);
        assert!(out.iter().all(|&x| (-ONE..=ONE).contains(&x)));
        assert_eq!(out[0], ONE);
        assert_eq!(out[2], -ONE);
    }

    #[test]
    fn sorted_order_is_numeric_not_insertion() {
        let xs = [ONE / 2, ONE / 2];
        let out = mix(&[v(9, ONE, &xs), v(2, ONE, &xs)], 2);
        assert_eq!(out, vec![ONE, ONE]);
    }

    #[test]
    fn slice_concat_equals_whole() {
        let xs: Vec<i32> = (0..64).map(|i| (i * 1000) - 32000).collect();
        let ys: Vec<i32> = (0..64).map(|i| 64000 - (i * 500)).collect();
        let cs = [v(1, ONE / 2, &xs), v(2, ONE / 2, &ys)];
        let whole = mix(&cs, 64);
        let mut joined = Vec::new();
        joined.extend(mix_slice(&cs, 0, 16));
        joined.extend(mix_slice(&cs, 16, 16));
        joined.extend(mix_slice(&cs, 32, 16));
        joined.extend(mix_slice(&cs, 48, 16));
        assert_eq!(joined, whole);
    }

    #[test]
    fn into_matches_mix_for_sorted_inputs() {
        let mut state: u32 = 0x1234_5678;
        let mut next = || {
            state ^= state << 13;
            state ^= state >> 17;
            state ^= state << 5;
            state
        };
        for _ in 0..200 {
            let voices = (next() % 8) as usize;
            let mut ids: Vec<u32> = (0..voices).map(|i| i as u32 * 3 + 1).collect();
            ids.sort_unstable();
            let buffers: Vec<Vec<i32>> = ids
                .iter()
                .map(|_| {
                    let n = (next() % 40) as usize;
                    (0..n)
                        .map(|_| (next() % (2 * ONE as u32 + 1)) as i32 - ONE)
                        .collect()
                })
                .collect();
            let gains: Vec<i32> = ids
                .iter()
                .map(|_| (next() % (2 * ONE as u32 + 1)) as i32 - ONE)
                .collect();
            let len = (next() % 48) as usize;
            let contribs: Vec<Contribution<'_>> = ids
                .iter()
                .enumerate()
                .map(|(i, &id)| Contribution {
                    id,
                    gain: gains[i],
                    samples: &buffers[i],
                })
                .collect();
            let expect = mix(&contribs, len);
            let mut got = vec![i32::MIN; len];
            assert_eq!(mix_into(&contribs, &mut got), Ok(()));
            assert_eq!(got, expect);
        }
    }

    #[test]
    fn into_accepts_empty_and_longer_out_is_silence() {
        let mut out = [7; 3];
        assert_eq!(mix_into(&[], &mut out), Ok(()));
        assert_eq!(out, [0, 0, 0]);
        let xs = [ONE / 2];
        let cs = [v(1, ONE, &xs)];
        let mut out = [9; 3];
        assert_eq!(mix_into(&cs, &mut out), Ok(()));
        assert_eq!(out, [ONE / 2, 0, 0]);
    }

    #[test]
    fn into_rejects_unsorted_and_duplicate_ids_without_writing() {
        let xs = [ONE];
        let cs = [v(2, ONE, &xs), v(1, ONE, &xs)];
        let mut out = [123; 4];
        assert_eq!(
            mix_into(&cs, &mut out),
            Err(MixError::IdsNotStrictlyIncreasing)
        );
        assert_eq!(out, [123; 4]);
        let cs = [v(1, ONE, &xs), v(1, ONE, &xs)];
        assert_eq!(
            mix_into(&cs, &mut out),
            Err(MixError::IdsNotStrictlyIncreasing)
        );
        assert_eq!(out, [123; 4]);
    }

    #[test]
    fn into_rejects_out_of_range_gain_and_sample() {
        let xs = [ONE];
        let mut out = [5; 1];
        assert_eq!(
            mix_into(&[v(1, ONE + 1, &xs)], &mut out),
            Err(MixError::GainOutOfRange)
        );
        assert_eq!(
            mix_into(&[v(1, -ONE - 1, &xs)], &mut out),
            Err(MixError::GainOutOfRange)
        );
        let bad = [-ONE - 1];
        assert_eq!(
            mix_into(&[v(1, ONE, &bad)], &mut out),
            Err(MixError::SampleOutOfRange)
        );
        let bad = [ONE + 1];
        assert_eq!(
            mix_into(&[v(1, ONE, &bad)], &mut out),
            Err(MixError::SampleOutOfRange)
        );
        assert_eq!(out, [5]);
        // 边界值本身必须被接受。
        let edge = [-ONE, ONE];
        let mut out = [0; 2];
        assert_eq!(mix_into(&[v(1, ONE, &edge)], &mut out), Ok(()));
        assert_eq!(out, edge);
    }

    #[test]
    fn into_rejects_more_than_max_voices() {
        let xs = [0i32];
        let cs: Vec<Contribution<'_>> = (0..=MAX_VOICES as u32).map(|i| v(i, ONE, &xs)).collect();
        let mut out = [7; 1];
        assert_eq!(mix_into(&cs, &mut out), Err(MixError::TooManyVoices));
        assert_eq!(out, [7]);
        let cs: Vec<Contribution<'_>> = (0..MAX_VOICES as u32).map(|i| v(i, ONE, &xs)).collect();
        assert_eq!(mix_into(&cs, &mut out), Ok(()));
        assert_eq!(out, [0]);
    }

    #[test]
    fn into_sixty_four_full_scale_voices_saturate_without_overflow() {
        let xs = [ONE, -ONE];
        let cs: Vec<Contribution<'_>> = (0..MAX_VOICES as u32).map(|i| v(i, ONE, &xs)).collect();
        let mut out = [0; 2];
        assert_eq!(mix_into(&cs, &mut out), Ok(()));
        assert_eq!(out, [ONE, -ONE]);
    }

    #[test]
    fn slice_into_matches_mix_slice_and_whole() {
        let xs: Vec<i32> = (0..64).map(|i| (i * 1000) - 32000).collect();
        let ys: Vec<i32> = (0..64).map(|i| 64000 - (i * 500)).collect();
        let cs = [v(1, ONE / 2, &xs), v(2, ONE / 2, &ys)];
        let whole = mix(&cs, 64);
        let mut joined = Vec::new();
        for chunk in 0..4 {
            let start = chunk * 16;
            let mut part = [0; 16];
            assert_eq!(mix_slice_into(&cs, start, &mut part), Ok(()));
            assert_eq!(part.to_vec(), mix_slice(&cs, start, 16));
            joined.extend_from_slice(&part);
        }
        assert_eq!(joined, whole);
        // start 溢出时按静音处理，不 panic。
        let mut out = [1; 2];
        assert_eq!(mix_slice_into(&cs, usize::MAX, &mut out), Ok(()));
        assert_eq!(out, [0, 0]);
    }

    #[test]
    fn gain_terms_and_accumulator_fit_i64_at_max_voices() {
        let mut state: u32 = 0x9E37_79B9;
        let mut next = || {
            state ^= state << 13;
            state ^= state >> 17;
            state ^= state << 5;
            state
        };
        let span = 2 * ONE as u32 + 1;
        for _ in 0..500 {
            let x = (next() % span) as i32 - ONE;
            let g = (next() % span) as i32 - ONE;
            let raw = i64::from(x) * i64::from(g) + (1 << 29);
            let term = raw >> 30;
            assert!((-i64::from(ONE)..=i64::from(ONE)).contains(&term));
            assert_eq!(term, raw.div_euclid(1 << 30));
        }
        // 64 路满幅同号：累加器为 64 * ONE = 2^36，远小于 i64 上限，出口饱和到 ONE。
        let xs = [ONE];
        let cs: Vec<Contribution<'_>> = (0..MAX_VOICES as u32).map(|i| v(i, ONE, &xs)).collect();
        let mut out = [0];
        assert_eq!(mix_into(&cs, &mut out), Ok(()));
        assert_eq!(out, [ONE]);
        let worst = MAX_VOICES as i64 * i64::from(ONE);
        assert_eq!(worst, 1i64 << 36);
        assert!(worst < i64::MAX / 2);
        assert!(-worst > i64::MIN / 2);
    }

    #[test]
    fn short_contribution_is_padded_with_silence() {
        let out = mix(&[v(1, ONE, &[ONE])], 4);
        assert_eq!(out, vec![ONE, 0, 0, 0]);
    }

    #[test]
    fn try_mix_bounds_length_and_rejects_invalid_inputs() {
        assert_eq!(
            try_mix(&[], MAX_MIX_SAMPLES + 1),
            Err(MixError::TooLarge {
                limit: MAX_MIX_SAMPLES,
                got: MAX_MIX_SAMPLES + 1
            })
        );
        assert!(mix(&[], usize::MAX).is_empty());
        assert!(mix_slice(&[], 0, usize::MAX).is_empty());
        let xs = [ONE];
        assert_eq!(
            try_mix(&[v(1, ONE + 1, &xs)], 1),
            Err(MixError::GainOutOfRange)
        );
        assert_eq!(
            try_mix(&[v(1, ONE, &[ONE + 1])], 1),
            Err(MixError::SampleOutOfRange)
        );
        assert_eq!(
            try_mix(&[v(1, ONE, &xs), v(1, ONE, &xs)], 1),
            Err(MixError::IdsNotStrictlyIncreasing)
        );
        assert!(mix(&[v(1, ONE + 1, &xs)], 1).is_empty());
    }
}
