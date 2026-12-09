//! 总线混音：定点、固定顺序、饱和。
//!
//! 三条硬约定：
//! 1. 累加用 `i64`，输出前饱和回 `Q31` 范围——溢出不可能，削波显式。
//! 2. 贡献按 `id` 升序累加，**与输入顺序、线程数无关**。
//! 3. 分段渲染（`mix_slice`）拼起来必须等于整段渲染，这是并行确定性的最小判据。

#![forbid(unsafe_code)]
#![warn(missing_docs)]

use yue_core::ONE;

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

fn accumulate(contribs: &[Contribution<'_>], start: usize, len: usize) -> Vec<i64> {
    let mut acc = vec![0i64; len];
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
    acc
}

fn saturate(acc: &[i64]) -> Vec<i32> {
    acc.iter()
        .map(|&v| v.clamp(-i64::from(ONE), i64::from(ONE)) as i32)
        .collect()
}

/// 整段混音。`len` 是输出长度；样本不够的贡献按静音补齐。
#[must_use]
pub fn mix(contribs: &[Contribution<'_>], len: usize) -> Vec<i32> {
    saturate(&accumulate(contribs, 0, len))
}

/// 只混 `[start, start+len)` 这一段，用于并行分段。
#[must_use]
pub fn mix_slice(contribs: &[Contribution<'_>], start: usize, len: usize) -> Vec<i32> {
    saturate(&accumulate(contribs, start, len))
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
    fn short_contribution_is_padded_with_silence() {
        let out = mix(&[v(1, ONE, &[ONE])], 4);
        assert_eq!(out, vec![ONE, 0, 0, 0]);
    }
}
