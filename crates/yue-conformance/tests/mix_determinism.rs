//! 混音一致性：顺序无关、分段一致、输出有界。

use yue_core::ONE;
use yue_mix::{mix, mix_slice, Contribution};

fn lcg(seed: &mut u64) -> u32 {
    *seed = seed.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
    (*seed >> 33) as u32
}

fn sample(seed: &mut u64) -> i32 {
    (lcg(seed) as i32) % (ONE + 1)
}

#[test]
fn order_and_slices_do_not_change_output() {
    let mut seed = 42u64;
    for case in 0..200 {
        let voices = 1 + (lcg(&mut seed) % 8) as usize;
        let len = 32 + (lcg(&mut seed) % 96) as usize;
        let mut buffers = Vec::new();
        for v in 0..voices {
            let xs: Vec<i32> = (0..len).map(|_| sample(&mut seed)).collect();
            buffers.push(xs);
            let _ = v;
        }
        let mut contribs: Vec<Contribution<'_>> = buffers
            .iter()
            .enumerate()
            .map(|(i, b)| Contribution {
                id: (i as u32) * 3 + 1,
                gain: ONE,
                samples: b,
            })
            .collect();
        let whole = mix(&contribs, len);

        // 倒序 + 乱序
        contribs.reverse();
        let reversed = mix(&contribs, len);
        assert_eq!(whole, reversed, "case {case} reversed");

        // 分段
        let mut joined = Vec::new();
        let mut at = 0;
        while at < len {
            let take = (len - at).min(7);
            joined.extend(mix_slice(&contribs, at, take));
            at += take;
        }
        assert_eq!(whole, joined, "case {case} sliced");
        assert!(whole.iter().all(|&x| (-ONE..=ONE).contains(&x)));
    }
}
