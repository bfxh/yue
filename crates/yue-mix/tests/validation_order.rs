//! `mix_into` / `mix_slice_into` 的校验顺序与失败不改写性质。
//!
//! 与 `proofs/Yue/Acc.lean` 的 `validateFrom`/`validateM`/`mixIntoModel` 模型
//! 和 `yue-mix` 单元测试互补：这里只使用公开 API 检查逐条短路顺序。

#![forbid(unsafe_code)]

use yue_core::ONE;
use yue_mix::{mix_into, mix_slice_into, Contribution, MixError, MAX_VOICES};

fn v(id: u32, gain: i32, samples: &[i32]) -> Contribution<'_> {
    Contribution { id, gain, samples }
}

#[test]
fn validation_order_is_interleaved_and_fail_fast() {
    let xs = [0i32];
    let bad = [ONE + 1];
    let marker = [0x5A5A_5A5A; 3];
    let mut out = marker;
    // 路数上限优先于任何字段错误。
    let too_many: Vec<Contribution<'_>> = (0..=MAX_VOICES as u32)
        .map(|i| v(i, ONE + 1, &bad))
        .collect();
    assert_eq!(mix_into(&too_many, &mut out), Err(MixError::TooManyVoices));
    assert_eq!(out, marker);
    // 逐条校验：第 0 条增益错误先于第 1 条 id 乱序。
    let cs = [v(1, ONE + 1, &xs), v(0, ONE, &xs)];
    assert_eq!(mix_into(&cs, &mut out), Err(MixError::GainOutOfRange));
    assert_eq!(out, marker);
    // 第 0 条样本错误先于第 1 条增益错误。
    let cs = [v(1, ONE, &bad), v(2, ONE + 1, &xs)];
    assert_eq!(mix_into(&cs, &mut out), Err(MixError::SampleOutOfRange));
    assert_eq!(out, marker);
    // 同一条内 id 检查先于 gain/sample：第 1 条 id 不大于前驱。
    let cs = [v(5, ONE, &xs), v(4, ONE + 1, &bad)];
    assert_eq!(
        mix_into(&cs, &mut out),
        Err(MixError::IdsNotStrictlyIncreasing)
    );
    assert_eq!(out, marker);
    // 分段写入使用同一校验，失败时同样不改动输出。
    let cs = [v(1, ONE + 1, &xs)];
    assert_eq!(
        mix_slice_into(&cs, 0, &mut out),
        Err(MixError::GainOutOfRange)
    );
    assert_eq!(out, marker);
}
