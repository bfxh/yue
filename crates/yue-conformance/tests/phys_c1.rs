//! PHYS-AUDIO C1 离线桥与 golden 向量对拍：同一组 C0 JSONL 经 `yue-phys`
//! 渲染，验证 golden 约束、独立参考渲染与 WAV 对拍判据。

#![forbid(unsafe_code)]

use std::fs;
use std::path::PathBuf;

use yue_codec::Wav;
use yue_phys::{
    compare_wav, parse_bundle, render_impulses, CompareTolerance, Impulse, PhysError, PhysManifest,
};

fn golden_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests")
        .join("golden")
        .join("phys")
}

fn load_golden(case: &str) -> (PhysManifest, Vec<Impulse>) {
    let dir = golden_dir().join(case);
    let manifest = fs::read_to_string(dir.join("manifest.json")).unwrap();
    let events = fs::read_to_string(dir.join("events.jsonl")).unwrap();
    parse_bundle(&manifest, &events).unwrap()
}

fn render_golden(case: &str) -> Wav {
    let (manifest, events) = load_golden(case);
    render_impulses(&manifest, &events).unwrap()
}

/// 独立参考实现：直接按 `round(energy * 0.25 * 32768)` 生成单样本脉冲，
/// 同帧按 `i32` 累加并钳到 i16 范围。它不调用 `yue_phys::render_impulses`。
fn independent_reference(manifest: &PhysManifest, events: &[Impulse]) -> Vec<i16> {
    let mut acc = vec![0i32; manifest.frame_count as usize];
    for event in events {
        let amplitude = (f64::from(event.energy) * 0.25 * 32768.0).round() as i32;
        let slot = &mut acc[event.frame as usize];
        *slot = slot.saturating_add(amplitude);
    }
    acc.into_iter()
        .map(|v| v.clamp(-32768, 32767) as i16)
        .collect()
}

#[test]
fn c1_golden_vectors_match_independent_reference() {
    for case in ["unit_origin", "delayed", "double", "silent"] {
        let (manifest, events) = load_golden(case);
        let wav = render_impulses(&manifest, &events).unwrap();
        assert_eq!(wav.sample_rate, 48_000, "{case}");
        assert_eq!(wav.channels, 1, "{case}");
        assert_eq!(wav.frames(), 48_000, "{case}");
        assert_eq!(
            wav.samples,
            independent_reference(&manifest, &events),
            "reference renderer mismatch: {case}"
        );
    }
}

#[test]
fn golden_constraints_hold_sample_for_sample() {
    let unit = render_golden("unit_origin");
    assert_eq!(unit.samples[0], 8192);
    assert!(unit.samples[1..].iter().all(|&s| s == 0));

    let delayed = render_golden("delayed");
    assert!(delayed.samples[..480].iter().all(|&s| s == 0));
    assert_eq!(delayed.samples[480], 8192);
    assert_eq!(&delayed.samples[480..], &unit.samples[..48_000 - 480]);

    let double = render_golden("double");
    assert_eq!(double.samples[0], 16_384);
    assert_eq!(double.samples[0], unit.samples[0] * 2);
    assert!(double.samples[1..].iter().all(|&s| s == 0));

    let silent = render_golden("silent");
    assert!(silent.samples.iter().all(|&s| s == 0));
}

#[test]
fn golden_bad_normal_is_rejected_before_rendering() {
    let dir = golden_dir().join("bad_normal");
    let manifest = fs::read_to_string(dir.join("manifest.json")).unwrap();
    let events = fs::read_to_string(dir.join("events.jsonl")).unwrap();
    assert_eq!(
        parse_bundle(&manifest, &events),
        Err(PhysError::NormalNotUnit)
    );
}

#[test]
fn c1_compare_handles_identity_delay_and_corruption() {
    let unit = render_golden("unit_origin");
    let delayed = render_golden("delayed");

    let report = compare_wav(&unit, &unit, 0, 0, CompareTolerance::default()).unwrap();
    assert_eq!(report.compared_frames, 48_000);
    assert_eq!(report.max_abs_diff, 0.0);
    assert_eq!(report.snr_db, None);
    assert!(report.passes_relative && report.passes_snr && report.passed);

    let report = compare_wav(&unit, &delayed, 0, 480, CompareTolerance::default()).unwrap();
    assert_eq!(report.compared_frames, 48_000 - 480);
    assert_eq!(report.a_tail_frames, 480);
    assert_eq!(report.b_tail_frames, 0);
    assert_eq!(report.max_abs_diff, 0.0);
    assert!(report.passed);

    let mut corrupt = unit.clone();
    corrupt.samples[0] += 100;
    let report = compare_wav(&unit, &corrupt, 0, 0, CompareTolerance::default()).unwrap();
    assert_eq!(report.max_abs_diff, 100.0);
    assert!(!report.passes_relative);
    assert!(!report.passes_snr);
    assert!(!report.passed);
}
