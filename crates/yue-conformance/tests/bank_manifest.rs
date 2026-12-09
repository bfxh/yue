//! 资产库一致性：manifest 往返、哈希身份、去重统计。

use yue_bank::{sha256, Cue, Manifest};

fn lcg(seed: &mut u64) -> u32 {
    *seed = seed.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
    (*seed >> 33) as u32
}

#[test]
fn manifest_text_roundtrip_for_random_banks() {
    let mut seed = 21u64;
    for case in 0..100 {
        let n = 1 + (lcg(&mut seed) % 20) as usize;
        let cues: Vec<Cue> = (0..n)
            .map(|i| Cue {
                name: format!("cue/{case}/{i}"),
                hash: sha256(format!("{case}-{i}").as_bytes()),
                bytes: u64::from(lcg(&mut seed)),
            })
            .collect();
        let m = Manifest { cues };
        let text = m.to_text();
        assert_eq!(Manifest::parse(&text).unwrap(), m, "case {case}");
    }
}

#[test]
fn identical_content_has_one_identity() {
    let mut seen = std::collections::HashSet::new();
    for _ in 0..100 {
        seen.insert(sha256(b"same blob"));
    }
    assert_eq!(seen.len(), 1);
}

#[test]
fn dedup_ratio_matches_formula() {
    let mut seed = 31u64;
    for _ in 0..50 {
        let n = 1 + (lcg(&mut seed) % 20) as usize;
        let cues: Vec<Cue> = (0..n)
            .map(|i| Cue {
                name: format!("c{i}"),
                hash: sha256(&[((lcg(&mut seed) % 4) as u8)]),
                bytes: 1,
            })
            .collect();
        let m = Manifest { cues };
        let uniq = m.unique_hashes();
        assert!(uniq <= m.cues.len());
        let expected = 1.0 - uniq as f64 / m.cues.len() as f64;
        assert!((m.dedup_ratio() - expected).abs() < 1e-12);
    }
}
