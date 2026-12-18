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

#[test]
fn manifest_signature_parse_and_verify_regression() {
    use yue_bank::{Cue, Manifest, ManifestSignature, SignatureError};
    let manifest = Manifest {
        cues: vec![Cue {
            name: "ui/click".into(),
            hash: sha256(b"click"),
            bytes: 42,
        }],
    };
    let sig = ManifestSignature::sign("release-2026", b"secret-key", &manifest).unwrap();
    let text = sig.to_text();
    let parsed = ManifestSignature::parse(&text).unwrap();
    assert_eq!(parsed, sig);
    assert!(parsed.verify(b"secret-key", &manifest));
    assert!(!parsed.verify(b"wrong-key", &manifest));
    let mut other = manifest.clone();
    other.cues.push(Cue {
        name: "ui/hover".into(),
        hash: sha256(b"hover"),
        bytes: 7,
    });
    assert!(!parsed.verify(b"secret-key", &other));

    // 畸形文本与篡改字段均拒绝，且不 panic。
    for bad in [
        "",
        "yue-manifest-signature-v1\n",
        "yue-manifest-signature-v1\nkey-id release-2026\n",
        "yue-manifest-signature-v1\nkey-id release-2026\ntag 00\n",
        "yue-manifest-signature-v1\nkey-id \ntag 0000000000000000000000000000000000000000000000000000000000000000\n",
        "yue-manifest-signature-v1\nkey-id bad id\ntag 0000000000000000000000000000000000000000000000000000000000000000\n",
        "yue-manifest-signature-v1\nkey-id release-2026\ntag 00\n" ,
        "yue-manifest-signature-v1\nkey-id release-2026\ntag 0000000000000000000000000000000000000000000000000000000000000000\nextra\n",
    ] {
        assert!(ManifestSignature::parse(bad).is_err(), "accepted: {bad:?}");
    }
    assert_eq!(
        ManifestSignature::sign("id", b"", &manifest),
        Err(SignatureError::EmptyKey)
    );
    assert_eq!(
        ManifestSignature::sign("bad id", b"k", &manifest),
        Err(SignatureError::BadKeyId)
    );
}
