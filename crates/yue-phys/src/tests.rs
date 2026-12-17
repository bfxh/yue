#![forbid(unsafe_code)]

use super::*;

const EVENTS: &str = concat!(
    "{\"v\":1,\"frame\":0,\"position\":[0.0,0.0,1.0],",
    "\"normal\":[0.0,0.0,-1.0],\"energy\":1.0,\"material\":\"reference\"}\n"
);

fn manifest(events: &str, extra: &str) -> String {
    let checksum = hex(&sha256(events.as_bytes()));
    format!(
        "{{\"v\":1,\"sample_rate\":48000,\"channels\":1,\"frame_count\":48000,\
         \"source\":\"phys-audio\",\"checksum\":\"{checksum}\"{extra}}}"
    )
}

#[test]
fn bundle_parses_and_renders_reference_impulse() {
    let text = manifest(EVENTS, ",\"delay_samples\":0,\"unknown\":[1,2]");
    let (m, events) = parse_bundle(&text, EVENTS).unwrap();
    assert_eq!(m.version, 1);
    assert_eq!(m.delay_samples, 0);
    assert_eq!(events.len(), 1);
    let wav = render_impulses(&m, &events).unwrap();
    assert_eq!(wav.frames(), 48_000);
    assert_eq!(wav.samples[0], 8192);
    assert!(wav.samples[1..].iter().all(|&x| x == 0));
}

#[test]
fn json_unknown_fields_and_escapes_are_handled() {
    let line = "{\"v\":1,\"frame\":3,\"position\":[-0.5,1e0,2.5],\
                \"normal\":[0,1,0],\"energy\":0.5,\"material\":\"wood\\u4e50\\n\",\
                \"ignored\":{\"a\":[true,false,null]}}";
    let events = parse_events(line, 10).unwrap();
    assert_eq!(events[0].frame, 3);
    assert_eq!(events[0].position, [-0.5, 1.0, 2.5]);
    assert_eq!(events[0].material, "wood乐\n");
    assert!(parse_json("{\"x\":\"\\uD83C\\uDFB5\"}").is_ok());
    assert_eq!(
        parse_json("{\"x\":\"\\uD83C\\uDFB5\"}"),
        Ok(Json::Object(vec![(
            "x".to_string(),
            Json::Str("🎵".to_string())
        )]))
    );
}

#[test]
fn malformed_json_and_bad_types_are_rejected() {
    assert_eq!(parse_json(""), Err(PhysError::MalformedJson));
    assert_eq!(parse_json("{\"a\":1,}"), Err(PhysError::MalformedJson));
    assert_eq!(parse_json("{\"a\":01}"), Err(PhysError::MalformedJson));
    assert_eq!(parse_json("{}{}"), Err(PhysError::MalformedJson));
    assert_eq!(
        parse_json("{\"x\":\"\\u+041\"}"),
        Err(PhysError::MalformedJson)
    );
    assert_eq!(
        parse_json("{\"x\":\"\\u-041\"}"),
        Err(PhysError::MalformedJson)
    );
    assert_eq!(
        parse_events("{\"v\":1}", 10),
        Err(PhysError::MissingField("frame"))
    );
    let dup = "{\"v\":1,\"frame\":0,\"frame\":1}";
    assert_eq!(
        parse_events(dup, 10),
        Err(PhysError::DuplicateField("frame"))
    );
    assert_eq!(
        parse_events(
            "{\"v\":1,\"frame\":1.5,\"position\":[0,0,1],\"normal\":[0,0,1],\
             \"energy\":1,\"material\":\"x\"}",
            10
        ),
        Err(PhysError::InvalidNumber("frame"))
    );
}

#[test]
fn event_field_validation_rejects_bad_cases() {
    let base = |frame: u64, normal: [f32; 3], energy: f32| {
        format!(
            "{{\"v\":1,\"frame\":{frame},\"position\":[0,0,1],\
             \"normal\":[{},{},{}],\"energy\":{energy},\"material\":\"reference\"}}",
            normal[0], normal[1], normal[2]
        )
    };
    assert_eq!(
        parse_events(&base(10, [0.0, 0.0, 1.0], 1.0), 10),
        Err(PhysError::FrameOutOfRange {
            frame: 10,
            frame_count: 10
        })
    );
    assert_eq!(
        parse_events(&base(0, [0.0, 0.0, 0.0], 1.0), 10),
        Err(PhysError::NormalNotUnit)
    );
    assert_eq!(
        parse_events(&base(0, [0.0, 0.0, 1.001], 1.0), 10),
        Err(PhysError::NormalNotUnit)
    );
    assert_eq!(
        parse_events(&base(0, [0.0, 0.0, 1.0], 1.5), 10),
        Err(PhysError::EnergyOutOfRange)
    );
    let overflow = "{\"v\":1,\"frame\":0,\"position\":[0,0,1],\
                    \"normal\":[0,0,1],\"energy\":1e999,\"material\":\"reference\"}";
    assert_eq!(
        parse_events(overflow, 10),
        Err(PhysError::NonFinite("energy"))
    );
    let unsorted = format!(
        "{}\n{}",
        base(5, [0.0, 0.0, 1.0], 1.0),
        base(2, [0.0, 0.0, 1.0], 1.0)
    );
    assert_eq!(
        parse_events(&unsorted, 10),
        Err(PhysError::NotSorted {
            prev: 5,
            current: 2
        })
    );
    let bad_v = base(0, [0.0, 0.0, 1.0], 1.0).replace("\"v\":1", "\"v\":2");
    assert_eq!(
        parse_events(&bad_v, 10),
        Err(PhysError::UnsupportedVersion(2))
    );
}

#[test]
fn manifest_checksum_and_config_are_enforced() {
    let good = manifest(EVENTS, "");
    let bad = manifest("other", "");
    assert_eq!(
        parse_bundle(&bad, EVENTS),
        Err(PhysError::ChecksumMismatch {
            expected: sha256(b"other"),
            actual: sha256(EVENTS.as_bytes())
        })
    );
    let stereo = manifest(EVENTS, "").replace("\"channels\":1", "\"channels\":2");
    assert_eq!(
        parse_manifest(&stereo),
        Err(PhysError::InvalidConfig("channels"))
    );
    let too_many =
        manifest(EVENTS, "").replace("\"frame_count\":48000", "\"frame_count\":99999999");
    assert_eq!(
        parse_manifest(&too_many),
        Err(PhysError::InvalidConfig("frame_count"))
    );
    let bad_hex = good.replace(&hex(&sha256(EVENTS.as_bytes())), "not-hex");
    assert_eq!(parse_manifest(&bad_hex), Err(PhysError::BadChecksumField));
    let non_ascii_checksum = format!("€{}", "0".repeat(61));
    assert_eq!(non_ascii_checksum.len(), 64);
    let bad_utf8_hex = good.replace(&hex(&sha256(EVENTS.as_bytes())), &non_ascii_checksum);
    assert_eq!(
        parse_manifest(&bad_utf8_hex),
        Err(PhysError::BadChecksumField)
    );
}

#[test]
fn json_nesting_depth_is_bounded_without_stack_overflow() {
    fn nested(depth: usize) -> String {
        format!("{}0{}", "[".repeat(depth), "]".repeat(depth))
    }
    let allowed = manifest(EVENTS, &format!(",\"pad\":{}", nested(MAX_JSON_DEPTH - 1)));
    assert!(parse_manifest(&allowed).is_ok());
    let rejected = manifest(EVENTS, &format!(",\"pad\":{}", nested(MAX_JSON_DEPTH)));
    assert_eq!(parse_manifest(&rejected), Err(PhysError::JsonTooDeep));
    let attack = manifest(EVENTS, &format!(",\"pad\":{}", nested(20_000)));
    assert_eq!(parse_manifest(&attack), Err(PhysError::JsonTooDeep));
    let event = format!(
        "{{\"v\":1,\"frame\":0,\"position\":[0,0,1],\"normal\":[0,1,0],\
         \"energy\":1,\"material\":\"x\",\"pad\":{}}}",
        nested(MAX_JSON_DEPTH)
    );
    assert_eq!(parse_events(&event, 10), Err(PhysError::JsonTooDeep));
    let raw = format!("{}0{}", "[".repeat(20_000), "]".repeat(20_000));
    assert_eq!(parse_json(&raw), Err(PhysError::JsonTooDeep));
}

#[test]
fn render_saturates_double_or_many_events_and_keeps_order() {
    let mut events = Vec::new();
    for _ in 0..2 {
        events.push(Impulse {
            version: 1,
            frame: 0,
            position: [0.0, 0.0, 1.0],
            normal: [0.0, 0.0, -1.0],
            energy: 1.0,
            material: "reference".to_string(),
        });
    }
    let text = manifest(EVENTS, "");
    let m = parse_manifest(&text).unwrap();
    let wav = render_impulses(&m, &events).unwrap();
    assert_eq!(wav.samples[0], 16384);
    let mut many = Vec::new();
    for _ in 0..16 {
        many.push(events[0].clone());
    }
    let wav = render_impulses(&m, &many).unwrap();
    assert_eq!(wav.samples[0], 32767);
}

#[test]
fn abi_decoder_matches_documented_64_byte_layout() {
    let mut bytes = [0u8; PHYS_ABI_BYTES];
    bytes[0..4].copy_from_slice(&1u32.to_le_bytes());
    bytes[4..8].copy_from_slice(&1u32.to_le_bytes());
    bytes[8..16].copy_from_slice(&7u64.to_le_bytes());
    for (i, value) in [0.5f32, 1.0, 2.0].iter().enumerate() {
        bytes[16 + i * 4..20 + i * 4].copy_from_slice(&value.to_le_bytes());
    }
    for (i, value) in [0.0f32, 0.0, 1.0].iter().enumerate() {
        bytes[28 + i * 4..32 + i * 4].copy_from_slice(&value.to_le_bytes());
    }
    bytes[40..44].copy_from_slice(&0.5f32.to_le_bytes());
    bytes[44..48].copy_from_slice(&42u32.to_le_bytes());
    let decoded = decode_abi_impulse_v1(&bytes, 100).unwrap();
    assert_eq!(decoded.abi_version, 1);
    assert_eq!(decoded.flags, 1);
    assert_eq!(decoded.frame, 7);
    assert_eq!(decoded.position, [0.5, 1.0, 2.0]);
    assert_eq!(decoded.normal, [0.0, 0.0, 1.0]);
    assert_eq!(decoded.energy, 0.5);
    assert_eq!(decoded.material_id, 42);

    assert_eq!(
        decode_abi_impulse_v1(&bytes[..63], 100),
        Err(PhysError::AbiLength {
            expected: 64,
            got: 63
        })
    );
    let mut bad_flags = bytes;
    bad_flags[4] = 2;
    assert_eq!(
        decode_abi_impulse_v1(&bad_flags, 100),
        Err(PhysError::AbiBadFlags(2))
    );
    let mut bad_reserved = bytes;
    bad_reserved[60] = 1;
    assert_eq!(
        decode_abi_impulse_v1(&bad_reserved, 100),
        Err(PhysError::AbiBadReserved)
    );
    assert_eq!(
        decode_abi_impulse_v1(&bytes, 7),
        Err(PhysError::FrameOutOfRange {
            frame: 7,
            frame_count: 7
        })
    );
}

#[test]
fn compare_delay_and_thresholds_work() {
    let reference = Wav {
        sample_rate: 48_000,
        channels: 1,
        samples: vec![0, 10_000, -20_000, 30_000, 0, 0],
    };
    let delayed = Wav {
        sample_rate: 48_000,
        channels: 1,
        samples: vec![0, 0, 10_000, -20_000, 30_000, 0],
    };
    let report = compare_wav(&reference, &delayed, 1, 2, CompareTolerance::default()).unwrap();
    assert_eq!(report.compared_frames, 4);
    assert_eq!(report.snr_db, None);
    assert!(report.passed);

    let different = Wav {
        sample_rate: 48_000,
        channels: 1,
        samples: vec![0, 10_001, -20_000, 30_000, 0, 0],
    };
    let report = compare_wav(&reference, &different, 0, 0, CompareTolerance::default()).unwrap();
    assert_eq!(report.max_abs_diff, 1.0);
    assert!(report.passes_relative);
    assert!(report.passed);

    let bad = Wav {
        sample_rate: 48_000,
        channels: 1,
        samples: vec![0, 10_010, -19_990, 30_000, 0, 0],
    };
    let report = compare_wav(&reference, &bad, 0, 0, CompareTolerance::default()).unwrap();
    assert!(!report.passes_relative);
    assert!(!report.passes_snr);
    assert!(!report.passed);

    // 单个大噪声样本：逐样本相对误差超限，但整段 SNR 仍高于 80 dB。
    let mut sparse = vec![0i16; 10_000];
    let mut sparse_noisy = sparse.clone();
    for (i, s) in sparse.iter_mut().enumerate() {
        *s = if i % 2 == 0 { 30000 } else { -30000 };
    }
    sparse_noisy.copy_from_slice(&sparse);
    sparse_noisy[10] = sparse[10] + 10;
    let a = Wav {
        sample_rate: 48_000,
        channels: 1,
        samples: sparse,
    };
    let b = Wav {
        sample_rate: 48_000,
        channels: 1,
        samples: sparse_noisy,
    };
    let report = compare_wav(&a, &b, 0, 0, CompareTolerance::default()).unwrap();
    assert!(!report.passes_relative);
    assert!(report.passes_snr);
    assert!(report.passed);

    let stereo = Wav {
        sample_rate: 48_000,
        channels: 2,
        samples: vec![0; 4],
    };
    assert_eq!(
        compare_wav(&a, &stereo, 0, 0, CompareTolerance::default()),
        Err(PhysError::WavFormatMismatch)
    );
}

#[test]
fn events_reject_overlong_lines_and_excess_count() {
    let long = format!(
        "{{\"v\":1,\"frame\":0,\"position\":[0,0,0],\"normal\":[0,1,0],\"energy\":0.5,\"material\":\"{}\"}}",
        "a".repeat(MAX_EVENT_LINE_BYTES)
    );
    assert_eq!(
        parse_events(&long, 10),
        Err(PhysError::EventLineTooLong {
            line: 1,
            bytes: long.len(),
            limit: MAX_EVENT_LINE_BYTES
        })
    );
    let mut many = String::new();
    for _ in 0..=MAX_EVENTS {
        many.push_str(
            "{\"v\":1,\"frame\":0,\"position\":[0,0,0],\"normal\":[0,1,0],\"energy\":0.5,\"material\":\"m\"}\n",
        );
    }
    assert_eq!(
        parse_events(&many, 10),
        Err(PhysError::TooManyEvents {
            limit: MAX_EVENTS,
            got: MAX_EVENTS + 1
        })
    );
}
