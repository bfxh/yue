//! C1 64 字节结构体字节偏移与拒绝分支的性质测试（对应 Lean `Yue.Wire` 的
//! `abiV1Widths` / `fieldOffsets` 模型与 `decode_abi_impulse_v1` 的校验顺序）。

#![forbid(unsafe_code)]

use yue_phys::{
    decode_abi_impulse_v1, AbiImpulseV1, PhysError, ABI_FIELD_WIDTHS, ABI_OFFSET_ENERGY,
    ABI_OFFSET_FLAGS, ABI_OFFSET_FRAME, ABI_OFFSET_MATERIAL_ID, ABI_OFFSET_NORMAL,
    ABI_OFFSET_POSITION, ABI_OFFSET_RESERVED0, ABI_OFFSET_RESERVED1, ABI_OFFSET_VERSION,
    PHYS_ABI_BYTES, PHYS_ABI_VERSION,
};

fn valid_abi() -> [u8; PHYS_ABI_BYTES] {
    let mut bytes = [0u8; PHYS_ABI_BYTES];
    bytes[ABI_OFFSET_VERSION..ABI_OFFSET_VERSION + 4]
        .copy_from_slice(&PHYS_ABI_VERSION.to_le_bytes());
    bytes[ABI_OFFSET_FLAGS..ABI_OFFSET_FLAGS + 4].copy_from_slice(&1u32.to_le_bytes());
    bytes[ABI_OFFSET_FRAME..ABI_OFFSET_FRAME + 8].copy_from_slice(&7u64.to_le_bytes());
    for (i, v) in [0.5f32, 1.0, 2.0].iter().enumerate() {
        let off = ABI_OFFSET_POSITION + i * 4;
        bytes[off..off + 4].copy_from_slice(&v.to_le_bytes());
    }
    for (i, v) in [0.0f32, 0.0, 1.0].iter().enumerate() {
        let off = ABI_OFFSET_NORMAL + i * 4;
        bytes[off..off + 4].copy_from_slice(&v.to_le_bytes());
    }
    bytes[ABI_OFFSET_ENERGY..ABI_OFFSET_ENERGY + 4].copy_from_slice(&0.5f32.to_le_bytes());
    bytes[ABI_OFFSET_MATERIAL_ID..ABI_OFFSET_MATERIAL_ID + 4].copy_from_slice(&42u32.to_le_bytes());
    bytes
}

#[test]
fn c1_abi_offsets_match_lean_field_offsets() {
    // Lean `Yue.Wire.abiV1_offsets_eq`：
    // `fieldOffsets abiV1Widths = [0, 4, 8, 16, 28, 40, 44, 48, 52, 64]`。
    let lean_offsets = [0usize, 4, 8, 16, 28, 40, 44, 48, 52, 64];
    let mut running = 0usize;
    for (i, &w) in ABI_FIELD_WIDTHS.iter().enumerate() {
        assert_eq!(running, lean_offsets[i], "offset of field {i}");
        running += w;
    }
    assert_eq!(running, PHYS_ABI_BYTES);
    assert_eq!(lean_offsets[9], PHYS_ABI_BYTES);
    assert_eq!(ABI_FIELD_WIDTHS.iter().sum::<usize>(), 64);
    assert_eq!(
        [
            ABI_OFFSET_VERSION,
            ABI_OFFSET_FLAGS,
            ABI_OFFSET_FRAME,
            ABI_OFFSET_POSITION,
            ABI_OFFSET_NORMAL,
            ABI_OFFSET_ENERGY,
            ABI_OFFSET_MATERIAL_ID,
            ABI_OFFSET_RESERVED0,
            ABI_OFFSET_RESERVED1,
        ],
        lean_offsets[..9]
    );

    // 字段区间互不重叠且恰好覆盖 0..64 的每一个字节。
    let mut covered = [false; PHYS_ABI_BYTES];
    for (i, &w) in ABI_FIELD_WIDTHS.iter().enumerate() {
        let start = lean_offsets[i];
        for (b, slot) in covered.iter_mut().enumerate().skip(start).take(w) {
            assert!(!*slot, "byte {b} overlapped");
            *slot = true;
        }
    }
    assert!(covered.iter().all(|&x| x));
}

#[test]
fn c1_abi_decodes_each_field_at_its_documented_offset() {
    let bytes = valid_abi();
    let decoded = decode_abi_impulse_v1(&bytes, 100).unwrap();
    assert_eq!(
        decoded,
        AbiImpulseV1 {
            abi_version: 1,
            flags: 1,
            frame: 7,
            position: [0.5, 1.0, 2.0],
            normal: [0.0, 0.0, 1.0],
            energy: 0.5,
            material_id: 42,
        }
    );

    // 每个字段的字节只影响自己的解码结果：写小端值后读回。
    let mut b = valid_abi();
    b[ABI_OFFSET_MATERIAL_ID..ABI_OFFSET_MATERIAL_ID + 4]
        .copy_from_slice(&0xDEAD_BEEFu32.to_le_bytes());
    assert_eq!(
        decode_abi_impulse_v1(&b, 100).unwrap().material_id,
        0xDEAD_BEEF
    );

    let mut b = valid_abi();
    b[ABI_OFFSET_FLAGS..ABI_OFFSET_FLAGS + 4].copy_from_slice(&0u32.to_le_bytes());
    assert_eq!(decode_abi_impulse_v1(&b, 100).unwrap().flags, 0);

    let mut b = valid_abi();
    b[ABI_OFFSET_FRAME..ABI_OFFSET_FRAME + 8].copy_from_slice(&99u64.to_le_bytes());
    assert_eq!(decode_abi_impulse_v1(&b, 100).unwrap().frame, 99);

    // position 第 2 个分量在偏移 16+4。
    let mut b = valid_abi();
    b[ABI_OFFSET_POSITION + 4..ABI_OFFSET_POSITION + 8].copy_from_slice(&(-3.5f32).to_le_bytes());
    assert_eq!(
        decode_abi_impulse_v1(&b, 100).unwrap().position,
        [0.5, -3.5, 2.0]
    );

    // normal 第 3 个分量在偏移 28+8。
    let mut b = valid_abi();
    b[ABI_OFFSET_NORMAL + 8..ABI_OFFSET_NORMAL + 12].copy_from_slice(&(-1.0f32).to_le_bytes());
    assert_eq!(
        decode_abi_impulse_v1(&b, 100).unwrap().normal,
        [0.0, 0.0, -1.0]
    );

    let mut b = valid_abi();
    b[ABI_OFFSET_ENERGY..ABI_OFFSET_ENERGY + 4].copy_from_slice(&1.0f32.to_le_bytes());
    assert_eq!(decode_abi_impulse_v1(&b, 100).unwrap().energy, 1.0);

    let mut b = valid_abi();
    for byte in b[ABI_OFFSET_MATERIAL_ID..ABI_OFFSET_MATERIAL_ID + 4].iter_mut() {
        *byte = 0;
    }
    assert_eq!(decode_abi_impulse_v1(&b, 100).unwrap().material_id, 0);
}

#[test]
fn c1_abi_reject_branches_cover_all_malformed_classes() {
    let frame_count = 100u64;
    let bytes = valid_abi();

    // 长度：短于或长于 64 全部 AbiLength。
    for len in 0..PHYS_ABI_BYTES {
        assert_eq!(
            decode_abi_impulse_v1(&bytes[..len], frame_count),
            Err(PhysError::AbiLength {
                expected: PHYS_ABI_BYTES,
                got: len
            })
        );
    }
    for extra in 1..=8 {
        let mut b = bytes.to_vec();
        b.resize(PHYS_ABI_BYTES + extra, 0);
        let len = PHYS_ABI_BYTES + extra;
        assert_eq!(
            decode_abi_impulse_v1(&b, frame_count),
            Err(PhysError::AbiLength {
                expected: PHYS_ABI_BYTES,
                got: len
            })
        );
    }

    // 版本：除 1 外任意值拒绝。
    for v in [0u32, 2, 0x0100, u32::MAX] {
        let mut b = bytes;
        b[ABI_OFFSET_VERSION..ABI_OFFSET_VERSION + 4].copy_from_slice(&v.to_le_bytes());
        assert_eq!(
            decode_abi_impulse_v1(&b, frame_count),
            Err(PhysError::UnsupportedVersion(v))
        );
    }

    // flags：只允许 bit0，其余 31 位逐位为 1 全部拒绝。
    for bit in 1..32u32 {
        let flags = 1u32 << bit;
        let mut b = bytes;
        b[ABI_OFFSET_FLAGS..ABI_OFFSET_FLAGS + 4].copy_from_slice(&flags.to_le_bytes());
        assert_eq!(
            decode_abi_impulse_v1(&b, frame_count),
            Err(PhysError::AbiBadFlags(flags))
        );
    }

    // frame 边界：0 与 frame_count-1 通过，frame_count 与 u64::MAX 拒绝。
    for (frame, ok) in [(0u64, true), (99, true), (100, false), (u64::MAX, false)] {
        let mut b = bytes;
        b[ABI_OFFSET_FRAME..ABI_OFFSET_FRAME + 8].copy_from_slice(&frame.to_le_bytes());
        match decode_abi_impulse_v1(&b, frame_count) {
            Ok(decoded) => {
                assert!(ok);
                assert_eq!(decoded.frame, frame);
            }
            Err(err) => {
                assert!(!ok);
                assert_eq!(err, PhysError::FrameOutOfRange { frame, frame_count });
            }
        }
    }

    // 保留区 48..64：逐字节、逐非零取值全部 AbiBadReserved。
    for offset in ABI_OFFSET_RESERVED0..PHYS_ABI_BYTES {
        for value in [1u8, 2, 0x80, 0xFF] {
            let mut b = bytes;
            b[offset] = value;
            assert_eq!(
                decode_abi_impulse_v1(&b, frame_count),
                Err(PhysError::AbiBadReserved),
                "offset {offset} value {value}"
            );
        }
    }

    // position：3 个分量分别 NaN/+Inf/-Inf。
    for i in 0..3 {
        for bad in [f32::NAN, f32::INFINITY, f32::NEG_INFINITY] {
            let mut b = bytes;
            let off = ABI_OFFSET_POSITION + i * 4;
            b[off..off + 4].copy_from_slice(&bad.to_le_bytes());
            assert_eq!(
                decode_abi_impulse_v1(&b, frame_count),
                Err(PhysError::NonFinite("position"))
            );
        }
    }

    // normal：3 个分量分别 NaN/+Inf/-Inf，再测非单位长度。
    for i in 0..3 {
        for bad in [f32::NAN, f32::INFINITY, f32::NEG_INFINITY] {
            let mut b = bytes;
            let off = ABI_OFFSET_NORMAL + i * 4;
            b[off..off + 4].copy_from_slice(&bad.to_le_bytes());
            assert_eq!(
                decode_abi_impulse_v1(&b, frame_count),
                Err(PhysError::NonFinite("normal"))
            );
        }
    }
    for normal in [[0.0f32, 0.0, 0.0], [0.0, 0.0, 1.000_01], [0.0, 0.0, 0.5]] {
        let mut b = bytes;
        for (i, value) in normal.iter().enumerate() {
            let off = ABI_OFFSET_NORMAL + i * 4;
            b[off..off + 4].copy_from_slice(&value.to_le_bytes());
        }
        assert_eq!(
            decode_abi_impulse_v1(&b, frame_count),
            Err(PhysError::NormalNotUnit)
        );
    }

    // energy：NaN/±Inf 为非有限，越界值（含边界外 1e-3）为范围错误。
    for bad in [f32::NAN, f32::INFINITY, f32::NEG_INFINITY] {
        let mut b = bytes;
        b[ABI_OFFSET_ENERGY..ABI_OFFSET_ENERGY + 4].copy_from_slice(&bad.to_le_bytes());
        assert_eq!(
            decode_abi_impulse_v1(&b, frame_count),
            Err(PhysError::NonFinite("energy"))
        );
    }
    for bad in [-0.001f32, 1.001, -1.0, 2.0] {
        let mut b = bytes;
        b[ABI_OFFSET_ENERGY..ABI_OFFSET_ENERGY + 4].copy_from_slice(&bad.to_le_bytes());
        assert_eq!(
            decode_abi_impulse_v1(&b, frame_count),
            Err(PhysError::EnergyOutOfRange)
        );
    }
}

#[test]
fn c1_abi_reject_priority_follows_documented_order() {
    // 顺序：长度 → 版本 → flags → frame → 保留字节 → position/normal/energy
    // 有限性 → energy 范围 → normal 单位长度。
    let frame_count = 100u64;

    // 长度优先于版本。
    let mut b = valid_abi();
    b[ABI_OFFSET_VERSION..ABI_OFFSET_VERSION + 4].copy_from_slice(&2u32.to_le_bytes());
    assert_eq!(
        decode_abi_impulse_v1(&b[..63], frame_count),
        Err(PhysError::AbiLength {
            expected: 64,
            got: 63
        })
    );

    // 版本优先于 flags。
    let mut b = valid_abi();
    b[ABI_OFFSET_VERSION..ABI_OFFSET_VERSION + 4].copy_from_slice(&2u32.to_le_bytes());
    b[ABI_OFFSET_FLAGS..ABI_OFFSET_FLAGS + 4].copy_from_slice(&2u32.to_le_bytes());
    assert_eq!(
        decode_abi_impulse_v1(&b, frame_count),
        Err(PhysError::UnsupportedVersion(2))
    );

    // flags 优先于 frame。
    let mut b = valid_abi();
    b[ABI_OFFSET_FLAGS..ABI_OFFSET_FLAGS + 4].copy_from_slice(&2u32.to_le_bytes());
    b[ABI_OFFSET_FRAME..ABI_OFFSET_FRAME + 8].copy_from_slice(&1000u64.to_le_bytes());
    assert_eq!(
        decode_abi_impulse_v1(&b, frame_count),
        Err(PhysError::AbiBadFlags(2))
    );

    // frame 优先于保留字节。
    let mut b = valid_abi();
    b[ABI_OFFSET_FRAME..ABI_OFFSET_FRAME + 8].copy_from_slice(&1000u64.to_le_bytes());
    b[ABI_OFFSET_RESERVED0] = 1;
    assert_eq!(
        decode_abi_impulse_v1(&b, frame_count),
        Err(PhysError::FrameOutOfRange {
            frame: 1000,
            frame_count
        })
    );

    // 保留字节优先于浮点非有限。
    let mut b = valid_abi();
    b[ABI_OFFSET_RESERVED1] = 1;
    b[ABI_OFFSET_ENERGY..ABI_OFFSET_ENERGY + 4].copy_from_slice(&f32::NAN.to_le_bytes());
    assert_eq!(
        decode_abi_impulse_v1(&b, frame_count),
        Err(PhysError::AbiBadReserved)
    );

    // position 非有限优先于 normal 非有限。
    let mut b = valid_abi();
    b[ABI_OFFSET_POSITION..ABI_OFFSET_POSITION + 4].copy_from_slice(&f32::NAN.to_le_bytes());
    b[ABI_OFFSET_NORMAL..ABI_OFFSET_NORMAL + 4].copy_from_slice(&f32::NAN.to_le_bytes());
    assert_eq!(
        decode_abi_impulse_v1(&b, frame_count),
        Err(PhysError::NonFinite("position"))
    );

    // energy 范围优先于 normal 单位长度。
    let mut b = valid_abi();
    b[ABI_OFFSET_ENERGY..ABI_OFFSET_ENERGY + 4].copy_from_slice(&2.0f32.to_le_bytes());
    b[ABI_OFFSET_NORMAL + 8..ABI_OFFSET_NORMAL + 12].copy_from_slice(&0.0f32.to_le_bytes());
    assert_eq!(
        decode_abi_impulse_v1(&b, frame_count),
        Err(PhysError::EnergyOutOfRange)
    );
}
