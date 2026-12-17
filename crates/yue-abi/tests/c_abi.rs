//! C ABI 导出函数的布局与错误码测试。

use yue_abi::{
    phys_error_code, yue_phys_abi_version, yue_phys_decode_impulse_v1, YuePhysImpulseV1,
    YUE_PHYS_ERR_FLAGS, YUE_PHYS_ERR_NORMAL, YUE_PHYS_ERR_RESERVED, YUE_PHYS_ERR_VERSION,
    YUE_PHYS_OK,
};
use yue_phys::{
    PhysError, ABI_OFFSET_ENERGY, ABI_OFFSET_FLAGS, ABI_OFFSET_FRAME, ABI_OFFSET_MATERIAL_ID,
    ABI_OFFSET_NORMAL, ABI_OFFSET_POSITION, ABI_OFFSET_VERSION, PHYS_ABI_BYTES,
};

fn valid() -> [u8; PHYS_ABI_BYTES] {
    let mut b = [0u8; PHYS_ABI_BYTES];
    b[ABI_OFFSET_VERSION..ABI_OFFSET_VERSION + 4].copy_from_slice(&1u32.to_le_bytes());
    b[ABI_OFFSET_FLAGS..ABI_OFFSET_FLAGS + 4].copy_from_slice(&1u32.to_le_bytes());
    b[ABI_OFFSET_FRAME..ABI_OFFSET_FRAME + 8].copy_from_slice(&7u64.to_le_bytes());
    b[ABI_OFFSET_POSITION + 8..ABI_OFFSET_POSITION + 12].copy_from_slice(&1.0f32.to_le_bytes());
    b[ABI_OFFSET_NORMAL + 8..ABI_OFFSET_NORMAL + 12].copy_from_slice(&(-1.0f32).to_le_bytes());
    b[ABI_OFFSET_ENERGY..ABI_OFFSET_ENERGY + 4].copy_from_slice(&1.0f32.to_le_bytes());
    b[ABI_OFFSET_MATERIAL_ID..ABI_OFFSET_MATERIAL_ID + 4].copy_from_slice(&42u32.to_le_bytes());
    b
}

#[test]
fn c_export_decodes_layout_and_maps_errors() {
    assert_eq!(yue_phys_abi_version(), 1);
    assert_eq!(std::mem::size_of::<YuePhysImpulseV1>(), 64);
    let mut out = YuePhysImpulseV1 {
        abi_version: 0,
        flags: 0,
        frame: 0,
        position: [0.0; 3],
        normal: [0.0; 3],
        energy: 0.0,
        material_id: 0,
        reserved0: 0,
        reserved1: [0; 12],
    };
    let input = valid();
    assert_eq!(
        yue_phys_decode_impulse_v1(&input, 100, &mut out),
        YUE_PHYS_OK
    );
    assert_eq!(out.frame, 7);
    assert_eq!(out.material_id, 42);
    assert_eq!(out.normal, [0.0, 0.0, -1.0]);
    assert_eq!(out.reserved0, 0);

    let mut bad = input;
    bad[ABI_OFFSET_VERSION..ABI_OFFSET_VERSION + 4].copy_from_slice(&9u32.to_le_bytes());
    assert_eq!(
        yue_phys_decode_impulse_v1(&bad, 100, &mut out),
        YUE_PHYS_ERR_VERSION
    );
    let mut bad = input;
    bad[ABI_OFFSET_FLAGS..ABI_OFFSET_FLAGS + 4].copy_from_slice(&2u32.to_le_bytes());
    assert_eq!(
        yue_phys_decode_impulse_v1(&bad, 100, &mut out),
        YUE_PHYS_ERR_FLAGS
    );
    let mut bad = input;
    bad[52] = 1;
    assert_eq!(
        yue_phys_decode_impulse_v1(&bad, 100, &mut out),
        YUE_PHYS_ERR_RESERVED
    );
    let mut bad = input;
    bad[ABI_OFFSET_NORMAL + 8..ABI_OFFSET_NORMAL + 12].copy_from_slice(&0.0f32.to_le_bytes());
    assert_eq!(
        yue_phys_decode_impulse_v1(&bad, 100, &mut out),
        YUE_PHYS_ERR_NORMAL
    );
    assert_eq!(
        phys_error_code(&PhysError::AbiBadFlags(2)),
        YUE_PHYS_ERR_FLAGS
    );
}
