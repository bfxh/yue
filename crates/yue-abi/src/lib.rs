//! C1 64 字节脉冲 ABI 的安全 C 导出（`YuePhysImpulseV1`）。
//!
//! 导出函数只使用安全 Rust：C 侧传入的指针在 Rust 签名中表示为引用，
//! 非空与对齐是 C 调用方的前置条件；本 crate 使用 `#![deny(unsafe_code)]`，
//! 仅在两个导出函数上以 `#[allow(unsafe_code)]` 放行 `#[unsafe(no_mangle)]` 属性，
//! 没有任何 `unsafe` 块或函数。
//! 所有整数与浮点字段按小端字节解码，输出结构体为 `repr(C)` 且恰为 64 字节。
//! 规范见 `docs/integration/PHYS-AUDIO.md` 与 `interop/phys-c1/yue_phys_abi.h`。

#![deny(unsafe_code)]
#![warn(missing_docs)]

use yue_phys::{
    decode_abi_impulse_v1, PhysError, ABI_OFFSET_FLAGS, ABI_OFFSET_FRAME, ABI_OFFSET_VERSION,
    PHYS_ABI_BYTES, PHYS_ABI_VERSION,
};

/// C ABI 成功返回码。
pub const YUE_PHYS_OK: i32 = 0;
/// 输入字节长度错误（固定 64 字节接口下保留）。
pub const YUE_PHYS_ERR_LENGTH: i32 = -1;
/// `abi_version` 不受支持。
pub const YUE_PHYS_ERR_VERSION: i32 = -2;
/// `flags` 含未定义位。
pub const YUE_PHYS_ERR_FLAGS: i32 = -3;
/// `frame >= frame_count`。
pub const YUE_PHYS_ERR_FRAME: i32 = -4;
/// 保留区非零。
pub const YUE_PHYS_ERR_RESERVED: i32 = -5;
/// 浮点字段非有限。
pub const YUE_PHYS_ERR_NON_FINITE: i32 = -6;
/// `energy` 不在 `0.0..=1.0`。
pub const YUE_PHYS_ERR_ENERGY: i32 = -7;
/// `normal` 不是单位向量。
pub const YUE_PHYS_ERR_NORMAL: i32 = -8;
/// 输出结构体（`repr(C)`，64 字节）与 C 头文件布局一致。
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct YuePhysImpulseV1 {
    /// ABI 版本（必须为 1）。
    pub abi_version: u32,
    /// 标志位（当前只定义 bit0）。
    pub flags: u32,
    /// 样本帧号。
    pub frame: u64,
    /// 撞击点。
    pub position: [f32; 3],
    /// 表面法线。
    pub normal: [f32; 3],
    /// 归一化能量。
    pub energy: f32,
    /// 不透明材质 id。
    pub material_id: u32,
    /// 保留区（恒为 0）。
    pub reserved0: u32,
    /// 保留区（恒为 0）。
    pub reserved1: [u8; 12],
}

const _: () = assert!(core::mem::size_of::<YuePhysImpulseV1>() == PHYS_ABI_BYTES);
const _: () = assert!(core::mem::offset_of!(YuePhysImpulseV1, frame) == ABI_OFFSET_FRAME);
const _: () = assert!(core::mem::offset_of!(YuePhysImpulseV1, flags) == ABI_OFFSET_FLAGS);
const _: () = assert!(core::mem::offset_of!(YuePhysImpulseV1, abi_version) == ABI_OFFSET_VERSION);

/// 把内部错误映射为稳定负数返回码。
#[must_use]
pub const fn phys_error_code(err: &PhysError) -> i32 {
    match err {
        PhysError::AbiLength { .. } => YUE_PHYS_ERR_LENGTH,
        PhysError::UnsupportedVersion(_) => YUE_PHYS_ERR_VERSION,
        PhysError::AbiBadFlags(_) => YUE_PHYS_ERR_FLAGS,
        PhysError::FrameOutOfRange { .. } => YUE_PHYS_ERR_FRAME,
        PhysError::AbiBadReserved => YUE_PHYS_ERR_RESERVED,
        PhysError::NonFinite(_) => YUE_PHYS_ERR_NON_FINITE,
        PhysError::EnergyOutOfRange => YUE_PHYS_ERR_ENERGY,
        PhysError::NormalNotUnit => YUE_PHYS_ERR_NORMAL,
        _ => YUE_PHYS_ERR_LENGTH,
    }
}

/// 解码 64 字节 `yue_phys_impulse_v1` 到 C 结构体。
///
/// 返回 `0` 成功，负数为稳定错误码；失败时不保证改写 `out`。
/// C 调用方必须保证 `input` 与 `out` 非空且对齐（Rust 引用前置条件）。
///
/// # Safety（C 侧）
///
/// 该函数是安全 Rust 导出；C 侧不得传空指针或未对齐地址。
#[allow(unsafe_code)]
#[unsafe(no_mangle)]
pub extern "C" fn yue_phys_decode_impulse_v1(
    input: &[u8; PHYS_ABI_BYTES],
    frame_count: u64,
    out: &mut YuePhysImpulseV1,
) -> i32 {
    match decode_abi_impulse_v1(input, frame_count) {
        Ok(v) => {
            *out = YuePhysImpulseV1 {
                abi_version: v.abi_version,
                flags: v.flags,
                frame: v.frame,
                position: v.position,
                normal: v.normal,
                energy: v.energy,
                material_id: v.material_id,
                reserved0: 0,
                reserved1: [0u8; 12],
            };
            YUE_PHYS_OK
        }
        Err(e) => phys_error_code(&e),
    }
}

/// 返回当前 C ABI 版本（`1`）。
#[allow(unsafe_code)]
#[unsafe(no_mangle)]
pub extern "C" fn yue_phys_abi_version() -> u32 {
    PHYS_ABI_VERSION
}
