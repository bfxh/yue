//! 联合链接桥：把 BSHSQ C0 参考渲染器导出为最小 C 接口，供联合冒烟程序调用。
#![allow(unsafe_code)]

use vxl_phys_acoustics::c0::{render_c0_impulses, C0Impulse};

/// 用 BSHSQ 的 C0 参考渲染器在 48 kHz、`frame_count` 帧内渲染单个脉冲，返回该帧 PCM16 样本。
/// 失败返回负错误码（-1 参数非法，-2 BSHSQ 拒绝）。
#[unsafe(no_mangle)]
pub extern "C" fn bshsq_render_single_pulse(
    frame: u32,
    energy: f32,
    frame_count: u32,
) -> i32 {
    if !energy.is_finite() || !(0.0..=1.0).contains(&energy) {
        return -1;
    }
    let frame_count = frame_count as usize;
    if (frame as usize) >= frame_count {
        return -1;
    }
    let event = C0Impulse {
        frame: frame as usize,
        energy,
    };
    match render_c0_impulses(48_000, frame_count, &[event]) {
        Ok(clip) => {
            let sample = clip.samples[frame as usize];
            (sample * 32_768.0).round() as i32
        }
        Err(_) => -2,
    }
}

/// 同帧两条能量事件渲染后的 PCM16 样本（验证累加，不削波）。
#[unsafe(no_mangle)]
pub extern "C" fn bshsq_render_double_pulse(
    frame: u32,
    energy_a: f32,
    energy_b: f32,
    frame_count: u32,
) -> i32 {
    let frame_count = frame_count as usize;
    if frame >= frame_count as u32
        || !energy_a.is_finite()
        || !energy_b.is_finite()
        || !(0.0..=1.0).contains(&energy_a)
        || !(0.0..=1.0).contains(&energy_b)
    {
        return -1;
    }
    let events = [
        C0Impulse {
            frame: frame as usize,
            energy: energy_a,
        },
        C0Impulse {
            frame: frame as usize,
            energy: energy_b,
        },
    ];
    match render_c0_impulses(48_000, frame_count, &events) {
        Ok(clip) => (clip.samples[frame as usize] * 32_768.0).round() as i32,
        Err(_) => -2,
    }
}
