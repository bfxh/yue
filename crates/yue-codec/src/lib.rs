//! 编解码：16-bit PCM WAV 的最小读写、可逆 RLE 容器，以及固定帧长编码接口。
//!
//! 这里只做「可逆」这件事：`decode(encode(x)) == x` 是硬约束。
//! Rust 侧用随机化测试覆盖；Lean 侧证明列表级游程往返、65535 游程拆分保持展开，
//! 以及 `YRL1` 魔数/4 字节 count/4 字节记录/零游程/尾随残字节的字节层往返 (`Yue.Rle`)；
//! `i16` 位模式、`usize`/`u32` 截断与 `Vec` 实现仍不在模型中（见 docs/proofs/THEOREMS.md）。
//! `frame` 模块提供 Opus 级帧编码接口与未压缩 PCM16 参考帧容器；它不实现 Opus 位流。
//! `adapter` 模块提供有损后端适配层与内置 IMA ADPCM 整数后端（`YLA1` 容器），
//! 不引入第三方运行时，也不实现 Opus 位流；`lossy_wire` 是 `YLA1` 头部的纯字节
//! 编解码与逐字段校验；开启 `external-backend` feature 时 `external` 提供外部后端
//! 工厂骨架（仍不链接任何第三方编解码器）。

#![forbid(unsafe_code)]
#![warn(missing_docs)]

pub mod adapter;
#[cfg(feature = "external-backend")]
pub mod external;
pub mod frame;
pub mod lossy_wire;
#[cfg(feature = "external-backend")]
pub mod opus;

pub use adapter::{
    BackendError, ImaAdpcmBackend, LossyBackend, LossyDecoder, LossyEncoder,
    ADAPTER_ERR_OUTPUT_SIZE, ADAPTER_ERR_TOO_LARGE, IMA_ERR_PAYLOAD_SIZE, LOSSY_FORMAT_IMA_ADPCM,
    LOSSY_HEADER_BYTES, LOSSY_MAGIC, LOSSY_VERSION,
};
pub use frame::{
    BackendStage, FrameConfig, FrameDecoder, FrameEncoder, FrameError, FrameInfo, PcmFrameDecoder,
    PcmFrameEncoder, FRAME_HEADER_BYTES, FRAME_MAGIC, FRAME_VERSION, MAX_FRAME_SAMPLES,
    MAX_SAMPLE_RATE, OPUS_CLASS_FRAME_US, OPUS_CLASS_SAMPLE_RATES,
};

use std::fmt;
use std::fs::{self, OpenOptions};
use std::io::{self, Read, Write};
use std::path::Path;
use std::sync::atomic::{AtomicU64, Ordering};

static WAV_TEMP_COUNTER: AtomicU64 = AtomicU64::new(0);

/// WAV 读取允许的最大文件字节数（256 MiB）。
///
/// `read_wav` 在分配前检查普通文件元数据，并在读取时再用 `take(MAX_WAV_BYTES + 1)`
/// 封顶，避免超大文件或 `/dev/zero` 之类的特殊文件耗尽内存。
pub const MAX_WAV_BYTES: u64 = 256 * 1024 * 1024;

/// `decode_rle` 允许展开的最大样本数（16M 个 `i16`，32 MiB），用于抵御
/// 小字节流经 65535 倍游程放大的解压炸弹。
pub const MAX_RLE_SAMPLES: usize = 16_777_216;

/// 编解码错误。
#[derive(Debug, PartialEq, Eq)]
pub enum CodecError {
    /// 文件太短或不是 RIFF/WAVE。
    NotWav,
    /// 不支持的格式（非 PCM、非 16 bit、声道数不在 1..=2）。
    Unsupported,
    /// 数据块长度不是帧长的整数倍。
    RaggedData,
    /// RLE 魔数不对。
    BadMagic,
    /// RLE 跑长之和与头部计数不一致。
    BadLength,
    /// RLE 解码结果无法分配（超大头部或实际展开后的容量超限）。
    OutOfMemory,
    /// WAV 头部或长度字段超出 RIFF / u32 可表示范围、计算溢出、文件超过
    /// [`MAX_WAV_BYTES`]，或 RLE 展开样本数超过 [`MAX_RLE_SAMPLES`]。
    TooLarge,
    /// IO 错误（只保留错误串，避免把 std 类型泄进 API）。
    Io(String),
}

impl fmt::Display for CodecError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::NotWav => write!(f, "not a RIFF/WAVE file"),
            Self::Unsupported => write!(f, "unsupported WAV format"),
            Self::RaggedData => write!(f, "ragged data chunk"),
            Self::BadMagic => write!(f, "bad RLE magic"),
            Self::BadLength => write!(f, "bad RLE length"),
            Self::OutOfMemory => write!(f, "output allocation failed"),
            Self::TooLarge => write!(f, "data exceeds size limits"),
            Self::Io(e) => write!(f, "io error: {e}"),
        }
    }
}

impl std::error::Error for CodecError {}

/// 一段 16-bit PCM。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Wav {
    /// 采样率。
    pub sample_rate: u32,
    /// 声道数（1 或 2）。
    pub channels: u16,
    /// 交错样本。
    pub samples: Vec<i16>,
}

impl Wav {
    /// 帧数。
    #[must_use]
    pub fn frames(&self) -> usize {
        if self.channels == 0 {
            0
        } else {
            self.samples.len() / usize::from(self.channels)
        }
    }

    /// 时长（秒）。
    #[must_use]
    pub fn duration_secs(&self) -> f64 {
        if self.sample_rate == 0 {
            0.0
        } else {
            self.frames() as f64 / f64::from(self.sample_rate)
        }
    }
}

fn read_wav_bytes(path: &Path) -> Result<Vec<u8>, CodecError> {
    // 先检查路径元数据：在 Unix 上直接 open FIFO 会阻塞到有写端，必须在 open 前拒绝。
    let meta = fs::metadata(path).map_err(|e| CodecError::Io(e.to_string()))?;
    if !meta.file_type().is_file() {
        return Err(CodecError::Io("not a regular file".into()));
    }
    if meta.len() > MAX_WAV_BYTES {
        return Err(CodecError::TooLarge);
    }
    let file = fs::File::open(path).map_err(|e| CodecError::Io(e.to_string()))?;
    let meta = file.metadata().map_err(|e| CodecError::Io(e.to_string()))?;
    if !meta.file_type().is_file() {
        return Err(CodecError::Io("not a regular file".into()));
    }
    if meta.len() > MAX_WAV_BYTES {
        return Err(CodecError::TooLarge);
    }
    let initial = usize::try_from(meta.len()).map_err(|_| CodecError::TooLarge)?;
    let mut bytes = Vec::new();
    bytes
        .try_reserve_exact(initial)
        .map_err(|_| CodecError::OutOfMemory)?;
    let mut limited = file.take(MAX_WAV_BYTES + 1);
    limited
        .read_to_end(&mut bytes)
        .map_err(|e| CodecError::Io(e.to_string()))?;
    if bytes.len() as u64 > MAX_WAV_BYTES {
        return Err(CodecError::TooLarge);
    }
    Ok(bytes)
}

/// 从内存字节解析 16-bit PCM WAV；不进行文件 IO。
///
/// 输入字节数超过 [`MAX_WAV_BYTES`] 返回 `TooLarge`；其余校验与 [`read_wav`]
/// 完全一致（RIFF/WAVE、`fmt ` 16 字节 PCM、声道 1..=2、非零采样率、16 bit、
/// `data` 样本对齐与分配上限）。
pub fn decode_wav(bytes: &[u8]) -> Result<Wav, CodecError> {
    if bytes.len() as u64 > MAX_WAV_BYTES {
        return Err(CodecError::TooLarge);
    }
    if bytes.len() < 12 || &bytes[0..4] != b"RIFF" || &bytes[8..12] != b"WAVE" {
        return Err(CodecError::NotWav);
    }
    let mut pos = 12usize;
    let mut fmt: Option<(u16, u16, u32)> = None;
    let mut data: Option<&[u8]> = None;
    while pos + 8 <= bytes.len() {
        let id = &bytes[pos..pos + 4];
        let size = u32::from_le_bytes([
            bytes[pos + 4],
            bytes[pos + 5],
            bytes[pos + 6],
            bytes[pos + 7],
        ]) as usize;
        let body = pos + 8;
        let Some(end) = body.checked_add(size) else {
            break;
        };
        if end > bytes.len() {
            break;
        }
        if id == b"fmt " {
            if size < 16 {
                return Err(CodecError::Unsupported);
            }
            let tag = u16::from_le_bytes([bytes[body], bytes[body + 1]]);
            let channels = u16::from_le_bytes([bytes[body + 2], bytes[body + 3]]);
            let rate = u32::from_le_bytes([
                bytes[body + 4],
                bytes[body + 5],
                bytes[body + 6],
                bytes[body + 7],
            ]);
            let bits = u16::from_le_bytes([bytes[body + 14], bytes[body + 15]]);
            if tag != 1 || bits != 16 || !(1..=2).contains(&channels) || rate == 0 {
                return Err(CodecError::Unsupported);
            }
            fmt = Some((channels, bits, rate));
        } else if id == b"data" {
            data = Some(&bytes[body..end]);
        }
        pos = match end.checked_add(size & 1) {
            Some(next) => next,
            None => break,
        };
    }
    let (channels, _, sample_rate) = fmt.ok_or(CodecError::Unsupported)?;
    let raw = data.ok_or(CodecError::Unsupported)?;
    if raw.len() % (usize::from(channels) * 2) != 0 {
        return Err(CodecError::RaggedData);
    }
    let sample_count = raw.len() / 2;
    let mut samples = Vec::new();
    samples
        .try_reserve_exact(sample_count)
        .map_err(|_| CodecError::OutOfMemory)?;
    for c in raw.as_chunks::<2>().0 {
        samples.push(i16::from_le_bytes(*c));
    }
    Ok(Wav {
        sample_rate,
        channels,
        samples,
    })
}

/// 读 WAV；只接受普通文件，文件大小超过 [`MAX_WAV_BYTES`] 返回 [`CodecError::TooLarge`]。
pub fn read_wav(path: impl AsRef<Path>) -> Result<Wav, CodecError> {
    let bytes = read_wav_bytes(path.as_ref())?;
    decode_wav(&bytes)
}

/// 写 WAV（16-bit PCM）。声道数不在 `1..=2` 或采样率为 0 返回 `Unsupported`；
/// 数据长度或 `byte_rate` 超出 RIFF/u32 范围返回 `TooLarge`，不产生部分文件。
pub fn write_wav(path: impl AsRef<Path>, wav: &Wav) -> Result<(), CodecError> {
    if !(1..=2).contains(&wav.channels) || wav.sample_rate == 0 {
        return Err(CodecError::Unsupported);
    }
    let data_len = wav
        .samples
        .len()
        .checked_mul(2)
        .ok_or(CodecError::TooLarge)?;
    let riff_len = data_len.checked_add(36).ok_or(CodecError::TooLarge)?;
    let capacity = data_len.checked_add(44).ok_or(CodecError::TooLarge)?;
    let riff_len_u32 = u32::try_from(riff_len).map_err(|_| CodecError::TooLarge)?;
    let data_len_u32 = u32::try_from(data_len).map_err(|_| CodecError::TooLarge)?;
    let byte_rate = u64::from(wav.sample_rate)
        .checked_mul(u64::from(wav.channels))
        .and_then(|v| v.checked_mul(2))
        .and_then(|v| u32::try_from(v).ok())
        .ok_or(CodecError::TooLarge)?;
    let block_align = wav.channels.checked_mul(2).ok_or(CodecError::TooLarge)?;
    let mut out = Vec::new();
    out.try_reserve_exact(capacity)
        .map_err(|_| CodecError::OutOfMemory)?;
    out.extend_from_slice(b"RIFF");
    out.extend_from_slice(&riff_len_u32.to_le_bytes());
    out.extend_from_slice(b"WAVE");
    out.extend_from_slice(b"fmt ");
    out.extend_from_slice(&16u32.to_le_bytes());
    out.extend_from_slice(&1u16.to_le_bytes());
    out.extend_from_slice(&wav.channels.to_le_bytes());
    out.extend_from_slice(&wav.sample_rate.to_le_bytes());
    out.extend_from_slice(&byte_rate.to_le_bytes());
    out.extend_from_slice(&block_align.to_le_bytes());
    out.extend_from_slice(&16u16.to_le_bytes());
    out.extend_from_slice(b"data");
    out.extend_from_slice(&data_len_u32.to_le_bytes());
    for &s in &wav.samples {
        out.extend_from_slice(&s.to_le_bytes());
    }
    write_atomic(path.as_ref(), &out).map_err(|e| CodecError::Io(e.to_string()))
}

fn write_atomic(path: &Path, bytes: &[u8]) -> io::Result<()> {
    let file_name = path
        .file_name()
        .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidInput, "path has no file name"))?;
    let parent = match path.parent() {
        Some(p) if !p.as_os_str().is_empty() => p,
        _ => Path::new("."),
    };
    let mut tmp = None;
    let mut file = None;
    for _ in 0..8 {
        let mut name = std::ffi::OsString::from(".");
        name.push(file_name);
        name.push(format!(
            ".yue-{}-{}.tmp",
            std::process::id(),
            WAV_TEMP_COUNTER.fetch_add(1, Ordering::Relaxed)
        ));
        let candidate = parent.join(name);
        match OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&candidate)
        {
            Ok(handle) => {
                tmp = Some(candidate);
                file = Some(handle);
                break;
            }
            Err(e) if e.kind() == io::ErrorKind::AlreadyExists => continue,
            Err(e) => return Err(e),
        }
    }
    let tmp = tmp.ok_or_else(|| {
        io::Error::new(
            io::ErrorKind::AlreadyExists,
            "could not allocate temporary WAV file",
        )
    })?;
    let mut file = file.ok_or_else(|| io::Error::other("could not allocate temporary WAV file"))?;
    let result = file
        .write_all(bytes)
        .and_then(|_| file.flush())
        .and_then(|_| {
            #[cfg(windows)]
            {
                if path.exists() {
                    let _ = fs::remove_file(path);
                }
            }
            fs::rename(&tmp, path)
        });
    if result.is_err() {
        let _ = fs::remove_file(&tmp);
    }
    result
}

/// RLE 编码：`YRL1 | count(u32) | (run(u16), value(i16))*`。
#[must_use]
pub fn encode_rle(xs: &[i16]) -> Vec<u8> {
    let mut out = Vec::new();
    out.extend_from_slice(b"YRL1");
    out.extend_from_slice(&(xs.len() as u32).to_le_bytes());
    let mut i = 0;
    while i < xs.len() {
        let mut run = 1u16;
        while i + usize::from(run) < xs.len() && xs[i] == xs[i + usize::from(run)] && run < u16::MAX
        {
            run += 1;
        }
        out.extend_from_slice(&run.to_le_bytes());
        out.extend_from_slice(&xs[i].to_le_bytes());
        i += usize::from(run);
    }
    out
}

/// RLE 解码。
pub fn decode_rle(bytes: &[u8]) -> Result<Vec<i16>, CodecError> {
    if bytes.len() < 8 || &bytes[0..4] != b"YRL1" {
        return Err(CodecError::BadMagic);
    }
    let body = &bytes[8..];
    if body.len() % 4 != 0 {
        return Err(CodecError::BadLength);
    }
    let count = u32::from_le_bytes([bytes[4], bytes[5], bytes[6], bytes[7]]) as usize;
    let max_samples = (body.len() / 4).saturating_mul(usize::from(u16::MAX));
    if count > max_samples {
        return Err(CodecError::BadLength);
    }
    let mut total = 0usize;
    for rec in body.as_chunks::<4>().0 {
        let run = u16::from_le_bytes([rec[0], rec[1]]);
        if run == 0 {
            return Err(CodecError::BadLength);
        }
        total = total
            .checked_add(usize::from(run))
            .ok_or(CodecError::BadLength)?;
    }
    if total != count {
        return Err(CodecError::BadLength);
    }
    if count > MAX_RLE_SAMPLES {
        return Err(CodecError::TooLarge);
    }
    let mut out = Vec::new();
    out.try_reserve_exact(count)
        .map_err(|_| CodecError::OutOfMemory)?;
    for rec in body.as_chunks::<4>().0 {
        let run = u16::from_le_bytes([rec[0], rec[1]]);
        let value = i16::from_le_bytes([rec[2], rec[3]]);
        out.extend(std::iter::repeat_n(value, usize::from(run)));
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn tmp(name: &str) -> std::path::PathBuf {
        let mut p = std::env::temp_dir();
        p.push(format!("yue-test-{}-{name}", std::process::id()));
        p
    }

    #[test]
    fn wav_roundtrip() {
        let wav = Wav {
            sample_rate: 48_000,
            channels: 2,
            samples: (0..200).map(|i| (i as i16) * 7 - 700).collect(),
        };
        let path = tmp("rt.wav");
        write_wav(&path, &wav).unwrap();
        let back = read_wav(&path).unwrap();
        let _ = fs::remove_file(&path);
        assert_eq!(back, wav);
        assert_eq!(back.frames(), 100);
    }

    #[test]
    fn wav_rejects_non_wav() {
        let path = tmp("bad.bin");
        fs::write(&path, b"not a wav at all").unwrap();
        let r = read_wav(&path);
        let _ = fs::remove_file(&path);
        assert_eq!(r, Err(CodecError::NotWav));
    }

    #[test]
    fn wav_reader_rejects_oversized_and_non_regular_files() {
        let path = tmp("oversized.wav");
        let _ = fs::remove_file(&path);
        let file = fs::File::create(&path).unwrap();
        file.set_len(MAX_WAV_BYTES + 1).unwrap();
        assert_eq!(read_wav(&path), Err(CodecError::TooLarge));
        let _ = fs::remove_file(&path);

        let dir = tmp("dir.wav");
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir(&dir).unwrap();
        assert!(matches!(read_wav(&dir), Err(CodecError::Io(_))));
        let _ = fs::remove_dir(&dir);

        #[cfg(unix)]
        {
            let fifo = tmp("fifo.wav");
            let _ = fs::remove_file(&fifo);
            let status = std::process::Command::new("mkfifo")
                .arg(&fifo)
                .status()
                .expect("run mkfifo");
            assert!(status.success());
            assert!(matches!(read_wav(&fifo), Err(CodecError::Io(_))));
            let _ = fs::remove_file(&fifo);
        }
    }

    #[test]
    fn wav_writer_rejects_invalid_or_overflowing_headers() {
        let path = tmp("bad-header.wav");
        let _ = fs::remove_file(&path);
        let huge_rate = Wav {
            sample_rate: u32::MAX,
            channels: 2,
            samples: Vec::new(),
        };
        assert_eq!(write_wav(&path, &huge_rate), Err(CodecError::TooLarge));
        let zero_rate = Wav {
            sample_rate: 0,
            channels: 1,
            samples: Vec::new(),
        };
        assert_eq!(write_wav(&path, &zero_rate), Err(CodecError::Unsupported));
        for channels in [0, 3] {
            let bad = Wav {
                sample_rate: 48_000,
                channels,
                samples: Vec::new(),
            };
            assert_eq!(write_wav(&path, &bad), Err(CodecError::Unsupported));
        }
        assert!(!path.exists());
    }

    #[test]
    fn decode_wav_matches_file_reader_and_skips_odd_chunks() {
        let wav = Wav {
            sample_rate: 48_000,
            channels: 1,
            samples: vec![-32768, -1, 0, 32767],
        };
        let path = tmp("decode-rt.wav");
        write_wav(&path, &wav).unwrap();
        let bytes = fs::read(&path).unwrap();
        let _ = fs::remove_file(&path);
        assert_eq!(decode_wav(&bytes).unwrap(), wav);

        // 奇数长度的未知 chunk 后带 1 字节补齐；fmt 可在 data 之后。
        let mut custom = Vec::new();
        custom.extend_from_slice(b"RIFF");
        custom.extend_from_slice(&0u32.to_le_bytes());
        custom.extend_from_slice(b"WAVE");
        custom.extend_from_slice(b"JUNK");
        custom.extend_from_slice(&3u32.to_le_bytes());
        custom.extend_from_slice(&[1, 2, 3, 0]);
        custom.extend_from_slice(b"data");
        custom.extend_from_slice(&4u32.to_le_bytes());
        for sample in [-2i16, 3] {
            custom.extend_from_slice(&sample.to_le_bytes());
        }
        custom.extend_from_slice(b"fmt ");
        custom.extend_from_slice(&16u32.to_le_bytes());
        custom.extend_from_slice(&1u16.to_le_bytes());
        custom.extend_from_slice(&1u16.to_le_bytes());
        custom.extend_from_slice(&48_000u32.to_le_bytes());
        custom.extend_from_slice(&96_000u32.to_le_bytes());
        custom.extend_from_slice(&2u16.to_le_bytes());
        custom.extend_from_slice(&16u16.to_le_bytes());
        assert_eq!(
            decode_wav(&custom).unwrap(),
            Wav {
                sample_rate: 48_000,
                channels: 1,
                samples: vec![-2, 3],
            }
        );
    }

    #[test]
    fn decode_wav_rejects_invalid_headers_and_ragged_data() {
        assert_eq!(decode_wav(b"RIFF"), Err(CodecError::NotWav));
        let mut bad_tag = Vec::new();
        bad_tag.extend_from_slice(b"RIFF");
        bad_tag.extend_from_slice(&0u32.to_le_bytes());
        bad_tag.extend_from_slice(b"WAVE");
        bad_tag.extend_from_slice(b"fmt ");
        bad_tag.extend_from_slice(&16u32.to_le_bytes());
        bad_tag.extend_from_slice(&3u16.to_le_bytes());
        bad_tag.extend_from_slice(&1u16.to_le_bytes());
        bad_tag.extend_from_slice(&48_000u32.to_le_bytes());
        bad_tag.extend_from_slice(&96_000u32.to_le_bytes());
        bad_tag.extend_from_slice(&2u16.to_le_bytes());
        bad_tag.extend_from_slice(&16u16.to_le_bytes());
        bad_tag.extend_from_slice(b"data");
        bad_tag.extend_from_slice(&1u32.to_le_bytes());
        bad_tag.push(0);
        assert_eq!(decode_wav(&bad_tag), Err(CodecError::Unsupported));

        bad_tag[20..22].copy_from_slice(&1u16.to_le_bytes());
        assert_eq!(decode_wav(&bad_tag), Err(CodecError::RaggedData));
    }

    #[test]
    fn rle_roundtrip_random() {
        let mut s = 7u32;
        let xs: Vec<i16> = (0..500)
            .map(|_| {
                s = s.wrapping_mul(1_103_515_245).wrapping_add(12345);
                ((s >> 16) as i16).wrapping_rem(5)
            })
            .collect();
        let encoded = encode_rle(&xs);
        assert_eq!(decode_rle(&encoded).unwrap(), xs);
    }

    #[test]
    fn rle_roundtrip_all_equal() {
        let xs = vec![-3i16; 1_000];
        let encoded = encode_rle(&xs);
        assert!(encoded.len() < 8 + 5 * 4);
        assert_eq!(decode_rle(&encoded).unwrap(), xs);
    }

    #[test]
    fn rle_roundtrip_empty_and_single() {
        assert!(decode_rle(&encode_rle(&[])).unwrap().is_empty());
        assert_eq!(decode_rle(&encode_rle(&[42])).unwrap(), vec![42]);
    }

    #[test]
    fn rle_rejects_bad_magic_and_length() {
        assert_eq!(decode_rle(b"XXXX"), Err(CodecError::BadMagic));
        let mut bad = encode_rle(&[1, 1, 1]);
        bad[4] = 9; // 计数改成 9
        assert_eq!(decode_rle(&bad), Err(CodecError::BadLength));
    }

    #[test]
    fn rle_splits_runs_at_65535_and_writes_little_endian_header() {
        let xs = vec![-7i16; 65_535 * 2 + 3];
        let encoded = encode_rle(&xs);
        assert_eq!(&encoded[0..4], b"YRL1");
        assert_eq!(
            u32::from_le_bytes([encoded[4], encoded[5], encoded[6], encoded[7]]) as usize,
            xs.len()
        );
        assert_eq!(encoded.len(), 8 + 3 * 4);
        let runs: Vec<u16> = encoded[8..]
            .as_chunks::<4>()
            .0
            .iter()
            .map(|r| u16::from_le_bytes([r[0], r[1]]))
            .collect();
        assert_eq!(runs, vec![65_535, 65_535, 3]);
        for rec in encoded[8..].as_chunks::<4>().0 {
            assert_eq!(i16::from_le_bytes([rec[2], rec[3]]), -7);
        }
        assert_eq!(decode_rle(&encoded).unwrap(), xs);
    }

    #[test]
    fn rle_rejects_zero_run_and_partial_trailing_record() {
        let mut zero = encode_rle(&[5, 5]);
        zero[8] = 0;
        zero[9] = 0;
        assert_eq!(decode_rle(&zero), Err(CodecError::BadLength));

        let mut trailing = encode_rle(&[1, 1, 2, 2, 2]);
        trailing.extend_from_slice(&[0xaa, 0xbb, 0xcc]);
        assert_eq!(decode_rle(&trailing), Err(CodecError::BadLength));
        assert_eq!(
            decode_rle(&trailing[..trailing.len() - 3]).unwrap(),
            vec![1, 1, 2, 2, 2]
        );
    }

    #[test]
    fn rle_rejects_untrusted_count_without_allocating() {
        let empty = encode_rle(&[]);
        assert_eq!(decode_rle(&empty).unwrap(), Vec::<i16>::new());
        let mut huge_empty = empty.clone();
        huge_empty[4..8].copy_from_slice(&u32::MAX.to_le_bytes());
        assert_eq!(decode_rle(&huge_empty), Err(CodecError::BadLength));

        let one = encode_rle(&[9]);
        let mut over_max = one.clone();
        over_max[4..8].copy_from_slice(&65_536u32.to_le_bytes());
        assert_eq!(decode_rle(&over_max), Err(CodecError::BadLength));

        let mut mismatch = encode_rle(&[1, 1, 2]);
        mismatch[4..8].copy_from_slice(&4u32.to_le_bytes());
        assert_eq!(decode_rle(&mismatch), Err(CodecError::BadLength));
    }

    #[test]
    fn rle_rejects_decompression_bomb_above_sample_limit() {
        assert_eq!(MAX_RLE_SAMPLES, 16_777_216);
        let total = MAX_RLE_SAMPLES + 1;
        let mut bytes = Vec::new();
        bytes.extend_from_slice(b"YRL1");
        bytes.extend_from_slice(&(total as u32).to_le_bytes());
        for _ in 0..256 {
            bytes.extend_from_slice(&u16::MAX.to_le_bytes());
            bytes.extend_from_slice(&0i16.to_le_bytes());
        }
        bytes.extend_from_slice(&257u16.to_le_bytes());
        bytes.extend_from_slice(&0i16.to_le_bytes());
        assert_eq!(decode_rle(&bytes), Err(CodecError::TooLarge));

        // 结构错误（零游程）优先于资源上限，仍报 BadLength。
        let mut zero_run = bytes.clone();
        zero_run[8..10].copy_from_slice(&0u16.to_le_bytes());
        assert_eq!(decode_rle(&zero_run), Err(CodecError::BadLength));

        // 恰好等于上限时仍可解码。
        let mut edge = Vec::new();
        edge.extend_from_slice(b"YRL1");
        edge.extend_from_slice(&(MAX_RLE_SAMPLES as u32).to_le_bytes());
        for _ in 0..256 {
            edge.extend_from_slice(&u16::MAX.to_le_bytes());
            edge.extend_from_slice(&0i16.to_le_bytes());
        }
        edge.extend_from_slice(&256u16.to_le_bytes());
        edge.extend_from_slice(&0i16.to_le_bytes());
        let decoded = decode_rle(&edge).unwrap();
        assert_eq!(decoded.len(), MAX_RLE_SAMPLES);
        assert!(decoded.iter().all(|&x| x == 0));
    }

    #[test]
    fn rle_accepts_exact_maximum_and_multiple_runs() {
        let xs = vec![7i16; 65_535 * 2];
        let encoded = encode_rle(&xs);
        assert_eq!(encoded.len(), 8 + 2 * 4);
        assert_eq!(
            decode_rle(&encoded).unwrap(),
            xs,
            "two legal 65535 runs must decode"
        );
    }

    #[test]
    fn wav_writer_replaces_target_and_rejects_zero_sample_rate_on_read() {
        let dir = std::env::temp_dir().join(format!("yue-test-{}-wav-atomic", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        let path = dir.join("out.wav");
        fs::write(&path, b"old-content").unwrap();
        let wav = Wav {
            sample_rate: 48_000,
            channels: 1,
            samples: vec![0, 1, -1],
        };
        write_wav(&path, &wav).unwrap();
        assert_eq!(read_wav(&path).unwrap(), wav);
        let entries: Vec<_> = fs::read_dir(&dir)
            .unwrap()
            .map(|e| e.unwrap().file_name())
            .collect();
        assert_eq!(entries.len(), 1);

        let mut bytes = fs::read(&path).unwrap();
        bytes[24..28].copy_from_slice(&0u32.to_le_bytes());
        fs::write(&path, &bytes).unwrap();
        assert_eq!(read_wav(&path), Err(CodecError::Unsupported));
        let _ = fs::remove_dir_all(&dir);
    }
}
