//! 资产库：内容寻址（SHA-256）、文本 manifest 与本地 CAS。
//!
//! 这里刻意不引第三方哈希库：SHA-256 自带实现、带 NIST 测试向量。
//! 生产版会换 BLAKE3 + CDC 分块（路线图见 README 的 M1），
//! 但「身份是内容哈希」这条契约从 M0 就成立。

#![forbid(unsafe_code)]
#![warn(missing_docs)]

pub mod store;

pub use store::{LocalStore, StoreError, StoredObject};

use std::collections::HashSet;
use std::fmt;

const K: [u32; 64] = [
    0x428a_2f98,
    0x7137_4491,
    0xb5c0_fbcf,
    0xe9b5_dba5,
    0x3956_c25b,
    0x59f1_11f1,
    0x923f_82a4,
    0xab1c_5ed5,
    0xd807_aa98,
    0x1283_5b01,
    0x2431_85be,
    0x550c_7dc3,
    0x72be_5d74,
    0x80de_b1fe,
    0x9bdc_06a7,
    0xc19b_f174,
    0xe49b_69c1,
    0xefbe_4786,
    0x0fc1_9dc6,
    0x240c_a1cc,
    0x2de9_2c6f,
    0x4a74_84aa,
    0x5cb0_a9dc,
    0x76f9_88da,
    0x983e_5152,
    0xa831_c66d,
    0xb003_27c8,
    0xbf59_7fc7,
    0xc6e0_0bf3,
    0xd5a7_9147,
    0x06ca_6351,
    0x1429_2967,
    0x27b7_0a85,
    0x2e1b_2138,
    0x4d2c_6dfc,
    0x5338_0d13,
    0x650a_7354,
    0x766a_0abb,
    0x81c2_c92e,
    0x9272_2c85,
    0xa2bf_e8a1,
    0xa81a_664b,
    0xc24b_8b70,
    0xc76c_51a3,
    0xd192_e819,
    0xd699_0624,
    0xf40e_3585,
    0x106a_a070,
    0x19a4_c116,
    0x1e37_6c08,
    0x2748_774c,
    0x34b0_bcb5,
    0x391c_0cb3,
    0x4ed8_aa4a,
    0x5b9c_ca4f,
    0x682e_6ff3,
    0x748f_82ee,
    0x78a5_636f,
    0x84c8_7814,
    0x8cc7_0208,
    0x90be_fffa,
    0xa450_6ceb,
    0xbef9_a3f7,
    0xc671_78f2,
];

const H0: [u32; 8] = [
    0x6a09_e667,
    0xbb67_ae85,
    0x3c6e_f372,
    0xa54f_f53a,
    0x510e_527f,
    0x9b05_688c,
    0x1f83_d9ab,
    0x5be0_cd19,
];

fn compress(state: &mut [u32; 8], block: &[u8]) {
    let mut w = [0u32; 64];
    for (i, chunk) in block.chunks_exact(4).take(16).enumerate() {
        w[i] = u32::from_be_bytes([chunk[0], chunk[1], chunk[2], chunk[3]]);
    }
    for i in 16..64 {
        let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
        let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
        w[i] = w[i - 16]
            .wrapping_add(s0)
            .wrapping_add(w[i - 7])
            .wrapping_add(s1);
    }

    let mut a = state[0];
    let mut b = state[1];
    let mut c = state[2];
    let mut d = state[3];
    let mut e = state[4];
    let mut f = state[5];
    let mut g = state[6];
    let mut h = state[7];

    for i in 0..64 {
        let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
        let ch = (e & f) ^ ((!e) & g);
        let t1 = h
            .wrapping_add(s1)
            .wrapping_add(ch)
            .wrapping_add(K[i])
            .wrapping_add(w[i]);
        let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
        let maj = (a & b) ^ (a & c) ^ (b & c);
        let t2 = s0.wrapping_add(maj);

        h = g;
        g = f;
        f = e;
        e = d.wrapping_add(t1);
        d = c;
        c = b;
        b = a;
        a = t1.wrapping_add(t2);
    }

    state[0] = state[0].wrapping_add(a);
    state[1] = state[1].wrapping_add(b);
    state[2] = state[2].wrapping_add(c);
    state[3] = state[3].wrapping_add(d);
    state[4] = state[4].wrapping_add(e);
    state[5] = state[5].wrapping_add(f);
    state[6] = state[6].wrapping_add(g);
    state[7] = state[7].wrapping_add(h);
}

/// SHA-256。
#[must_use]
pub fn sha256(data: &[u8]) -> [u8; 32] {
    let mut state = H0;
    let mut msg = data.to_vec();
    let bit_len = (data.len() as u64) * 8;
    msg.push(0x80);
    while msg.len() % 64 != 56 {
        msg.push(0);
    }
    msg.extend_from_slice(&bit_len.to_be_bytes());
    for chunk in msg.chunks_exact(64) {
        compress(&mut state, chunk);
    }
    let mut out = [0u8; 32];
    for (i, v) in state.iter().enumerate() {
        out[i * 4..i * 4 + 4].copy_from_slice(&v.to_be_bytes());
    }
    out
}

/// 十六进制表示。
#[must_use]
pub fn hex(bytes: &[u8; 32]) -> String {
    let mut s = String::with_capacity(64);
    for b in bytes {
        use std::fmt::Write as _;
        let _ = write!(s, "{b:02x}");
    }
    s
}

/// 解析 64 位十六进制。
#[must_use]
pub fn parse_hex(s: &str) -> Option<[u8; 32]> {
    if s.len() != 64 {
        return None;
    }
    let mut out = [0u8; 32];
    for i in 0..32 {
        out[i] = u8::from_str_radix(&s[i * 2..i * 2 + 2], 16).ok()?;
    }
    Some(out)
}

/// manifest 里的一条 Cue。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Cue {
    /// 逻辑名（`ui/click`）。
    pub name: String,
    /// 内容哈希。
    pub hash: [u8; 32],
    /// 原始字节数。
    pub bytes: u64,
}

/// manifest 解析错误。
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ManifestError {
    /// 行号（从 1 开始）格式不对。
    BadLine(usize),
    /// 哈希不是 64 位十六进制。
    BadHash(usize),
    /// 字节数不是整数。
    BadBytes(usize),
}

impl fmt::Display for ManifestError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::BadLine(n) => write!(f, "bad manifest line {n}"),
            Self::BadHash(n) => write!(f, "bad hash on line {n}"),
            Self::BadBytes(n) => write!(f, "bad byte count on line {n}"),
        }
    }
}

impl std::error::Error for ManifestError {}

/// 一个 bank 的清单。
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Manifest {
    /// Cue 列表。
    pub cues: Vec<Cue>,
}

impl Manifest {
    /// 从文本解析。空行与 `#` 注释被忽略。
    pub fn parse(text: &str) -> Result<Self, ManifestError> {
        let mut cues = Vec::new();
        for (i, line) in text.lines().enumerate() {
            let n = i + 1;
            let line = line.trim();
            if line.is_empty() || line.starts_with('#') {
                continue;
            }
            let mut parts = line.split_whitespace();
            if parts.next() != Some("cue") {
                return Err(ManifestError::BadLine(n));
            }
            let name = parts.next().ok_or(ManifestError::BadLine(n))?.to_string();
            let hash = parts
                .next()
                .and_then(parse_hex)
                .ok_or(ManifestError::BadHash(n))?;
            let bytes = parts
                .next()
                .and_then(|s| s.parse::<u64>().ok())
                .ok_or(ManifestError::BadBytes(n))?;
            if parts.next().is_some() {
                return Err(ManifestError::BadLine(n));
            }
            cues.push(Cue { name, hash, bytes });
        }
        Ok(Self { cues })
    }

    /// 序列化成文本。
    #[must_use]
    pub fn to_text(&self) -> String {
        let mut out = String::from("# yue bank v1\n");
        for c in &self.cues {
            out.push_str(&format!("cue {} {} {}\n", c.name, hex(&c.hash), c.bytes));
        }
        out
    }

    /// 不同哈希的数量。
    #[must_use]
    pub fn unique_hashes(&self) -> usize {
        self.cues
            .iter()
            .map(|c| c.hash)
            .collect::<HashSet<_>>()
            .len()
    }

    /// 去重率：`1 - 唯一哈希/总数`，0 表示没有重复。
    #[must_use]
    pub fn dedup_ratio(&self) -> f64 {
        if self.cues.is_empty() {
            0.0
        } else {
            1.0 - self.unique_hashes() as f64 / self.cues.len() as f64
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sha256_nist_vectors() {
        assert_eq!(
            hex(&sha256(b"")),
            "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
        );
        assert_eq!(
            hex(&sha256(b"abc")),
            "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
        );
        assert_eq!(
            hex(&sha256(
                b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"
            )),
            "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
        );
    }

    #[test]
    fn hash_changes_with_content() {
        assert_ne!(sha256(b"a"), sha256(b"b"));
        assert_eq!(sha256(b"same"), sha256(b"same"));
    }

    #[test]
    fn hex_roundtrip() {
        let h = sha256(b"yue");
        assert_eq!(parse_hex(&hex(&h)), Some(h));
        assert_eq!(parse_hex("xyz"), None);
    }

    #[test]
    fn manifest_roundtrip() {
        let m = Manifest {
            cues: vec![
                Cue {
                    name: "ui/click".into(),
                    hash: sha256(b"click"),
                    bytes: 12,
                },
                Cue {
                    name: "ui/hover".into(),
                    hash: sha256(b"hover"),
                    bytes: 34,
                },
            ],
        };
        let text = m.to_text();
        let back = Manifest::parse(&text).unwrap();
        assert_eq!(back, m);
    }

    #[test]
    fn manifest_rejects_bad_lines() {
        assert_eq!(
            Manifest::parse("cue broken 12").unwrap_err(),
            ManifestError::BadHash(1)
        );
        assert_eq!(
            Manifest::parse("nope x y z").unwrap_err(),
            ManifestError::BadLine(1)
        );
        assert_eq!(
            Manifest::parse("cue ok 0000 12").unwrap_err(),
            ManifestError::BadHash(1)
        );
    }

    #[test]
    fn dedup_counts_repeated_content() {
        let h = sha256(b"same");
        let m = Manifest {
            cues: vec![
                Cue {
                    name: "a".into(),
                    hash: h,
                    bytes: 1,
                },
                Cue {
                    name: "b".into(),
                    hash: h,
                    bytes: 1,
                },
                Cue {
                    name: "c".into(),
                    hash: sha256(b"other"),
                    bytes: 1,
                },
            ],
        };
        assert_eq!(m.unique_hashes(), 2);
        assert!((m.dedup_ratio() - 1.0 / 3.0).abs() < 1e-9);
    }
}
