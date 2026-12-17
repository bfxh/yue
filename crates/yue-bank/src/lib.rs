//! 资产库：内容寻址（SHA-256）、文本 manifest 与本地 CAS。
//!
//! 这里刻意不引第三方哈希库：SHA-256 自带实现、带 NIST 测试向量。
//! 生产版会换 BLAKE3 + CDC 分块（路线图见 README 的 M1），
//! 但「身份是内容哈希」这条契约从 M0 就成立。

#![forbid(unsafe_code)]
#![warn(missing_docs)]

pub mod remote;
pub mod store;

pub use remote::{
    HttpRemote, ObjectBackend, PullOutcome, PushOutcome, RemoteError, RemoteStore, TransferReport,
    DEFAULT_HTTP_TIMEOUT, DEFAULT_MAX_BODY_BYTES,
};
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

/// 流式 SHA-256 状态：不分配内部缓冲，可对任意分块顺序调用 [`Sha256::update`]。
#[derive(Clone, Debug)]
pub struct Sha256 {
    state: [u32; 8],
    buf: [u8; 64],
    buf_len: usize,
    total_len: u64,
}

impl Sha256 {
    /// 初始状态。
    #[must_use]
    pub fn new() -> Self {
        Self {
            state: H0,
            buf: [0u8; 64],
            buf_len: 0,
            total_len: 0,
        }
    }

    /// 追加一段输入字节。分块方式不影响最终摘要。
    pub fn update(&mut self, mut data: &[u8]) {
        self.total_len = self.total_len.wrapping_add(data.len() as u64);
        if self.buf_len > 0 {
            let take = (64 - self.buf_len).min(data.len());
            self.buf[self.buf_len..self.buf_len + take].copy_from_slice(&data[..take]);
            self.buf_len += take;
            data = &data[take..];
            if self.buf_len == 64 {
                let block = self.buf;
                compress(&mut self.state, &block);
                self.buf_len = 0;
            }
        }
        while data.len() >= 64 {
            let (block, rest) = data.split_at(64);
            compress(&mut self.state, block);
            data = rest;
        }
        if !data.is_empty() {
            self.buf[..data.len()].copy_from_slice(data);
            self.buf_len = data.len();
        }
    }

    /// 完成填充并输出摘要；消耗状态，不能继续追加。
    #[must_use]
    pub fn finalize(mut self) -> [u8; 32] {
        let bit_len = self.total_len.wrapping_mul(8);
        self.buf[self.buf_len] = 0x80;
        self.buf_len += 1;
        if self.buf_len > 56 {
            for b in &mut self.buf[self.buf_len..64] {
                *b = 0;
            }
            let block = self.buf;
            compress(&mut self.state, &block);
            self.buf_len = 0;
        }
        for b in &mut self.buf[self.buf_len..56] {
            *b = 0;
        }
        self.buf[56..64].copy_from_slice(&bit_len.to_be_bytes());
        let block = self.buf;
        compress(&mut self.state, &block);
        let mut out = [0u8; 32];
        for (i, v) in self.state.iter().enumerate() {
            out[i * 4..i * 4 + 4].copy_from_slice(&v.to_be_bytes());
        }
        out
    }
}

impl Default for Sha256 {
    fn default() -> Self {
        Self::new()
    }
}

/// SHA-256（一次性接口）。
#[must_use]
pub fn sha256(data: &[u8]) -> [u8; 32] {
    let mut h = Sha256::new();
    h.update(data);
    h.finalize()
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

/// 解析 64 位十六进制。按字节解析，非 ASCII 输入直接返回 `None`，不会做字符串切片。
#[must_use]
pub fn parse_hex(s: &str) -> Option<[u8; 32]> {
    let bytes = s.as_bytes();
    if bytes.len() != 64 {
        return None;
    }
    let mut out = [0u8; 32];
    for i in 0..32 {
        let hi = hex_nibble(bytes[i * 2])?;
        let lo = hex_nibble(bytes[i * 2 + 1])?;
        out[i] = (hi << 4) | lo;
    }
    Some(out)
}

fn hex_nibble(byte: u8) -> Option<u8> {
    match byte {
        b'0'..=b'9' => Some(byte - b'0'),
        b'a'..=b'f' => Some(byte - b'a' + 10),
        b'A'..=b'F' => Some(byte - b'A' + 10),
        _ => None,
    }
}

/// SHA-256 分块宽度（HMAC 的块大小）。
pub const SHA256_BLOCK_SIZE: usize = 64;
/// HMAC-SHA256 标签字节数。
pub const HMAC_TAG_LEN: usize = 32;

/// HMAC-SHA256（RFC 2104）。密钥超过 64 字节时先哈希；计算过程零堆分配。
#[must_use]
pub fn hmac_sha256(key: &[u8], message: &[u8]) -> [u8; HMAC_TAG_LEN] {
    let mut block = [0u8; SHA256_BLOCK_SIZE];
    if key.len() > SHA256_BLOCK_SIZE {
        block[..32].copy_from_slice(&sha256(key));
    } else {
        block[..key.len()].copy_from_slice(key);
    }
    let mut ipad = [0u8; SHA256_BLOCK_SIZE];
    let mut opad = [0u8; SHA256_BLOCK_SIZE];
    for i in 0..SHA256_BLOCK_SIZE {
        ipad[i] = block[i] ^ 0x36;
        opad[i] = block[i] ^ 0x5c;
    }
    let mut inner = Sha256::new();
    inner.update(&ipad);
    inner.update(message);
    let inner_hash = inner.finalize();
    let mut outer = Sha256::new();
    outer.update(&opad);
    outer.update(&inner_hash);
    outer.finalize()
}

/// 校验 HMAC-SHA256 标签：按固定 32 字节做常数时间比较（不因首个不同字节提前返回）。
#[must_use]
pub fn verify_hmac_sha256(key: &[u8], message: &[u8], tag: &[u8; HMAC_TAG_LEN]) -> bool {
    let expected = hmac_sha256(key, message);
    let mut diff = 0u8;
    for i in 0..HMAC_TAG_LEN {
        diff |= expected[i] ^ tag[i];
    }
    diff == 0
}

/// 清单签名的域分隔前缀（避免与其他使用同一密钥的 HMAC 协议混用）。
pub const MANIFEST_SIG_DOMAIN: &[u8] = b"yue.manifest.v1\n";

/// 清单签名的文本格式头。
pub const MANIFEST_SIG_HEADER: &str = "yue-manifest-signature-v1";

/// 清单签名错误。
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SignatureError {
    /// 空密钥（拒绝，避免把无密钥当成有效认证）。
    EmptyKey,
    /// key id 为空、超过 64 字节或含非可见 ASCII 字符。
    BadKeyId,
    /// 首行不是 [`MANIFEST_SIG_HEADER`]。
    BadHeader,
    /// 缺少 `key-id ` 行或 key id 非法。
    BadKeyIdLine,
    /// 缺少 `tag ` 行或标签不是 64 位十六进制。
    BadTag,
    /// 缺少必需行。
    MissingLine,
    /// 末行之后还有多余内容。
    ExtraLine,
    /// 待签名/验证的清单包含无法安全序列化的 Cue（空名、空白、控制字符、超长行或 Cue 超限）。
    BadManifest,
}

impl fmt::Display for SignatureError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::EmptyKey => f.write_str("manifest signature key is empty"),
            Self::BadKeyId => f.write_str("manifest signature key id is invalid"),
            Self::BadHeader => f.write_str("bad manifest signature header"),
            Self::BadKeyIdLine => f.write_str("bad manifest signature key-id line"),
            Self::BadTag => f.write_str("bad manifest signature tag"),
            Self::MissingLine => f.write_str("manifest signature is truncated"),
            Self::ExtraLine => f.write_str("manifest signature has trailing content"),
            Self::BadManifest => f.write_str("manifest cannot be serialized safely"),
        }
    }
}

impl std::error::Error for SignatureError {}

fn valid_key_id(key_id: &str) -> bool {
    !key_id.is_empty()
        && key_id.len() <= 64
        && key_id
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'.' | b'_' | b'-' | b':' | b'/'))
}

fn signature_message(key_id: &str, canonical: &str) -> Vec<u8> {
    let mut message =
        Vec::with_capacity(MANIFEST_SIG_DOMAIN.len() + key_id.len() + 1 + canonical.len());
    message.extend_from_slice(MANIFEST_SIG_DOMAIN);
    message.extend_from_slice(key_id.as_bytes());
    message.push(b'\n');
    message.extend_from_slice(canonical.as_bytes());
    message
}

/// 清单的分离式 HMAC-SHA256 签名（对称密钥）。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ManifestSignature {
    /// 密钥标识（非秘密，用于选择验证密钥）。
    pub key_id: String,
    /// HMAC-SHA256 标签。
    pub tag: [u8; HMAC_TAG_LEN],
}

impl ManifestSignature {
    /// 对清单的规范文本 [`Manifest::to_text`] 签名（前加域分隔前缀）。
    ///
    /// 空密钥返回 [`SignatureError::EmptyKey`]；`key_id` 为空、超长或含空白/控制字符
    /// 返回 [`SignatureError::BadKeyId`]。
    ///
    /// # Errors
    ///
    /// 密钥或 key id 非法。
    pub fn sign(
        key_id: impl Into<String>,
        key: &[u8],
        manifest: &Manifest,
    ) -> Result<Self, SignatureError> {
        if key.is_empty() {
            return Err(SignatureError::EmptyKey);
        }
        let key_id = key_id.into();
        if !valid_key_id(&key_id) {
            return Err(SignatureError::BadKeyId);
        }
        let canonical = manifest
            .try_to_text()
            .map_err(|_| SignatureError::BadManifest)?;
        let message = signature_message(&key_id, &canonical);
        Ok(Self {
            key_id,
            tag: hmac_sha256(key, &message),
        })
    }

    /// 验证签名是否匹配该清单与密钥；空密钥、非法 key id 一律返回 `false`。
    #[must_use]
    pub fn verify(&self, key: &[u8], manifest: &Manifest) -> bool {
        if key.is_empty() || !valid_key_id(&self.key_id) {
            return false;
        }
        let Ok(canonical) = manifest.try_to_text() else {
            return false;
        };
        let message = signature_message(&self.key_id, &canonical);
        verify_hmac_sha256(key, &message, &self.tag)
    }

    /// 序列化为三行文本（末尾带换行）。
    ///
    /// `key_id` 非法（为空、超长或含空白/控制字符）时返回空串，避免向日志或
    /// 清单文本注入额外行；需要区分错误时用 [`Self::try_to_text`]。
    #[must_use]
    pub fn to_text(&self) -> String {
        self.try_to_text().unwrap_or_default()
    }

    /// 校验 `key_id` 后序列化为三行文本（末尾带换行）。
    ///
    /// # Errors
    ///
    /// `key_id` 非法时返回 [`SignatureError::BadKeyId`]。
    pub fn try_to_text(&self) -> Result<String, SignatureError> {
        if !valid_key_id(&self.key_id) {
            return Err(SignatureError::BadKeyId);
        }
        Ok(format!(
            "{MANIFEST_SIG_HEADER}\nkey-id {}\ntag {}\n",
            self.key_id,
            hex(&self.tag)
        ))
    }

    /// 解析三行签名文本；未知版本、非法字段与多余内容都拒绝。
    ///
    /// # Errors
    ///
    /// 文本不符合签名格式。
    pub fn parse(text: &str) -> Result<Self, SignatureError> {
        let mut lines = text.lines();
        if lines.next() != Some(MANIFEST_SIG_HEADER) {
            return Err(SignatureError::BadHeader);
        }
        let key_line = lines.next().ok_or(SignatureError::MissingLine)?;
        let key_id = key_line
            .strip_prefix("key-id ")
            .ok_or(SignatureError::BadKeyIdLine)?;
        if !valid_key_id(key_id) {
            return Err(SignatureError::BadKeyId);
        }
        let tag_line = lines.next().ok_or(SignatureError::MissingLine)?;
        let tag_hex = tag_line
            .strip_prefix("tag ")
            .ok_or(SignatureError::BadTag)?;
        let tag = parse_hex(tag_hex).ok_or(SignatureError::BadTag)?;
        if lines.next().is_some() {
            return Err(SignatureError::ExtraLine);
        }
        Ok(Self {
            key_id: key_id.to_string(),
            tag,
        })
    }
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

/// 单条 manifest 行允许的最大字节数（4096）。
pub const MAX_MANIFEST_LINE_BYTES: usize = 4096;
/// manifest 允许的最大 Cue 条数（100,000）。
pub const MAX_MANIFEST_CUES: usize = 100_000;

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
            if line.len() > MAX_MANIFEST_LINE_BYTES {
                return Err(ManifestError::BadLine(n));
            }
            let line = line.trim();
            if line.is_empty() || line.starts_with('#') {
                continue;
            }
            let mut parts = line.split_whitespace();
            if parts.next() != Some("cue") {
                return Err(ManifestError::BadLine(n));
            }
            let name = parts.next().ok_or(ManifestError::BadLine(n))?;
            if name.chars().any(char::is_control) {
                return Err(ManifestError::BadLine(n));
            }
            let name = name.to_string();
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
            if cues.len() >= MAX_MANIFEST_CUES {
                return Err(ManifestError::BadLine(n));
            }
            cues.push(Cue { name, hash, bytes });
        }
        Ok(Self { cues })
    }

    /// 序列化成文本。
    ///
    /// 先按 [`Self::try_to_text`] 校验；程序化构造的清单若含非法 Cue 名
    ///（空名、空白、控制字符、超长行）或 Cue 超限，返回空串以避免注入
    /// 额外行；需要区分错误时用 [`Self::try_to_text`]。
    #[must_use]
    pub fn to_text(&self) -> String {
        self.try_to_text().unwrap_or_default()
    }

    /// 校验并能安全往返解析地序列化成文本。
    ///
    /// # Errors
    ///
    /// Cue 数量超过 [`MAX_MANIFEST_CUES`]、Cue 名为空/含空白或控制字符、
    /// 或单行超过 [`MAX_MANIFEST_LINE_BYTES`] 时返回对应行号的
    /// [`ManifestError::BadLine`]。
    pub fn try_to_text(&self) -> Result<String, ManifestError> {
        if self.cues.len() > MAX_MANIFEST_CUES {
            return Err(ManifestError::BadLine(MAX_MANIFEST_CUES + 1));
        }
        let mut out = String::from("# yue bank v1\n");
        for (i, c) in self.cues.iter().enumerate() {
            let line_no = i + 1;
            if c.name.is_empty()
                || c.name
                    .chars()
                    .any(|ch| ch.is_whitespace() || ch.is_control())
                || c.name.len() > MAX_MANIFEST_LINE_BYTES
            {
                return Err(ManifestError::BadLine(line_no));
            }
            let line = format!("cue {} {} {}\n", c.name, hex(&c.hash), c.bytes);
            if line.len() > MAX_MANIFEST_LINE_BYTES {
                return Err(ManifestError::BadLine(line_no));
            }
            out.push_str(&line);
        }
        Ok(out)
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
        let uppercase = "AB".repeat(32);
        assert_eq!(parse_hex(&uppercase), Some([0xAB; 32]));
    }

    #[test]
    fn parse_hex_rejects_non_ascii_without_slicing_panic() {
        for pad in 0..4 {
            let mut euro = "0".repeat(pad);
            euro.push('€');
            euro.push_str(&"0".repeat(64 - pad - 3));
            assert_eq!(euro.len(), 64);
            assert_eq!(parse_hex(&euro), None, "pad {pad}");
            let mut e_acute = "0".repeat(pad);
            e_acute.push('é');
            e_acute.push_str(&"0".repeat(64 - pad - 2));
            assert_eq!(e_acute.len(), 64);
            assert_eq!(parse_hex(&e_acute), None, "pad {pad}");
        }
        let mut non_hex = "0".repeat(63);
        non_hex.push('g');
        assert_eq!(parse_hex(&non_hex), None);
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
    fn manifest_rejects_overlong_lines_control_names_and_excess_cues() {
        let h = hex(&sha256(b"x"));
        let long_name = "a".repeat(MAX_MANIFEST_LINE_BYTES);
        let long_line = format!("cue {long_name} {h} 1\n");
        assert_eq!(Manifest::parse(&long_line), Err(ManifestError::BadLine(1)));

        let control = format!("cue bad\u{1b}name {h} 1\n");
        assert_eq!(Manifest::parse(&control), Err(ManifestError::BadLine(1)));

        let mut many = String::new();
        for _ in 0..=MAX_MANIFEST_CUES {
            many.push_str(&format!("cue a {h} 0\n"));
        }
        assert_eq!(
            Manifest::parse(&many),
            Err(ManifestError::BadLine(MAX_MANIFEST_CUES + 1))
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

    #[test]
    fn sha256_streaming_matches_one_shot_for_arbitrary_chunks() {
        for len in 0..=200usize {
            let data: Vec<u8> = (0..len).map(|i| (i * 37 + 11) as u8).collect();
            let want = sha256(&data);
            for chunk in [1usize, 7, 55, 63, 64, 65, 130] {
                let mut h = Sha256::new();
                for part in data.chunks(chunk) {
                    h.update(part);
                }
                assert_eq!(h.finalize(), want, "len {len} chunk {chunk}");
            }
        }
        let mut h = Sha256::default();
        h.update(b"");
        assert_eq!(h.finalize(), sha256(b""));
    }

    #[test]
    fn hmac_sha256_rfc4231_vectors() {
        let cases: [(&[u8], &[u8], &str); 6] = [
            (
                &[0x0b; 20],
                b"Hi There",
                "b0344c61d8db38535ca8afceaf0bf12b881dc200c9833da726e9376c2e32cff7",
            ),
            (
                b"Jefe",
                b"what do ya want for nothing?",
                "5bdcc146bf60754e6a042426089575c75a003f089d2739839dec58b964ec3843",
            ),
            (
                &[0xaa; 20],
                &[0xdd; 50],
                "773ea91e36800e46854db8ebd09181a72959098b3ef8c122d9635514ced565fe",
            ),
            (
                &[
                    0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08, 0x09, 0x0a, 0x0b, 0x0c, 0x0d,
                    0x0e, 0x0f, 0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17, 0x18, 0x19,
                ],
                &[0xcd; 50],
                "82558a389a443c0ea4cc819899f2083a85f0faa3e578f8077a2e3ff46729665b",
            ),
            (
                &[0xaa; 131],
                b"Test Using Larger Than Block-Size Key - Hash Key First",
                "60e431591ee0b67f0d8a26aacbf5b77f8e0bc6213728c5140546040f0ee37f54",
            ),
            (
                &[0xaa; 131],
                b"This is a test using a larger than block-size key and a larger than block-size data. The key needs to be hashed before being used by the HMAC algorithm.",
                "9b09ffa71b942fcb27635fbcd5b0e944bfdc63644f0713938a7f51535c3a35e2",
            ),
        ];
        for (i, (key, msg, want)) in cases.iter().enumerate() {
            assert_eq!(hex(&hmac_sha256(key, msg)), *want, "case {i}");
        }
    }

    #[test]
    fn hmac_verify_rejects_tampered_tag_and_message() {
        let key = b"yue-secret";
        let msg = b"manifest bytes";
        let tag = hmac_sha256(key, msg);
        assert!(verify_hmac_sha256(key, msg, &tag));
        let mut bad_tag = tag;
        bad_tag[31] ^= 1;
        assert!(!verify_hmac_sha256(key, msg, &bad_tag));
        let mut bad_head = tag;
        bad_head[0] ^= 0x80;
        assert!(!verify_hmac_sha256(key, msg, &bad_head));
        assert!(!verify_hmac_sha256(key, b"manifest bytez", &tag));
        assert!(!verify_hmac_sha256(b"other-key", msg, &tag));
    }

    #[test]
    fn manifest_signature_roundtrip_and_tamper_detection() {
        let manifest = Manifest {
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
        let key = b"0123456789abcdef";
        let sig = ManifestSignature::sign("release-2026", key, &manifest).unwrap();
        assert!(sig.verify(key, &manifest));
        let text = sig.to_text();
        assert!(text.starts_with("yue-manifest-signature-v1\n"));
        let parsed = ManifestSignature::parse(&text).unwrap();
        assert_eq!(parsed, sig);
        assert!(parsed.verify(key, &manifest));

        let mut changed = manifest.clone();
        changed.cues[0].bytes += 1;
        assert!(!sig.verify(key, &changed));
        let mut renamed = manifest.clone();
        renamed.cues[1].name = "ui/other".into();
        assert!(!sig.verify(key, &renamed));
        assert!(!sig.verify(b"wrong-key", &manifest));
        let mut swapped = sig.clone();
        swapped.key_id = "other-key-id".into();
        assert!(!swapped.verify(key, &manifest));
        let mut bad_tag = sig.clone();
        bad_tag.tag[0] ^= 1;
        assert!(!bad_tag.verify(key, &manifest));

        // 重新解析规范文本得到相同清单，仍可通过验证。
        let reparsed = Manifest::parse(&manifest.to_text()).unwrap();
        assert!(sig.verify(key, &reparsed));
    }

    #[test]
    fn manifest_signature_validation_errors() {
        let manifest = Manifest::default();
        assert_eq!(
            ManifestSignature::sign("id", b"", &manifest).unwrap_err(),
            SignatureError::EmptyKey
        );
        for bad in ["", "has space", "bad\nline"] {
            assert_eq!(
                ManifestSignature::sign(bad, b"k", &manifest).unwrap_err(),
                SignatureError::BadKeyId
            );
        }
        let sig = ManifestSignature::sign("ok_1", b"k", &manifest).unwrap();
        let text = sig.to_text();
        assert_eq!(
            ManifestSignature::parse("nope\n").unwrap_err(),
            SignatureError::BadHeader
        );
        assert_eq!(
            ManifestSignature::parse("yue-manifest-signature-v1\n").unwrap_err(),
            SignatureError::MissingLine
        );
        assert_eq!(
            ManifestSignature::parse("yue-manifest-signature-v1\nkey-id \ntag 00\n").unwrap_err(),
            SignatureError::BadKeyId
        );
        assert_eq!(
            ManifestSignature::parse("yue-manifest-signature-v1\nkey-id ok\ntag ff\n").unwrap_err(),
            SignatureError::BadTag
        );
        let non_ascii_tag = format!(
            "yue-manifest-signature-v1\nkey-id ok\ntag €{}\n",
            "0".repeat(61)
        );
        assert_eq!(
            ManifestSignature::parse(&non_ascii_tag).unwrap_err(),
            SignatureError::BadTag
        );
        let mut extra = text.clone();
        extra.push_str("extra\n");
        assert_eq!(
            ManifestSignature::parse(&extra).unwrap_err(),
            SignatureError::ExtraLine
        );
        assert!(!sig.verify(b"", &manifest));
    }

    #[test]
    fn manifest_and_signature_serialization_reject_injection() {
        let h = sha256(b"x");
        let bad = Manifest {
            cues: vec![Cue {
                name: "evil\n# injected".into(),
                hash: h,
                bytes: 1,
            }],
        };
        assert_eq!(bad.to_text(), "");
        assert_eq!(bad.try_to_text(), Err(ManifestError::BadLine(1)));
        assert_eq!(
            ManifestSignature::sign("key-1", b"secret", &bad),
            Err(SignatureError::BadManifest)
        );
        let bad_sig = ManifestSignature {
            key_id: "bad\nkey-id injected".into(),
            tag: [7u8; HMAC_TAG_LEN],
        };
        assert_eq!(bad_sig.to_text(), "");
        assert_eq!(bad_sig.try_to_text(), Err(SignatureError::BadKeyId));
        assert!(!bad_sig.verify(b"secret", &Manifest::default()));

        let good = Manifest {
            cues: vec![Cue {
                name: "ui/click".into(),
                hash: h,
                bytes: 1,
            }],
        };
        let text = good.to_text();
        assert_eq!(Manifest::parse(&text), Ok(good.clone()));
        let sig = ManifestSignature::sign("key-1", b"secret", &good).unwrap();
        assert_eq!(ManifestSignature::parse(&sig.to_text()), Ok(sig.clone()));
        assert_eq!(sig.try_to_text(), Ok(sig.to_text()));
        assert!(sig.verify(b"secret", &good));
    }
}
