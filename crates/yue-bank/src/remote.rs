//! 远端对象存储：传输抽象、带完整性校验的推拉，以及纯 HTTP/1.1 后端。
//!
//! [`RemoteStore`] 只相信“按哈希取回的字节重新计算 SHA-256 后仍等于该哈希”；
//! [`ObjectBackend`] 只是传输层，可以是 HTTP 对象存储、共享目录适配器或测试用
//! 内存实现。HTTP 后端只用标准库 TCP，不引入第三方运行时依赖；它是明文
//! HTTP/1.1，不提供 TLS、重定向、分块传输或完整鉴权协议，只能用于本机/可信
//! 内网，或由本地 TLS 终结代理接入的存储。

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::io::{self, BufRead, BufReader, Read, Write};
use std::net::{TcpStream, ToSocketAddrs};
use std::time::Duration;

use crate::store::{LocalStore, StoreError};
use crate::{hex, sha256, Manifest};

/// 默认的 HTTP 连接与读写超时。
pub const DEFAULT_HTTP_TIMEOUT: Duration = Duration::from_secs(10);
/// 默认允许的单个对象响应体上限（64 MiB）。
pub const DEFAULT_MAX_BODY_BYTES: usize = 64 * 1024 * 1024;
const MAX_HEADER_BYTES: usize = 64 * 1024;

/// 远端对象存储错误。
#[derive(Debug)]
pub enum RemoteError {
    /// 本地 CAS 操作失败。
    Local(StoreError),
    /// 网络或 I/O 错误。
    Io(io::Error),
    /// 远端对象不存在。
    NotFound([u8; 32]),
    /// 远端返回的字节与请求的内容哈希不一致。
    Corrupt {
        /// 请求的哈希。
        expected: [u8; 32],
        /// 实际收到字节的哈希。
        actual: [u8; 32],
    },
    /// 远端对象字节数与清单记录不一致。
    SizeMismatch {
        /// 对象哈希。
        hash: [u8; 32],
        /// 清单记录的字节数。
        expected: u64,
        /// 远端对象的实际字节数。
        actual: u64,
    },
    /// 后端返回了非成功状态（含 HTTP 状态码）。
    Backend(String),
    /// HTTP 响应格式错误，或使用了未实现的特性（如 chunked）。
    Protocol(String),
    /// 地址、前缀或令牌配置非法。
    Config(String),
    /// 响应体超过配置的上限。
    TooLarge {
        /// 允许的最大字节数。
        limit: usize,
        /// 响应声明的字节数。
        actual: usize,
    },
}

impl fmt::Display for RemoteError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Local(e) => write!(f, "local store error: {e}"),
            Self::Io(e) => write!(f, "remote io error: {e}"),
            Self::NotFound(h) => write!(f, "remote object not found: {}", hex(h)),
            Self::Corrupt { expected, actual } => write!(
                f,
                "remote object corrupt: expected {}, got {}",
                hex(expected),
                hex(actual)
            ),
            Self::SizeMismatch {
                hash,
                expected,
                actual,
            } => write!(
                f,
                "remote object {} size mismatch: manifest says {expected}, got {actual}",
                hex(hash)
            ),
            Self::Backend(msg) => write!(f, "remote backend error: {msg}"),
            Self::Protocol(msg) => write!(f, "remote protocol error: {msg}"),
            Self::Config(msg) => write!(f, "remote config error: {msg}"),
            Self::TooLarge { limit, actual } => {
                write!(f, "remote body too large: limit {limit}, got {actual}")
            }
        }
    }
}

impl std::error::Error for RemoteError {}

impl From<StoreError> for RemoteError {
    fn from(e: StoreError) -> Self {
        Self::Local(e)
    }
}

impl From<io::Error> for RemoteError {
    fn from(e: io::Error) -> Self {
        Self::Io(e)
    }
}

/// 单个对象的推送结果。
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PushOutcome {
    /// 已上传。
    Uploaded {
        /// 上传的字节数。
        bytes: u64,
    },
    /// 远端已经存在该哈希，跳过上传。
    AlreadyRemote,
}

/// 单个对象的拉取结果。
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PullOutcome {
    /// 已下载并写入本地 CAS。
    Downloaded {
        /// 下载的字节数。
        bytes: u64,
    },
    /// 本地已经有该哈希且校验通过，跳过下载。
    AlreadyLocal,
}

/// 清单批量传输报告。
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct TransferReport {
    /// 清单中去重后的对象数。
    pub objects: usize,
    /// 实际传输的对象数。
    pub transferred: usize,
    /// 因目标端已存在而跳过的对象数。
    pub skipped: usize,
    /// 实际传输的字节数。
    pub bytes: u64,
}

/// 只按内容哈希存取不可变字节的远端后端。
///
/// 实现只负责传输原始字节，不在传输层验证哈希；[`RemoteStore`] 在拉取后重新
/// 计算 SHA-256，只把校验通过的字节写入本地 CAS。`put` 实现应尽量保持
/// “不覆盖已存在的不同内容”的语义。
pub trait ObjectBackend {
    /// 取回对象原始字节；不存在返回 `Ok(None)`。
    ///
    /// # Errors
    ///
    /// 传输或协议错误。
    fn get(&self, hash: &[u8; 32]) -> Result<Option<Vec<u8>>, RemoteError>;

    /// 查询对象是否存在（不验证内容）。
    ///
    /// # Errors
    ///
    /// 传输或协议错误。
    fn contains(&self, hash: &[u8; 32]) -> Result<bool, RemoteError>;

    /// 上传对象字节。
    ///
    /// # Errors
    ///
    /// 传输、协议或后端状态错误。
    fn put(&self, hash: &[u8; 32], bytes: &[u8]) -> Result<(), RemoteError>;
}

/// 带完整性校验的远端对象存储客户端。
#[derive(Clone, Debug)]
pub struct RemoteStore<B> {
    backend: B,
}

impl<B: ObjectBackend> RemoteStore<B> {
    /// 包装一个后端。
    pub fn new(backend: B) -> Self {
        Self { backend }
    }

    /// 底层后端引用。
    pub fn backend(&self) -> &B {
        &self.backend
    }

    /// 远端是否声称存在某个对象（不下载、不校验内容）。
    ///
    /// # Errors
    ///
    /// 后端传输或协议错误。
    pub fn contains(&self, hash: &[u8; 32]) -> Result<bool, RemoteError> {
        self.backend.contains(hash)
    }

    /// 把本地一个已校验对象推到远端。
    ///
    /// 本地对象必须先通过 [`LocalStore::get`] 的哈希校验；远端已存在时不上传，
    /// 也不覆盖远端内容。
    ///
    /// # Errors
    ///
    /// 本地对象缺失/损坏，或远端传输错误。
    pub fn push_object(
        &self,
        local: &LocalStore,
        hash: &[u8; 32],
    ) -> Result<PushOutcome, RemoteError> {
        let bytes = local.get(hash)?;
        if self.backend.contains(hash)? {
            return Ok(PushOutcome::AlreadyRemote);
        }
        self.backend.put(hash, &bytes)?;
        Ok(PushOutcome::Uploaded {
            bytes: bytes.len() as u64,
        })
    }

    /// 确保本地拥有远端某个对象。
    ///
    /// 本地已有且校验通过时跳过网络；否则下载、重新计算 SHA-256，确认一致后
    /// 才写入本地 CAS（因此损坏的远端字节不会污染本地）。
    ///
    /// # Errors
    ///
    /// 远端缺失/损坏、本地已有对象损坏，或网络错误。
    pub fn pull_object(
        &self,
        local: &LocalStore,
        hash: &[u8; 32],
    ) -> Result<PullOutcome, RemoteError> {
        if local.contains(hash)? {
            let _ = local.verify_object(hash)?;
            return Ok(PullOutcome::AlreadyLocal);
        }
        let bytes = self
            .backend
            .get(hash)?
            .ok_or(RemoteError::NotFound(*hash))?;
        let actual = sha256(&bytes);
        if actual != *hash {
            return Err(RemoteError::Corrupt {
                expected: *hash,
                actual,
            });
        }
        let n = bytes.len() as u64;
        local.put(&bytes)?;
        Ok(PullOutcome::Downloaded { bytes: n })
    }

    /// 把清单引用的所有对象（按哈希去重）从本地推到远端。
    ///
    /// 推送前先做完整的本地清单校验（存在、哈希、字节数）；任何一项失败都不会
    /// 开始上传。
    ///
    /// # Errors
    ///
    /// 本地清单校验失败，或远端传输错误。
    pub fn push_manifest(
        &self,
        local: &LocalStore,
        manifest: &Manifest,
    ) -> Result<TransferReport, RemoteError> {
        local.verify_manifest(manifest)?;
        let mut seen = BTreeSet::new();
        let mut report = TransferReport::default();
        for cue in &manifest.cues {
            if !seen.insert(cue.hash) {
                continue;
            }
            report.objects += 1;
            match self.push_object(local, &cue.hash)? {
                PushOutcome::Uploaded { bytes } => {
                    report.transferred += 1;
                    report.bytes += bytes;
                }
                PushOutcome::AlreadyRemote => report.skipped += 1,
            }
        }
        Ok(report)
    }

    /// 把清单引用的所有对象（按哈希去重）从远端拉到本地，并在结束后再次核对
    /// 清单的哈希与字节数。
    ///
    /// # Errors
    ///
    /// 远端缺失/损坏、本地对象损坏、清单字节数不一致或网络错误。
    pub fn pull_manifest(
        &self,
        local: &LocalStore,
        manifest: &Manifest,
    ) -> Result<TransferReport, RemoteError> {
        let mut seen = BTreeSet::new();
        let mut report = TransferReport::default();
        for cue in &manifest.cues {
            if !seen.insert(cue.hash) {
                continue;
            }
            report.objects += 1;
            match self.pull_object(local, &cue.hash)? {
                PullOutcome::Downloaded { bytes } => {
                    report.transferred += 1;
                    report.bytes += bytes;
                }
                PullOutcome::AlreadyLocal => report.skipped += 1,
            }
        }
        local.verify_manifest(manifest)?;
        Ok(report)
    }

    /// 校验远端上的清单：每个唯一对象都存在、哈希正确、字节数与每条 Cue 一致。
    ///
    /// 返回所有唯一对象的字节数之和。
    ///
    /// # Errors
    ///
    /// 远端缺失/损坏、字节数不一致或网络错误。
    pub fn verify_remote_manifest(&self, manifest: &Manifest) -> Result<u64, RemoteError> {
        let mut sizes: BTreeMap<[u8; 32], u64> = BTreeMap::new();
        for cue in &manifest.cues {
            if let Some(&size) = sizes.get(&cue.hash) {
                if size != cue.bytes {
                    return Err(RemoteError::SizeMismatch {
                        hash: cue.hash,
                        expected: cue.bytes,
                        actual: size,
                    });
                }
                continue;
            }
            let bytes = self
                .backend
                .get(&cue.hash)?
                .ok_or(RemoteError::NotFound(cue.hash))?;
            let actual = sha256(&bytes);
            if actual != cue.hash {
                return Err(RemoteError::Corrupt {
                    expected: cue.hash,
                    actual,
                });
            }
            let actual_len = bytes.len() as u64;
            if actual_len != cue.bytes {
                return Err(RemoteError::SizeMismatch {
                    hash: cue.hash,
                    expected: cue.bytes,
                    actual: actual_len,
                });
            }
            sizes.insert(cue.hash, actual_len);
        }
        Ok(sizes.values().sum())
    }
}

/// 纯 HTTP/1.1 明文对象存储后端。
///
/// 对象路径固定为 `<prefix>/objects/<哈希前 2 位>/<其余 62 位>`；使用 `GET`
/// 取对象、`HEAD` 探测存在、`PUT` 上传。只接受带 `Content-Length` 的响应，
/// 不支持 chunked、重定向或 TLS。可选 `Authorization: Bearer <token>`。
#[derive(Clone, Debug)]
pub struct HttpRemote {
    address: String,
    prefix: String,
    token: Option<String>,
    timeout: Duration,
    max_body_bytes: usize,
}

impl HttpRemote {
    /// 创建配置；`address` 是 `host:port`，`prefix` 为空、`/` 或 `/bucket` 形式。
    ///
    /// # Errors
    ///
    /// 地址或前缀含非法字符。
    pub fn new(address: impl Into<String>, prefix: impl Into<String>) -> Result<Self, RemoteError> {
        let address = address.into();
        validate_address(&address)?;
        let prefix = normalize_prefix(&prefix.into())?;
        Ok(Self {
            address,
            prefix,
            token: None,
            timeout: DEFAULT_HTTP_TIMEOUT,
            max_body_bytes: DEFAULT_MAX_BODY_BYTES,
        })
    }

    /// 设置 Bearer 令牌；必须是空串以外的可见 ASCII（不能含空白/控制字符）。
    ///
    /// # Errors
    ///
    /// 令牌为空或含非法字符。
    pub fn with_token(mut self, token: impl Into<String>) -> Result<Self, RemoteError> {
        let token = token.into();
        if token.is_empty() || !token.bytes().all(|b| b.is_ascii_graphic()) {
            return Err(RemoteError::Config(
                "token must be non-empty visible ASCII".into(),
            ));
        }
        self.token = Some(token);
        Ok(self)
    }

    /// 设置连接与读写超时。
    ///
    /// 零超时不会被传给 `TcpStream::connect_timeout`（标准库会 panic）；实际发起
    /// 连接/请求时返回 [`RemoteError::Config`]。
    #[must_use]
    pub fn with_timeout(mut self, timeout: Duration) -> Self {
        self.timeout = timeout;
        self
    }

    /// 设置单个响应体的最大字节数。
    #[must_use]
    pub fn with_max_body_bytes(mut self, max_body_bytes: usize) -> Self {
        self.max_body_bytes = max_body_bytes;
        self
    }

    /// `host:port`。
    #[must_use]
    pub fn address(&self) -> &str {
        &self.address
    }

    /// 规范化后的前缀（空串或 `/...`，无尾斜杠）。
    #[must_use]
    pub fn prefix(&self) -> &str {
        &self.prefix
    }

    fn object_path(&self, hash: &[u8; 32]) -> String {
        let id = hex(hash);
        format!("{}/objects/{}/{}", self.prefix, &id[..2], &id[2..])
    }

    fn connect(&self) -> Result<TcpStream, RemoteError> {
        if self.timeout.is_zero() {
            return Err(RemoteError::Config(
                "HTTP timeout must be greater than zero".into(),
            ));
        }
        let addrs = self.address.to_socket_addrs()?;
        let mut last: Option<io::Error> = None;
        for addr in addrs {
            match TcpStream::connect_timeout(&addr, self.timeout) {
                Ok(stream) => {
                    stream.set_read_timeout(Some(self.timeout))?;
                    stream.set_write_timeout(Some(self.timeout))?;
                    return Ok(stream);
                }
                Err(e) => last = Some(e),
            }
        }
        Err(RemoteError::Io(last.unwrap_or_else(|| {
            io::Error::new(
                io::ErrorKind::AddrNotAvailable,
                "address resolved to no socket",
            )
        })))
    }

    fn request(
        &self,
        method: &str,
        hash: &[u8; 32],
        body: Option<&[u8]>,
        read_body: bool,
    ) -> Result<HttpResponse, RemoteError> {
        let path = self.object_path(hash);
        let mut stream = self.connect()?;
        let mut head = String::with_capacity(192 + path.len());
        head.push_str(method);
        head.push(' ');
        head.push_str(&path);
        head.push_str(" HTTP/1.1\r\nHost: ");
        head.push_str(&self.address);
        head.push_str(
            "\r\nConnection: close\r\nUser-Agent: yue-bank/0.1\r\nAccept: application/octet-stream\r\n",
        );
        if let Some(token) = &self.token {
            head.push_str("Authorization: Bearer ");
            head.push_str(token);
            head.push_str("\r\n");
        }
        if let Some(bytes) = body {
            head.push_str("Content-Type: application/octet-stream\r\nContent-Length: ");
            head.push_str(&bytes.len().to_string());
            head.push_str("\r\n");
        }
        head.push_str("\r\n");
        stream.write_all(head.as_bytes())?;
        if let Some(bytes) = body {
            stream.write_all(bytes)?;
        }
        stream.flush()?;

        let mut reader = BufReader::new(stream);
        let head = read_head(&mut reader)?;
        let mut response = HttpResponse {
            head,
            body: Vec::new(),
        };
        if read_body && response.head.status == 200 {
            if response.head.chunked {
                return Err(RemoteError::Protocol(
                    "chunked transfer encoding is not supported".into(),
                ));
            }
            let len = response.head.content_length.ok_or_else(|| {
                RemoteError::Protocol("200 response is missing Content-Length".into())
            })?;
            if len > self.max_body_bytes {
                return Err(RemoteError::TooLarge {
                    limit: self.max_body_bytes,
                    actual: len,
                });
            }
            let mut buf = Vec::new();
            buf.try_reserve_exact(len).map_err(|_| {
                RemoteError::Io(io::Error::new(
                    io::ErrorKind::OutOfMemory,
                    "response body allocation failed",
                ))
            })?;
            buf.resize(len, 0);
            reader.read_exact(&mut buf).map_err(|e| {
                if e.kind() == io::ErrorKind::UnexpectedEof {
                    RemoteError::Protocol("response body is shorter than Content-Length".into())
                } else {
                    RemoteError::Io(e)
                }
            })?;
            response.body = buf;
        }
        Ok(response)
    }
}

impl ObjectBackend for HttpRemote {
    fn get(&self, hash: &[u8; 32]) -> Result<Option<Vec<u8>>, RemoteError> {
        let path = self.object_path(hash);
        let response = self.request("GET", hash, None, true)?;
        match response.head.status {
            200 => Ok(Some(response.body)),
            404 => Ok(None),
            _ => Err(status_error("GET", &path, &response.head)),
        }
    }

    fn contains(&self, hash: &[u8; 32]) -> Result<bool, RemoteError> {
        let path = self.object_path(hash);
        let response = self.request("HEAD", hash, None, false)?;
        match response.head.status {
            200 => Ok(true),
            404 => Ok(false),
            _ => Err(status_error("HEAD", &path, &response.head)),
        }
    }

    fn put(&self, hash: &[u8; 32], bytes: &[u8]) -> Result<(), RemoteError> {
        let actual = sha256(bytes);
        if actual != *hash {
            return Err(RemoteError::Corrupt {
                expected: *hash,
                actual,
            });
        }
        let path = self.object_path(hash);
        let response = self.request("PUT", hash, Some(bytes), false)?;
        match response.head.status {
            200 | 201 | 204 => Ok(()),
            _ => Err(status_error("PUT", &path, &response.head)),
        }
    }
}

struct ResponseHead {
    status: u16,
    reason: String,
    content_length: Option<usize>,
    chunked: bool,
}

struct HttpResponse {
    head: ResponseHead,
    body: Vec<u8>,
}

fn is_unsafe_log_char(c: char) -> bool {
    c.is_control()
        || matches!(
            c,
            '\u{200B}'..='\u{200F}'
                | '\u{2028}'..='\u{202E}'
                | '\u{2060}'..='\u{2069}'
                | '\u{FEFF}'
        )
}

fn strict_decimal(text: &str) -> Option<usize> {
    if text.is_empty() || !text.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    text.parse::<usize>().ok()
}

fn read_head(reader: &mut impl BufRead) -> Result<ResponseHead, RemoteError> {
    let mut buf = Vec::with_capacity(256);
    let mut byte = [0u8; 1];
    loop {
        let n = reader.read(&mut byte)?;
        if n == 0 {
            return Err(RemoteError::Protocol(
                "connection closed before response headers".into(),
            ));
        }
        buf.push(byte[0]);
        if buf.len() > MAX_HEADER_BYTES {
            return Err(RemoteError::Protocol(format!(
                "response headers exceed {MAX_HEADER_BYTES} bytes"
            )));
        }
        if buf.ends_with(b"\r\n\r\n") {
            break;
        }
    }
    let text = std::str::from_utf8(&buf)
        .map_err(|_| RemoteError::Protocol("response headers are not valid UTF-8".into()))?;
    if text
        .split("\r\n")
        .any(|line| line.chars().any(is_unsafe_log_char))
    {
        return Err(RemoteError::Protocol(
            "response headers contain control/format characters".into(),
        ));
    }
    let mut lines = text.split("\r\n");
    let status_line = lines.next().unwrap_or("");
    let mut parts = status_line.splitn(3, ' ');
    let version = parts.next().unwrap_or("");
    if !version.starts_with("HTTP/1.") {
        return Err(RemoteError::Protocol(format!(
            "unsupported HTTP version: {version}"
        )));
    }
    let status_text = parts.next().unwrap_or("");
    let status: u16 = if status_text.len() == 3 && status_text.bytes().all(|b| b.is_ascii_digit()) {
        status_text
            .parse()
            .map_err(|_| RemoteError::Protocol(format!("bad status line: {status_line}")))?
    } else {
        return Err(RemoteError::Protocol(format!(
            "bad status line: {status_line}"
        )));
    };
    let reason = parts.next().unwrap_or("").trim().to_string();
    let mut content_length = None;
    let mut chunked = false;
    for line in lines {
        if line.is_empty() {
            break;
        }
        let (name, value) = line
            .split_once(':')
            .ok_or_else(|| RemoteError::Protocol(format!("bad header line: {line}")))?;
        let value = value.trim();
        if name.eq_ignore_ascii_case("content-length") {
            let parsed = strict_decimal(value)
                .ok_or_else(|| RemoteError::Protocol(format!("bad Content-Length: {value}")))?;
            if let Some(prev) = content_length {
                if prev != parsed {
                    return Err(RemoteError::Protocol(
                        "conflicting Content-Length headers".into(),
                    ));
                }
            }
            content_length = Some(parsed);
        } else if name.eq_ignore_ascii_case("transfer-encoding")
            && value
                .to_ascii_lowercase()
                .split(',')
                .any(|t| t.trim() == "chunked")
        {
            chunked = true;
        }
    }
    Ok(ResponseHead {
        status,
        reason,
        content_length,
        chunked,
    })
}

fn status_error(method: &str, path: &str, head: &ResponseHead) -> RemoteError {
    if head.reason.is_empty() {
        RemoteError::Backend(format!("{method} {path} -> HTTP {}", head.status))
    } else {
        RemoteError::Backend(format!(
            "{method} {path} -> HTTP {} {}",
            head.status, head.reason
        ))
    }
}

fn validate_address(address: &str) -> Result<(), RemoteError> {
    if address.is_empty()
        || !address.bytes().all(|b| {
            b.is_ascii_alphanumeric() || matches!(b, b'.' | b'-' | b'_' | b':' | b'[' | b']')
        })
        || !address.contains(':')
    {
        return Err(RemoteError::Config(format!(
            "invalid host:port address: {address:?}"
        )));
    }
    Ok(())
}

fn normalize_prefix(prefix: &str) -> Result<String, RemoteError> {
    let trimmed = prefix.trim_end_matches('/');
    if trimmed.is_empty() {
        return Ok(String::new());
    }
    let with_slash = if trimmed.starts_with('/') {
        trimmed.to_string()
    } else {
        format!("/{trimmed}")
    };
    let valid_chars = with_slash
        .bytes()
        .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'/' | b'-' | b'_' | b'.' | b'~'));
    let valid_segments = with_slash
        .split('/')
        .skip(1)
        .all(|seg| !seg.is_empty() && seg != "." && seg != "..");
    if !valid_chars || !valid_segments {
        return Err(RemoteError::Config(format!(
            "invalid object path prefix: {prefix:?}"
        )));
    }
    Ok(with_slash)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{parse_hex, Cue};
    use std::collections::HashMap;
    use std::fs;
    use std::net::TcpListener;
    use std::path::PathBuf;
    use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
    use std::sync::{Arc, Mutex};
    use std::thread::{self, JoinHandle};
    use std::time::{SystemTime, UNIX_EPOCH};

    struct TempRoot {
        path: PathBuf,
    }

    impl TempRoot {
        fn new(tag: &str) -> Self {
            static SEQ: AtomicU64 = AtomicU64::new(0);
            let nanos = SystemTime::now()
                .duration_since(UNIX_EPOCH)
                .unwrap()
                .as_nanos();
            let path = std::env::temp_dir().join(format!(
                "yue-remote-{tag}-{}-{}-{nanos}",
                std::process::id(),
                SEQ.fetch_add(1, Ordering::Relaxed)
            ));
            fs::create_dir_all(&path).unwrap();
            Self { path }
        }
    }

    impl Drop for TempRoot {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.path);
        }
    }

    #[derive(Default)]
    struct ServerState {
        objects: HashMap<String, Vec<u8>>,
        token: Option<String>,
        puts: usize,
        gets: usize,
    }

    struct MockServer {
        addr: String,
        state: Arc<Mutex<ServerState>>,
        stop: Arc<AtomicBool>,
        join: Option<JoinHandle<()>>,
    }

    impl MockServer {
        fn start(token: Option<&str>) -> Self {
            let listener = TcpListener::bind("127.0.0.1:0").unwrap();
            let addr = listener.local_addr().unwrap().to_string();
            let state = Arc::new(Mutex::new(ServerState {
                token: token.map(str::to_string),
                ..ServerState::default()
            }));
            let stop = Arc::new(AtomicBool::new(false));
            let server_state = Arc::clone(&state);
            let server_stop = Arc::clone(&stop);
            let join = thread::spawn(move || {
                for stream in listener.incoming() {
                    if server_stop.load(Ordering::SeqCst) {
                        break;
                    }
                    let Ok(mut stream) = stream else { break };
                    let _ = stream.set_read_timeout(Some(Duration::from_secs(5)));
                    let _ = stream.set_write_timeout(Some(Duration::from_secs(5)));
                    let _ = handle_connection(&mut stream, &server_state);
                }
            });
            Self {
                addr,
                state,
                stop,
                join: Some(join),
            }
        }
    }

    impl Drop for MockServer {
        fn drop(&mut self) {
            self.stop.store(true, Ordering::SeqCst);
            let _ = TcpStream::connect(&self.addr);
            if let Some(join) = self.join.take() {
                let _ = join.join();
            }
        }
    }

    fn send_response(
        stream: &mut TcpStream,
        status: u16,
        reason: &str,
        body: &[u8],
        include_body: bool,
    ) -> io::Result<()> {
        let head = format!(
            "HTTP/1.1 {status} {reason}\r\nContent-Length: {}\r\nConnection: close\r\n\r\n",
            body.len()
        );
        stream.write_all(head.as_bytes())?;
        if include_body && !body.is_empty() {
            stream.write_all(body)?;
        }
        stream.flush()
    }

    fn handle_connection(
        stream: &mut TcpStream,
        state: &Arc<Mutex<ServerState>>,
    ) -> io::Result<()> {
        let mut head = Vec::new();
        let mut byte = [0u8; 1];
        loop {
            let n = stream.read(&mut byte)?;
            if n == 0 {
                return Ok(());
            }
            head.push(byte[0]);
            if head.ends_with(b"\r\n\r\n") {
                break;
            }
            if head.len() > MAX_HEADER_BYTES {
                return Ok(());
            }
        }
        let text = String::from_utf8_lossy(&head).into_owned();
        let mut lines = text.split("\r\n");
        let request_line = lines.next().unwrap_or("");
        let mut parts = request_line.split_whitespace();
        let method = parts.next().unwrap_or("").to_string();
        let path = parts.next().unwrap_or("").to_string();
        let mut content_length = 0usize;
        let mut auth = None;
        for line in lines {
            if line.is_empty() {
                break;
            }
            if let Some((name, value)) = line.split_once(':') {
                let value = value.trim();
                if name.eq_ignore_ascii_case("content-length") {
                    content_length = value.parse().unwrap_or(0);
                } else if name.eq_ignore_ascii_case("authorization") {
                    auth = Some(value.to_string());
                }
            }
        }
        let mut body = vec![0u8; content_length];
        if content_length > 0 {
            stream.read_exact(&mut body)?;
        }

        let mut st = state.lock().unwrap();
        if let Some(expected) = &st.token {
            let want = format!("Bearer {expected}");
            if auth.as_deref() != Some(want.as_str()) {
                drop(st);
                return send_response(stream, 401, "Unauthorized", &[], true);
            }
        }
        let hash = path
            .split_once("/objects/")
            .and_then(|(_, rest)| parse_hex(&rest.replace('/', "")));
        let Some(hash) = hash else {
            drop(st);
            return send_response(stream, 404, "Not Found", &[], true);
        };
        let key = hex(&hash);
        match method.as_str() {
            "GET" => {
                st.gets += 1;
                let found = st.objects.get(&key).cloned();
                drop(st);
                match found {
                    Some(bytes) => send_response(stream, 200, "OK", &bytes, true),
                    None => send_response(stream, 404, "Not Found", &[], true),
                }
            }
            "HEAD" => {
                let found = st.objects.get(&key).cloned();
                drop(st);
                match found {
                    Some(bytes) => send_response(stream, 200, "OK", &bytes, false),
                    None => send_response(stream, 404, "Not Found", &[], false),
                }
            }
            "PUT" => {
                if st
                    .objects
                    .get(&key)
                    .is_some_and(|existing| existing != &body)
                {
                    drop(st);
                    return send_response(stream, 409, "Conflict", &[], true);
                }
                st.objects.insert(key, body);
                st.puts += 1;
                drop(st);
                send_response(stream, 201, "Created", &[], true)
            }
            _ => {
                drop(st);
                send_response(stream, 405, "Method Not Allowed", &[], true)
            }
        }
    }

    fn make_manifest(pairs: &[(&str, &[u8])]) -> Manifest {
        Manifest {
            cues: pairs
                .iter()
                .map(|(name, bytes)| Cue {
                    name: (*name).to_string(),
                    hash: sha256(bytes),
                    bytes: bytes.len() as u64,
                })
                .collect(),
        }
    }

    #[test]
    fn read_head_rejects_control_characters_in_response() {
        let mut ok =
            std::io::Cursor::new(b"HTTP/1.1 200 OK\r\nContent-Length: 0\r\n\r\n".as_slice());
        let head = read_head(&mut ok).unwrap();
        assert_eq!(head.status, 200);
        assert_eq!(head.reason, "OK");
        let cases: [&[u8]; 4] = [
            b"HTTP/1.1 500 \x1b[31mboom\r\nContent-Length: 0\r\n\r\n",
            b"HTTP/1.1 500 bad\nline\r\nContent-Length: 0\r\n\r\n",
            b"HTTP/1.1 500 bad\xc2\x85line\r\nContent-Length: 0\r\n\r\n",
            b"HTTP/1.1 500 bad\r\nX-Test: \x07\r\n\r\n",
        ];
        for raw in cases {
            let mut reader = std::io::Cursor::new(raw);
            assert!(
                matches!(read_head(&mut reader), Err(RemoteError::Protocol(_))),
                "control characters must be rejected: {raw:?}"
            );
        }
    }

    #[test]
    fn http_remote_push_pull_roundtrip_with_manifest() {
        let dir_a = TempRoot::new("roundtrip-a");
        let dir_b = TempRoot::new("roundtrip-b");
        let local_a = LocalStore::open(&dir_a.path).unwrap();
        let local_b = LocalStore::open(&dir_b.path).unwrap();
        let server = MockServer::start(Some("s3cret"));
        let remote = HttpRemote::new(&server.addr, "/bucket")
            .unwrap()
            .with_token("s3cret")
            .unwrap();
        let store = RemoteStore::new(remote);

        local_a.put(b"click").unwrap();
        local_a.put(b"hover").unwrap();
        let manifest = make_manifest(&[
            ("ui/click", b"click"),
            ("ui/hover", b"hover"),
            ("ui/click-alt", b"click"),
        ]);

        let push = store.push_manifest(&local_a, &manifest).unwrap();
        assert_eq!(
            push,
            TransferReport {
                objects: 2,
                transferred: 2,
                skipped: 0,
                bytes: 10
            }
        );
        assert_eq!(server.state.lock().unwrap().puts, 2);

        let push_again = store.push_manifest(&local_a, &manifest).unwrap();
        assert_eq!(push_again.transferred, 0);
        assert_eq!(push_again.skipped, 2);
        assert_eq!(server.state.lock().unwrap().puts, 2);

        let pull = store.pull_manifest(&local_b, &manifest).unwrap();
        assert_eq!(
            pull,
            TransferReport {
                objects: 2,
                transferred: 2,
                skipped: 0,
                bytes: 10
            }
        );
        local_b.verify_manifest(&manifest).unwrap();
        assert_eq!(local_b.get(&sha256(b"click")).unwrap(), b"click");
        assert_eq!(local_b.get(&sha256(b"hover")).unwrap(), b"hover");
        assert_eq!(server.state.lock().unwrap().gets, 2);

        let pull_again = store.pull_manifest(&local_b, &manifest).unwrap();
        assert_eq!(pull_again.transferred, 0);
        assert_eq!(pull_again.skipped, 2);
        assert_eq!(server.state.lock().unwrap().gets, 2);
    }

    #[test]
    fn http_remote_rejects_corrupt_and_missing_remote_objects() {
        let dir = TempRoot::new("corrupt");
        let local = LocalStore::open(&dir.path).unwrap();
        let server = MockServer::start(None);
        let store = RemoteStore::new(HttpRemote::new(&server.addr, "").unwrap());

        let expected = sha256(b"good");
        server
            .state
            .lock()
            .unwrap()
            .objects
            .insert(hex(&expected), b"evil".to_vec());
        let err = store.pull_object(&local, &expected).unwrap_err();
        assert!(matches!(
            err,
            RemoteError::Corrupt { expected: e, actual } if e == expected && actual == sha256(b"evil")
        ));
        assert!(!local.contains(&expected).unwrap());
        assert!(local.verify_all().unwrap().is_empty());

        let missing = sha256(b"missing");
        assert!(matches!(
            store.pull_object(&local, &missing),
            Err(RemoteError::NotFound(h)) if h == missing
        ));
        assert!(!local.contains(&missing).unwrap());
    }

    #[test]
    fn http_remote_verify_manifest_checks_size_and_missing() {
        let dir = TempRoot::new("verify");
        let local = LocalStore::open(&dir.path).unwrap();
        let server = MockServer::start(None);
        let store = RemoteStore::new(HttpRemote::new(&server.addr, "/yue/").unwrap());
        assert_eq!(store.backend().prefix(), "/yue");

        let payload = b"manifest payload";
        let hash = local.put(payload).unwrap();
        let good = make_manifest(&[("a", payload), ("b", payload)]);
        let push = store.push_manifest(&local, &good).unwrap();
        assert_eq!(push.transferred, 1);
        assert_eq!(store.verify_remote_manifest(&good).unwrap(), 16);

        let mut bad_size = good.clone();
        bad_size.cues[1].bytes = 15;
        assert!(matches!(
            store.verify_remote_manifest(&bad_size),
            Err(RemoteError::SizeMismatch {
                expected: 15,
                actual: 16,
                ..
            })
        ));

        let missing = Manifest {
            cues: vec![Cue {
                name: "missing".into(),
                hash: sha256(b"absent"),
                bytes: 6,
            }],
        };
        assert!(matches!(
            store.verify_remote_manifest(&missing),
            Err(RemoteError::NotFound(h)) if h == sha256(b"absent")
        ));

        let corrupt = Manifest {
            cues: vec![Cue {
                name: "a".into(),
                hash,
                bytes: 16,
            }],
        };
        server
            .state
            .lock()
            .unwrap()
            .objects
            .insert(hex(&hash), b"tampered payload".to_vec());
        assert!(matches!(
            store.verify_remote_manifest(&corrupt),
            Err(RemoteError::Corrupt { .. })
        ));
    }

    #[test]
    fn zero_timeout_is_rejected_without_panicking() {
        let remote = HttpRemote::new("127.0.0.1:9", "")
            .unwrap()
            .with_timeout(Duration::ZERO);
        let hash = sha256(b"zero-timeout");
        assert!(matches!(remote.get(&hash), Err(RemoteError::Config(_))));
        assert!(matches!(
            remote.contains(&hash),
            Err(RemoteError::Config(_))
        ));
        assert!(matches!(
            remote.put(&hash, b"zero-timeout"),
            Err(RemoteError::Config(_))
        ));
    }

    #[test]
    fn http_remote_push_rejects_corrupt_local_object() {
        let dir = TempRoot::new("local-corrupt");
        let local = LocalStore::open(&dir.path).unwrap();
        let server = MockServer::start(None);
        let store = RemoteStore::new(HttpRemote::new(&server.addr, "").unwrap());

        let hash = local.put(b"local bytes").unwrap();
        fs::write(local.object_path(&hash), b"tampered").unwrap();
        let err = store.push_object(&local, &hash).unwrap_err();
        assert!(matches!(
            err,
            RemoteError::Local(StoreError::Corrupt { .. })
        ));
        assert_eq!(server.state.lock().unwrap().puts, 0);
        assert!(server.state.lock().unwrap().objects.is_empty());

        let manifest = Manifest {
            cues: vec![Cue {
                name: "missing".into(),
                hash: sha256(b"not local"),
                bytes: 9,
            }],
        };
        assert!(matches!(
            store.push_manifest(&local, &manifest),
            Err(RemoteError::Local(StoreError::NotFound(_)))
        ));
        assert!(server.state.lock().unwrap().objects.is_empty());
    }

    #[test]
    fn http_remote_reports_http_errors_and_enforces_limits() {
        let dir = TempRoot::new("limits");
        let local = LocalStore::open(&dir.path).unwrap();
        let server = MockServer::start(Some("right-token"));
        let wrong = HttpRemote::new(&server.addr, "")
            .unwrap()
            .with_token("wrong-token")
            .unwrap();
        let store = RemoteStore::new(wrong);
        let hash = local.put(b"payload").unwrap();
        let err = store.push_object(&local, &hash).unwrap_err();
        match err {
            RemoteError::Backend(msg) => assert!(msg.contains("401"), "{msg}"),
            other => panic!("unexpected error: {other:?}"),
        }

        let small = HttpRemote::new(&server.addr, "")
            .unwrap()
            .with_token("right-token")
            .unwrap()
            .with_max_body_bytes(3);
        let store_small = RemoteStore::new(small);
        store_small.push_object(&local, &hash).unwrap();
        let dir_b = TempRoot::new("limits-b");
        let local_b = LocalStore::open(&dir_b.path).unwrap();
        assert!(matches!(
            store_small.pull_object(&local_b, &hash),
            Err(RemoteError::TooLarge {
                limit: 3,
                actual: 7
            })
        ));
        assert!(!local_b.contains(&hash).unwrap());

        assert!(matches!(
            HttpRemote::new("bad host", ""),
            Err(RemoteError::Config(_))
        ));
        assert!(matches!(
            HttpRemote::new("127.0.0.1:80", "/a\r\nX: y"),
            Err(RemoteError::Config(_))
        ));
        assert!(matches!(
            HttpRemote::new("127.0.0.1:80", "/a/../b"),
            Err(RemoteError::Config(_))
        ));
        assert!(matches!(
            HttpRemote::new("127.0.0.1:80", "")
                .unwrap()
                .with_token("bad token"),
            Err(RemoteError::Config(_))
        ));
    }

    #[test]
    fn http_remote_skips_network_when_local_or_remote_has_object() {
        let dir = TempRoot::new("skip");
        let local = LocalStore::open(&dir.path).unwrap();
        let server = MockServer::start(None);
        let store = RemoteStore::new(HttpRemote::new(&server.addr, "").unwrap());

        let hash = local.put(b"already local").unwrap();
        assert_eq!(
            store.pull_object(&local, &hash).unwrap(),
            PullOutcome::AlreadyLocal
        );
        assert_eq!(server.state.lock().unwrap().gets, 0);

        server
            .state
            .lock()
            .unwrap()
            .objects
            .insert(hex(&hash), b"already local".to_vec());
        assert_eq!(
            store.push_object(&local, &hash).unwrap(),
            PushOutcome::AlreadyRemote
        );
        assert_eq!(server.state.lock().unwrap().puts, 0);

        let other = TempRoot::new("skip-b");
        let local_b = LocalStore::open(&other.path).unwrap();
        assert_eq!(
            store.pull_object(&local_b, &hash).unwrap(),
            PullOutcome::Downloaded { bytes: 13 }
        );
        assert_eq!(local_b.get(&hash).unwrap(), b"already local");
    }

    #[test]
    fn http_backend_direct_get_contains_put_and_conflict() {
        let server = MockServer::start(None);
        let backend = HttpRemote::new(&server.addr, "/bucket").unwrap();
        let bytes = b"direct";
        let hash = sha256(bytes);
        assert!(!backend.contains(&hash).unwrap());
        assert!(backend.get(&hash).unwrap().is_none());

        assert!(matches!(
            backend.put(&hash, b"wrong"),
            Err(RemoteError::Corrupt { .. })
        ));
        backend.put(&hash, bytes).unwrap();
        assert!(backend.contains(&hash).unwrap());
        assert_eq!(backend.get(&hash).unwrap(), Some(bytes.to_vec()));

        server
            .state
            .lock()
            .unwrap()
            .objects
            .insert(hex(&hash), b"other".to_vec());
        let err = backend.put(&hash, bytes).unwrap_err();
        match err {
            RemoteError::Backend(msg) => assert!(msg.contains("409"), "{msg}"),
            other => panic!("unexpected error: {other:?}"),
        }
    }

    #[test]
    fn read_head_rejects_lenient_numbers_bidi_and_bad_status() {
        let ok = b"HTTP/1.1 200 OK\r\nContent-Length: 0\r\n\r\n";
        assert!(read_head(&mut std::io::Cursor::new(ok.as_slice())).is_ok());
        let bad_cases: &[&[u8]] = &[
            b"HTTP/1.1 +200 OK\r\nContent-Length: 0\r\n\r\n",
            b"HTTP/1.1 20 OK\r\nContent-Length: 0\r\n\r\n",
            b"HTTP/1.1 200 OK\r\nContent-Length: +5\r\n\r\n",
            b"HTTP/1.1 200 OK\r\nContent-Length: -5\r\n\r\n",
            b"HTTP/1.1 200 OK\r\nContent-Length: 5x\r\n\r\n",
            b"HTTP/1.1 200 O\xe2\x80\xaeK\r\nContent-Length: 0\r\n\r\n",
            b"HTTP/1.1 200 OK\r\nX-Test: a\xe2\x80\xaeb\r\nContent-Length: 0\r\n\r\n",
            b"HTTP/1.1 200 OK\r\nX-Test: a\xe2\x80\xa8b\r\nContent-Length: 0\r\n\r\n",
        ];
        for raw in bad_cases {
            let result = read_head(&mut std::io::Cursor::new(*raw));
            assert!(
                matches!(result, Err(RemoteError::Protocol(_))),
                "must reject malformed header: {raw:?}"
            );
        }
    }
}
