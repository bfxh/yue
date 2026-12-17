//! 本地内容寻址存储（Local CAS）。
//!
//! 目录布局固定为 `<root>/objects/<哈希前 2 位>/<其余 62 位>`，哈希是对象
//! 字节的 SHA-256 小写十六进制。写入先落到 `<root>/tmp/` 再原子改名；
//! 目标已存在时重新校验，内容一致则去重成功，不一致返回 `StoreError::Corrupt`，
//! 绝不覆盖已有对象。读取总是重新计算哈希，不信任文件名。

#![forbid(unsafe_code)]

use std::fmt;
use std::fs::{self, File, OpenOptions};
use std::io::{self, Read, Write};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use crate::{hex, parse_hex, sha256, Manifest, Sha256};

static TEMP_COUNTER: AtomicU64 = AtomicU64::new(0);

/// 本地 CAS 错误。
#[derive(Debug)]
pub enum StoreError {
    /// 文件系统错误。
    Io(io::Error),
    /// 对象不存在。
    NotFound([u8; 32]),
    /// 对象字节与内容哈希不一致。
    Corrupt {
        /// 期望的哈希（路径或清单给出的）。
        expected: [u8; 32],
        /// 实际读到的字节的哈希。
        actual: [u8; 32],
    },
    /// 清单声明的字节数与对象实际字节数不一致。
    SizeMismatch {
        /// 对象哈希。
        hash: [u8; 32],
        /// 清单声明的字节数。
        expected: u64,
        /// 实际字节数。
        actual: u64,
    },
    /// 对象目录下出现不符合 `objects/xx/<62 位十六进制>` 命名规则的条目。
    InvalidObjectName(PathBuf),
    /// 对象路径存在但不是普通文件（例如符号链接、目录或设备）。
    NotRegularFile(PathBuf),
    /// 应为真实目录的路径是符号链接或非目录。
    NotDirectory(PathBuf),
}

impl fmt::Display for StoreError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Io(e) => write!(f, "store io error: {e}"),
            Self::NotFound(h) => write!(f, "object not found: {}", hex(h)),
            Self::Corrupt { expected, actual } => write!(
                f,
                "object corrupt: expected {}, got {}",
                hex(expected),
                hex(actual)
            ),
            Self::SizeMismatch {
                hash,
                expected,
                actual,
            } => write!(
                f,
                "object {} size mismatch: manifest says {expected}, store has {actual}",
                hex(hash)
            ),
            Self::InvalidObjectName(p) => {
                write!(f, "invalid object entry: {}", p.display())
            }
            Self::NotRegularFile(p) => {
                write!(f, "object path is not a regular file: {}", p.display())
            }
            Self::NotDirectory(p) => {
                write!(f, "path is not a real directory: {}", p.display())
            }
        }
    }
}

impl std::error::Error for StoreError {}

impl From<io::Error> for StoreError {
    fn from(e: io::Error) -> Self {
        Self::Io(e)
    }
}

/// `verify_all` 返回的一个已校验对象。
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StoredObject {
    /// 内容哈希。
    pub hash: [u8; 32],
    /// 字节数。
    pub bytes: u64,
}

/// 文件系统上的内容寻址存储。
///
/// 只持有根目录路径，所有方法都接收 `&self`；并发写入同一对象由临时文件
/// + 原子改名 + 写后校验保证不会出现半截对象。
#[derive(Clone, Debug)]
pub struct LocalStore {
    root: PathBuf,
}

impl LocalStore {
    /// 打开（必要时创建）根目录及其 `objects/`、`tmp/` 子目录。
    pub fn open(root: impl AsRef<Path>) -> Result<Self, StoreError> {
        let root = root.as_ref().to_path_buf();
        fs::create_dir_all(root.join("objects"))?;
        fs::create_dir_all(root.join("tmp"))?;
        require_real_dir(&root.join("objects"))?;
        require_real_dir(&root.join("tmp"))?;
        Ok(Self { root })
    }

    /// 根目录。
    #[must_use]
    pub fn root(&self) -> &Path {
        &self.root
    }

    /// 某个哈希对应的对象路径（不保证文件存在）。
    #[must_use]
    pub fn object_path(&self, hash: &[u8; 32]) -> PathBuf {
        let id = hex(hash);
        self.root.join("objects").join(&id[..2]).join(&id[2..])
    }

    /// 对象文件是否存在（只接受普通文件，不跟随符号链接，不校验内容）。
    pub fn contains(&self, hash: &[u8; 32]) -> Result<bool, StoreError> {
        let path = self.object_path(hash);
        if !self.check_object_dirs(&path)? {
            return Ok(false);
        }
        is_regular_file(&path)
    }

    /// 写入字节并返回其哈希；同一内容重复写入只保留一个对象。
    ///
    /// 若目标路径已存在，会先读回并校验：一致则返回哈希，不一致返回
    /// `StoreError::Corrupt`，不覆盖、不修补。
    pub fn put(&self, bytes: &[u8]) -> Result<[u8; 32], StoreError> {
        let hash = sha256(bytes);
        let path = self.object_path(&hash);
        if self.check_object_dirs(&path)? && is_regular_file(&path)? {
            let _ = self.verify_path_stream(&path, &hash)?;
            return Ok(hash);
        }

        let parent = path.parent().ok_or_else(|| {
            io::Error::new(io::ErrorKind::InvalidInput, "object path has no parent")
        })?;
        require_real_dir(&self.root.join("objects"))?;
        fs::create_dir_all(parent)?;
        require_real_dir(parent)?;

        let id = hex(&hash);
        let (tmp, mut file) = self.create_temp(&id)?;
        let staged = (|| -> io::Result<()> {
            file.write_all(bytes)?;
            file.sync_all()?;
            drop(file);
            fs::rename(&tmp, &path)
        })();
        if let Err(e) = staged {
            let _ = fs::remove_file(&tmp);
            // 并发写入同一内容时，另一个写入者可能已经完成改名。
            if path.try_exists().unwrap_or(false) && self.read_verified(&hash).is_ok() {
                return Ok(hash);
            }
            return Err(StoreError::Io(e));
        }
        Ok(hash)
    }

    /// 读取对象并重新校验哈希。
    pub fn get(&self, hash: &[u8; 32]) -> Result<Vec<u8>, StoreError> {
        let (bytes, _) = self.read_verified(hash)?;
        Ok(bytes)
    }

    /// 校验对象并返回其字节数（流式计算 SHA-256，不把整个对象读入内存）。
    pub fn verify_object(&self, hash: &[u8; 32]) -> Result<u64, StoreError> {
        let path = self.object_path(hash);
        if !self.check_object_dirs(&path)? || !is_regular_file(&path)? {
            return Err(StoreError::NotFound(*hash));
        }
        self.verify_path_stream(&path, hash)
    }

    /// 校验清单里的每个 Cue：对象存在、内容哈希正确、字节数与清单一致。
    ///
    /// 逐个对象流式校验，不分配与对象等大的缓冲区。
    pub fn verify_manifest(&self, manifest: &Manifest) -> Result<(), StoreError> {
        for cue in &manifest.cues {
            let actual = self.verify_object(&cue.hash)?;
            if actual != cue.bytes {
                return Err(StoreError::SizeMismatch {
                    hash: cue.hash,
                    expected: cue.bytes,
                    actual,
                });
            }
        }
        Ok(())
    }

    /// 扫描 `objects/`，校验所有对象并按哈希排序返回。
    ///
    /// 任何不符合 `objects/xx/<62 位小写十六进制>` 的条目（例如遗留临时文件、
    /// 错层文件、符号链接）都会返回 `StoreError::InvalidObjectName`。
    pub fn verify_all(&self) -> Result<Vec<StoredObject>, StoreError> {
        let objects = self.root.join("objects");
        require_real_dir(&objects)?;
        let mut out = Vec::new();
        for shard in fs::read_dir(&objects)? {
            let shard = shard?;
            let shard_path = shard.path();
            let shard_name = shard.file_name();
            let Some(shard_str) = shard_name.to_str() else {
                return Err(StoreError::InvalidObjectName(shard_path));
            };
            if !shard.file_type()?.is_dir() || !is_lower_hex(shard_str) || shard_str.len() != 2 {
                return Err(StoreError::InvalidObjectName(shard_path));
            }
            for entry in fs::read_dir(&shard_path)? {
                let entry = entry?;
                let path = entry.path();
                let name = entry.file_name();
                let Some(name_str) = name.to_str() else {
                    return Err(StoreError::InvalidObjectName(path));
                };
                if !entry.file_type()?.is_file() || !is_lower_hex(name_str) || name_str.len() != 62
                {
                    return Err(StoreError::InvalidObjectName(path));
                }
                let mut full = String::with_capacity(64);
                full.push_str(shard_str);
                full.push_str(name_str);
                let hash =
                    parse_hex(&full).ok_or_else(|| StoreError::InvalidObjectName(path.clone()))?;
                let bytes = self.verify_object(&hash)?;
                out.push(StoredObject { hash, bytes });
            }
        }
        out.sort_by_key(|o| o.hash);
        Ok(out)
    }

    fn verify_path_stream(&self, path: &Path, hash: &[u8; 32]) -> Result<u64, StoreError> {
        let mut file = match File::open(path) {
            Ok(f) => f,
            Err(e) if e.kind() == io::ErrorKind::NotFound => {
                return Err(StoreError::NotFound(*hash))
            }
            Err(e) => return Err(e.into()),
        };
        let meta = file.metadata()?;
        if !meta.is_file() {
            return Err(StoreError::NotRegularFile(path.to_path_buf()));
        }
        let mut hasher = Sha256::new();
        let mut buf = [0u8; 64 * 1024];
        let mut len = 0u64;
        loop {
            let n = file.read(&mut buf)?;
            if n == 0 {
                break;
            }
            hasher.update(&buf[..n]);
            len = len.checked_add(n as u64).ok_or_else(|| {
                io::Error::new(io::ErrorKind::InvalidData, "object length overflow")
            })?;
        }
        let actual = hasher.finalize();
        if actual != *hash {
            return Err(StoreError::Corrupt {
                expected: *hash,
                actual,
            });
        }
        Ok(len)
    }

    fn read_verified(&self, hash: &[u8; 32]) -> Result<(Vec<u8>, u64), StoreError> {
        let path = self.object_path(hash);
        if !self.check_object_dirs(&path)? || !is_regular_file(&path)? {
            return Err(StoreError::NotFound(*hash));
        }
        let mut file = match File::open(&path) {
            Ok(f) => f,
            Err(e) if e.kind() == io::ErrorKind::NotFound => {
                return Err(StoreError::NotFound(*hash))
            }
            Err(e) => return Err(e.into()),
        };
        let meta = file.metadata()?;
        if !meta.is_file() {
            return Err(StoreError::NotRegularFile(path));
        }
        let initial = usize::try_from(meta.len()).map_err(|_| {
            io::Error::new(io::ErrorKind::InvalidData, "object does not fit in memory")
        })?;
        let mut bytes = Vec::new();
        bytes
            .try_reserve_exact(initial)
            .map_err(|_| io::Error::new(io::ErrorKind::OutOfMemory, "object allocation failed"))?;
        file.read_to_end(&mut bytes).map_err(|e| match e.kind() {
            io::ErrorKind::NotFound => StoreError::NotFound(*hash),
            _ => StoreError::Io(e),
        })?;
        let actual = sha256(&bytes);
        if actual != *hash {
            return Err(StoreError::Corrupt {
                expected: *hash,
                actual,
            });
        }
        let len = bytes.len() as u64;
        Ok((bytes, len))
    }

    fn check_object_dirs(&self, path: &Path) -> Result<bool, StoreError> {
        match fs::symlink_metadata(self.root.join("objects")) {
            Ok(meta) if meta.is_dir() => {}
            Ok(_) => return Err(StoreError::NotDirectory(self.root.join("objects"))),
            Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(false),
            Err(e) => return Err(e.into()),
        }
        let Some(parent) = path.parent() else {
            return Ok(false);
        };
        match fs::symlink_metadata(parent) {
            Ok(meta) if meta.is_dir() => Ok(true),
            Ok(_) => Err(StoreError::NotDirectory(parent.to_path_buf())),
            Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(false),
            Err(e) => Err(e.into()),
        }
    }

    fn create_temp(&self, id: &str) -> Result<(PathBuf, File), StoreError> {
        let tmp_dir = self.root.join("tmp");
        require_real_dir(&tmp_dir)?;
        let pid = std::process::id();
        for _ in 0..64 {
            let n = TEMP_COUNTER.fetch_add(1, Ordering::Relaxed);
            let path = tmp_dir.join(format!("{id}.{pid}.{n}.tmp"));
            match OpenOptions::new().write(true).create_new(true).open(&path) {
                Ok(file) => return Ok((path, file)),
                Err(e) if e.kind() == io::ErrorKind::AlreadyExists => continue,
                Err(e) => return Err(e.into()),
            }
        }
        Err(StoreError::Io(io::Error::new(
            io::ErrorKind::AlreadyExists,
            "could not allocate temporary object file",
        )))
    }
}

fn require_real_dir(path: &Path) -> Result<(), StoreError> {
    match fs::symlink_metadata(path) {
        Ok(meta) if meta.is_dir() => Ok(()),
        Ok(_) => Err(StoreError::NotDirectory(path.to_path_buf())),
        Err(e) => Err(e.into()),
    }
}

fn is_regular_file(path: &Path) -> Result<bool, StoreError> {
    match fs::symlink_metadata(path) {
        Ok(meta) if meta.is_file() => Ok(true),
        Ok(_) => Err(StoreError::NotRegularFile(path.to_path_buf())),
        Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(false),
        Err(e) => Err(e.into()),
    }
}

fn is_lower_hex(s: &str) -> bool {
    s.bytes()
        .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
}

#[cfg(test)]
mod tests {
    use super::*;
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
                "yue-bank-{tag}-{}-{}-{nanos}",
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

    #[test]
    fn store_put_get_roundtrip_and_dedupe() {
        let tmp = TempRoot::new("roundtrip");
        let store = LocalStore::open(&tmp.path).unwrap();
        let h1 = store.put(b"hello yue").unwrap();
        assert_eq!(h1, sha256(b"hello yue"));
        assert_eq!(store.get(&h1).unwrap(), b"hello yue");
        assert!(store.contains(&h1).unwrap());
        let h2 = store.put(b"hello yue").unwrap();
        assert_eq!(h1, h2);
        let all = store.verify_all().unwrap();
        assert_eq!(all.len(), 1);
        assert_eq!(all[0].bytes, 9);
    }

    #[test]
    fn store_reopen_sees_existing_objects() {
        let tmp = TempRoot::new("reopen");
        let hash = {
            let store = LocalStore::open(&tmp.path).unwrap();
            store.put(b"persist").unwrap()
        };
        let reopened = LocalStore::open(&tmp.path).unwrap();
        assert_eq!(reopened.get(&hash).unwrap(), b"persist");
    }

    #[test]
    fn store_get_missing_is_not_found() {
        let tmp = TempRoot::new("missing");
        let store = LocalStore::open(&tmp.path).unwrap();
        let hash = sha256(b"nope");
        assert!(!store.contains(&hash).unwrap());
        assert!(matches!(
            store.get(&hash),
            Err(StoreError::NotFound(h)) if h == hash
        ));
    }

    #[test]
    fn store_rejects_corrupted_object_on_get() {
        let tmp = TempRoot::new("corrupt-get");
        let store = LocalStore::open(&tmp.path).unwrap();
        let hash = store.put(b"original").unwrap();
        fs::write(store.object_path(&hash), b"tampered").unwrap();
        let err = store.get(&hash).unwrap_err();
        match err {
            StoreError::Corrupt { expected, actual } => {
                assert_eq!(expected, hash);
                assert_eq!(actual, sha256(b"tampered"));
            }
            other => panic!("unexpected error: {other:?}"),
        }
        assert!(matches!(
            store.verify_object(&hash),
            Err(StoreError::Corrupt { .. })
        ));
    }

    #[test]
    fn store_put_does_not_overwrite_corrupt_object() {
        let tmp = TempRoot::new("corrupt-put");
        let store = LocalStore::open(&tmp.path).unwrap();
        let hash = store.put(b"original").unwrap();
        fs::write(store.object_path(&hash), b"tampered").unwrap();
        assert!(matches!(
            store.put(b"original"),
            Err(StoreError::Corrupt { expected, .. }) if expected == hash
        ));
        assert_eq!(fs::read(store.object_path(&hash)).unwrap(), b"tampered");
    }

    #[test]
    fn store_verify_manifest_checks_size_and_presence() {
        let tmp = TempRoot::new("manifest");
        let store = LocalStore::open(&tmp.path).unwrap();
        let hash = store.put(b"click").unwrap();
        let good = Manifest {
            cues: vec![crate::Cue {
                name: "ui/click".into(),
                hash,
                bytes: 5,
            }],
        };
        store.verify_manifest(&good).unwrap();

        let bad_size = Manifest {
            cues: vec![crate::Cue {
                name: "ui/click".into(),
                hash,
                bytes: 6,
            }],
        };
        assert!(matches!(
            store.verify_manifest(&bad_size),
            Err(StoreError::SizeMismatch {
                expected: 6,
                actual: 5,
                ..
            })
        ));

        let missing = Manifest {
            cues: vec![crate::Cue {
                name: "ui/missing".into(),
                hash: sha256(b"missing"),
                bytes: 7,
            }],
        };
        assert!(matches!(
            store.verify_manifest(&missing),
            Err(StoreError::NotFound(h)) if h == sha256(b"missing")
        ));
    }

    #[test]
    fn store_verify_all_reports_objects_sorted() {
        let tmp = TempRoot::new("verify-all");
        let store = LocalStore::open(&tmp.path).unwrap();
        let a = store.put(b"a").unwrap();
        let b = store.put(b"bb").unwrap();
        let c = store.put(b"ccc").unwrap();
        let all = store.verify_all().unwrap();
        assert_eq!(all.len(), 3);
        let mut expected = vec![
            StoredObject { hash: a, bytes: 1 },
            StoredObject { hash: b, bytes: 2 },
            StoredObject { hash: c, bytes: 3 },
        ];
        expected.sort_by_key(|o| o.hash);
        assert_eq!(all, expected);
    }

    #[test]
    fn store_verify_all_rejects_unexpected_entry() {
        let tmp = TempRoot::new("verify-bad");
        let store = LocalStore::open(&tmp.path).unwrap();
        store.put(b"ok").unwrap();
        let stray = tmp.path.join("objects").join("stray.txt");
        fs::write(&stray, b"x").unwrap();
        assert!(matches!(
            store.verify_all(),
            Err(StoreError::InvalidObjectName(p)) if p == stray
        ));
    }

    #[test]
    fn store_verify_streams_sparse_objects_and_checks_manifest_and_all() {
        use crate::Cue;
        let dir = TempRoot::new("verify-stream");
        let store = LocalStore::open(&dir.path).unwrap();
        let len = 8 * 1024 * 1024u64;
        let mut hasher = Sha256::new();
        let chunk = vec![0u8; 64 * 1024];
        for _ in 0..(len as usize / chunk.len()) {
            hasher.update(&chunk);
        }
        let hash = hasher.finalize();
        let path = store.object_path(&hash);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        let file = File::create(&path).unwrap();
        file.set_len(len).unwrap();
        assert_eq!(store.verify_object(&hash).unwrap(), len);
        assert_eq!(
            store.verify_all().unwrap(),
            vec![StoredObject { hash, bytes: len }]
        );
        let manifest = Manifest {
            cues: vec![Cue {
                name: "sparse".into(),
                hash,
                bytes: len,
            }],
        };
        store.verify_manifest(&manifest).unwrap();
    }

    #[test]
    fn store_put_empty_bytes() {
        let tmp = TempRoot::new("empty");
        let store = LocalStore::open(&tmp.path).unwrap();
        let hash = store.put(b"").unwrap();
        assert_eq!(
            hex(&hash),
            "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
        );
        assert_eq!(store.get(&hash).unwrap(), b"");
        assert_eq!(store.verify_object(&hash).unwrap(), 0);
    }

    #[test]
    fn store_tmp_is_clean_after_put() {
        let tmp = TempRoot::new("tmp-clean");
        let store = LocalStore::open(&tmp.path).unwrap();
        store.put(b"staged").unwrap();
        let leftovers: Vec<_> = fs::read_dir(tmp.path.join("tmp")).unwrap().collect();
        assert!(leftovers.is_empty());
    }

    #[cfg(unix)]
    #[test]
    fn store_rejects_symlink_objects_without_following() {
        use std::os::unix::fs::symlink;

        let root = TempRoot::new("symlink");
        let store = LocalStore::open(&root.path).unwrap();
        let bytes = b"regular object bytes";
        let hash = store.put(bytes).unwrap();
        let path = store.object_path(&hash);
        let outside = root.path.join("outside.bin");
        fs::write(&outside, bytes).unwrap();
        fs::remove_file(&path).unwrap();
        symlink(&outside, &path).unwrap();
        assert!(matches!(
            store.get(&hash),
            Err(StoreError::NotRegularFile(_))
        ));
        assert!(matches!(
            store.contains(&hash),
            Err(StoreError::NotRegularFile(_))
        ));
        assert!(matches!(
            store.put(bytes),
            Err(StoreError::NotRegularFile(_))
        ));
        assert!(matches!(
            store.verify_all(),
            Err(StoreError::InvalidObjectName(_))
        ));
    }

    #[cfg(unix)]
    #[test]
    fn store_rejects_symlink_directories() {
        use std::os::unix::fs::symlink;

        let root = TempRoot::new("dirsymlink");
        let outside = root.path.join("outside");
        fs::create_dir(&outside).unwrap();
        symlink(&outside, root.path.join("objects")).unwrap();
        assert!(matches!(
            LocalStore::open(&root.path),
            Err(StoreError::NotDirectory(_))
        ));

        let root2 = TempRoot::new("shardsymlink");
        let store = LocalStore::open(&root2.path).unwrap();
        let outside2 = root2.path.join("outside2");
        fs::create_dir(&outside2).unwrap();
        let bytes = b"shard escape payload";
        let hash = sha256(bytes);
        let id = hex(&hash);
        let shard = root2.path.join("objects").join(&id[..2]);
        symlink(&outside2, &shard).unwrap();
        assert!(matches!(store.put(bytes), Err(StoreError::NotDirectory(_))));
        assert!(!outside2.join(&id[2..]).exists());

        let root3 = TempRoot::new("tmpsymlink");
        let store3 = LocalStore::open(&root3.path).unwrap();
        let outside3 = root3.path.join("outside3");
        fs::create_dir(&outside3).unwrap();
        fs::remove_dir(root3.path.join("tmp")).unwrap();
        symlink(&outside3, root3.path.join("tmp")).unwrap();
        assert!(matches!(
            store3.put(b"tmp escape payload"),
            Err(StoreError::NotDirectory(_))
        ));
        assert_eq!(fs::read_dir(&outside3).unwrap().count(), 0);

        let root4 = TempRoot::new("verifyobjsymlink");
        let store4 = LocalStore::open(&root4.path).unwrap();
        let outside4 = root4.path.join("outside4");
        fs::create_dir(&outside4).unwrap();
        fs::remove_dir(root4.path.join("objects")).unwrap();
        symlink(&outside4, root4.path.join("objects")).unwrap();
        assert!(matches!(
            store4.verify_all(),
            Err(StoreError::NotDirectory(_))
        ));
        assert!(matches!(
            store4.contains(&[0u8; 32]),
            Err(StoreError::NotDirectory(_))
        ));
    }
}
