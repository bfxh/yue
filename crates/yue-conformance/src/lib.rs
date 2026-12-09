//! 一致性测试的宿主 crate：本身不导出 API，只承载 `tests/`。

#![forbid(unsafe_code)]
#![warn(missing_docs)]

/// 版本号，供测试断言仓库处于 M0。
#[must_use]
pub fn version() -> &'static str {
    env!("CARGO_PKG_VERSION")
}
