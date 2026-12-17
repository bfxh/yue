#!/usr/bin/env bash
# 跨仓库联合链接检查：yue-abi 静态库 + BSHSQ C0 渲染器 + C 冒烟主程序。
# 需要 network 或设置 BSHSQ_DIR 指向 BSHSQ checkout（默认固定在 7ca6734）。
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
BSHSQ_COMMIT="7ca6734d591cdf0376bc1f5598dee5bd69171e59"
WORK="${TMPDIR:-/tmp}/yue-bshsq-joint"
if [[ -n "${BSHSQ_DIR:-}" ]]; then
  BSHSQ="$BSHSQ_DIR"
else
  BSHSQ="$WORK/bshsq"
  if [[ ! -f "$BSHSQ/crates/vxl-phys-acoustics/Cargo.toml" ]]; then
    rm -rf "$BSHSQ"
    mkdir -p "$BSHSQ"
    git -C "$BSHSQ" init -q
    git -C "$BSHSQ" remote add origin https://github.com/bfxh/BSHSQ.git
    git -C "$BSHSQ" fetch --depth 1 origin "$BSHSQ_COMMIT" -q
    git -C "$BSHSQ" checkout -q FETCH_HEAD
  fi
fi
cd "$ROOT"
export PATH="$HOME/.elan/bin:$HOME/.cargo/bin:$PATH"
cargo build -p yue-abi --release >/dev/null
WRAP="$ROOT/target/bshsq_joint_wrapper"
rm -rf "$WRAP"
mkdir -p "$WRAP/src"
sed "s|@BSHSQ_DIR@|$BSHSQ|g" interop/phys-c1/bshsq_joint/Cargo.toml.in > "$WRAP/Cargo.toml"
cp interop/phys-c1/bshsq_joint/lib.rs "$WRAP/src/lib.rs"
CARGO_TARGET_DIR="$ROOT/target" cargo build --manifest-path "$WRAP/Cargo.toml" --release >/dev/null
CC="${CC:-cc}"
"$CC" -std=c11 -Wall -Wextra -Werror -Iinterop/phys-c1 \
  interop/phys-c1/bshsq_joint/joint_smoke.c \
  target/release/libbshsq_yue_bridge.a target/release/libyue_abi.a \
  -lpthread -ldl -lm -o target/bshsq_joint_smoke
./target/bshsq_joint_smoke
