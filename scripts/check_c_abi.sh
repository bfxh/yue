#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"
cargo build -p yue-abi --release >/dev/null
CC="${CC:-cc}"
"$CC" -std=c11 -Wall -Wextra -Werror -Iinterop/phys-c1 interop/phys-c1/abi_smoke.c \
  target/release/libyue_abi.a -lpthread -ldl -lm -o target/abi_smoke
./target/abi_smoke
echo "C ABI smoke passed"
