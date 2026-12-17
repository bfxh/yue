#!/usr/bin/env python3
"""仓库治理检查：素材、体积、依赖、unsafe、热路径 dyn、证明占位符。

只依赖 Python 标准库（3.11+，用 tomllib）。退出码 0 = 全绿，1 = 有违规。
"""

from __future__ import annotations

import re
import sys
import tomllib
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

FORBIDDEN_EXTENSIONS = {
    ".wav", ".flac", ".mp3", ".ogg", ".opus", ".aiff", ".aif", ".mid", ".midi",
    ".mp4", ".mov", ".mkv", ".webm", ".png", ".jpg", ".jpeg", ".gif", ".webp",
    ".zip", ".tar", ".gz", ".7z", ".pdf",
}

MAX_FILE_BYTES = 256 * 1024
SKIP_DIRS = {"target", ".lake", ".git", "node_modules", ".github"}

HOT_CRATES = {
    "yue-core", "yue-mix", "yue-graph", "yue-voice",
    "yue-event", "yue-filt", "yue-fft", "yue-resample",
}

EXPECTED_CRATES = {
    "yue-core", "yue-pcm", "yue-time", "yue-filt", "yue-fft", "yue-codec",
    "yue-graph", "yue-mix", "yue-voice", "yue-event", "yue-bank", "yue-doctor",
    "yue-cli", "yue-conformance", "yue-resample", "yue-phys", "yue-abi",
}

errors: list[str] = []
notes: list[str] = []


def fail(msg: str) -> None:
    errors.append(msg)


def walk_files() -> list[Path]:
    out: list[Path] = []
    for p in ROOT.rglob("*"):
        if not p.is_file():
            continue
        if any(part in SKIP_DIRS for part in p.parts):
            continue
        out.append(p)
    return out


def check_assets_and_size(files: list[Path]) -> None:
    for p in files:
        rel = p.relative_to(ROOT)
        if p.suffix.lower() in FORBIDDEN_EXTENSIONS:
            fail(f"素材/二进制文件禁止入库: {rel}")
        size = p.stat().st_size
        if size > MAX_FILE_BYTES:
            fail(f"文件超过 256 KiB: {rel} ({size} bytes)")


def check_crates() -> None:
    crates_dir = ROOT / "crates"
    if not crates_dir.is_dir():
        fail("缺少 crates/ 目录")
        return
    found = {p.name for p in crates_dir.iterdir() if p.is_dir()}
    missing = EXPECTED_CRATES - found
    extra = found - EXPECTED_CRATES
    if missing:
        fail(f"缺少 crate: {sorted(missing)}")
    if extra:
        notes.append(f"新增 crate 未登记（请更新 README 与脚本）: {sorted(extra)}")

    for name in sorted(found):
        manifest = crates_dir / name / "Cargo.toml"
        if not manifest.is_file():
            fail(f"{name}: 缺少 Cargo.toml")
            continue
        data = tomllib.loads(manifest.read_text(encoding="utf-8"))
        for section in ("dependencies", "dev-dependencies", "build-dependencies"):
            for dep, spec in data.get(section, {}).items():
                if not isinstance(spec, dict) or "path" not in spec:
                    fail(f"{name}: {section}.{dep} 不是内部 path 依赖（禁止第三方运行时依赖）")

        src = crates_dir / name / "src"
        for rs in src.rglob("*.rs"):
            text = rs.read_text(encoding="utf-8")
            if name == "yue-abi":
                if "#![deny(unsafe_code)]" not in text:
                    fail(f"{name}: {rs.relative_to(ROOT)} 缺少 #![deny(unsafe_code)]")
                if re.search(r"\bunsafe\s*(\{|fn\b|impl\b|trait\b)", text):
                    fail(f"{name}: {rs.relative_to(ROOT)} 出现 unsafe 块/函数/impl")
            elif "#![forbid(unsafe_code)]" not in text:
                fail(f"{name}: {rs.relative_to(ROOT)} 缺少 #![forbid(unsafe_code)]")
            if name in HOT_CRATES and re.search(r"\bdyn\s+[A-Za-z_&]", text):
                fail(f"{name}: 热路径出现 dyn: {rs.relative_to(ROOT)}")

    lock = ROOT / "Cargo.lock"
    if not lock.is_file():
        fail("缺少 Cargo.lock（需要提交以固定构建）")
        return
    names = set(re.findall(r'^name = "([^"]+)"$', lock.read_text(encoding="utf-8"), re.M))
    external = names - EXPECTED_CRATES
    if external:
        fail(f"Cargo.lock 出现外部包（违反零依赖）: {sorted(external)}")


def check_readme() -> None:
    readme = ROOT / "README.md"
    if not readme.is_file():
        fail("缺少 README.md")
        return
    text = readme.read_text(encoding="utf-8")
    for name in sorted(EXPECTED_CRATES):
        if name not in text:
            fail(f"README 未提到 crate: {name}")
    for word in ("TODO", "TBD", "待补"):
        if word in text:
            notes.append(f"README 含占位词: {word}")


def check_proofs() -> None:
    proofs = ROOT / "proofs"
    if not proofs.is_dir():
        fail("缺少 proofs/")
        return
    lean_files = list(proofs.rglob("*.lean"))
    if not lean_files:
        fail("proofs/ 下没有 .lean 文件")
    for p in lean_files:
        rel = p.relative_to(ROOT)
        text = p.read_text(encoding="utf-8")
        for m in re.finditer(r"\b(sorry|axiom)\b", text):
            line = text[: m.start()].count("\n") + 1
            fail(f"{rel}:{line} 出现 {m.group(0)}（证明不允许占位/自定义公理）")


def main() -> int:
    files = walk_files()
    check_assets_and_size(files)
    check_crates()
    check_readme()
    check_proofs()

    print(f"扫描 {len(files)} 个文件，{len(EXPECTED_CRATES)} 个 crate。")
    for n in notes:
        print(f"NOTE: {n}")
    if errors:
        print(f"\n发现 {len(errors)} 个违规：")
        for e in errors:
            print(f"  ✗ {e}")
        return 1
    print("✓ 仓库治理检查通过")
    return 0


if __name__ == "__main__":
    sys.exit(main())
