"""Reconstruct Lean bank sources from the default Rust resampler, to stdout only."""
import sys
import tempfile
from pathlib import Path

sys.dont_write_bytecode = True
from verify import compile_probe, read_case


def source(u, rows):
    label, k = {147: ("down", 32), 160: ("up", 16)}[u]
    if len(rows) != u or any(len(q) != 2*k+1 for q in rows):
        raise ValueError("phase shape changed; review the proof parameters first")
    lines = [
        "module", "", "public import Fir.BankDefs", "", "@[expose] public section",
        "namespace Fir", "",
        "/- Fixed normalized signed Q31 data, extracted with the default Rust constructor.",
        "   Each row has a separate kernel check; `verify.py RATE` reads these literals",
        "   and compares every integer, row index and length to a fresh Rust build. -/",
        "set_option maxRecDepth 16384", "set_option maxHeartbeats 8000000", "",
    ]
    names = []
    for i, row in enumerate(rows):
        name = f"{label}Row{i}"
        names.append(name)
        lines.extend([
            f"def {name} : List ℤ := {row}",
            f"private theorem {label}Cert{i} : {label}Test {i} {name} := by",
            f"  unfold {label}Test", "  decide +kernel", "",
        ])
    lines.append(f"def {label}Bank : List (List ℤ) := [")
    for i in range(0, u, 8):
        lines.append("  " + ", ".join(names[i:i+8]) + ("]" if i+8 >= u else ","))
    lines.extend([
        "", f"/-- All {u} phases, indexed from zero, including the per-phase DC and size checks. -/",
        f"theorem {label}_checked : Checked {label}Test 0 {label}Bank :=",
    ])
    lines.extend(f"  .cons {label}Cert{i} <|" for i in range(u))
    return "\n".join(lines + [f"  .nil {u}", "", "end Fir", ""])


def main(arg):
    if not __debug__ or arg not in ("147", "160", "--check"):
        raise SystemExit("Use: python bank_source.py 147|160|--check (without -O)")
    with tempfile.TemporaryDirectory(prefix="yue-bank-proof-") as tmp:
        exe = compile_probe(Path(tmp))
        for u in (147, 160):
            if arg not in (str(u), "--check"):
                continue
            d = {147: 160, 160: 147}[u]
            a, b, _, tables, _ = read_case(exe, (300*u, 300*d, 0), [0])
            assert (a, b) == (u, d)
            text = source(u, [q for _, q in tables])
            if arg != "--check":
                sys.stdout.buffer.write(text.encode("utf-8"))
            else:
                path = Path(__file__).resolve().parent / "Fir" / f"Bank{u}.lean"
                if text != path.read_text(encoding="utf-8"):
                    raise SystemExit(f"{path.name} differs from regeneration; do not reuse old bounds")
                print(f"{path.name}: reproducible")


if __name__ == "__main__":
    main(sys.argv[1] if len(sys.argv) == 2 else "")
