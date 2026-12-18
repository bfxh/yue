"""Check every exported theorem, not just the default build exit status."""
import re
import subprocess
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def audit():
    names = []
    for path in sorted([ROOT / "Fir.lean", *(ROOT / "Fir").glob("*.lean")]):
        text = path.read_text(encoding="utf-8")
        if re.search(r"\b(sorry|admit|axiom|native_decide|unsafe)\b", text):
            raise SystemExit(f"unexpected source token: {path}")
        names.extend(re.findall(r"^(?:@\[simp\] )?theorem (\w+)", text, re.M))
    if not names or len(names) != len(set(names)):
        raise SystemExit("missing or duplicate theorem names")
    with tempfile.TemporaryDirectory(prefix="yue-audit-") as tmp:
        path = Path(tmp) / "Audit.lean"
        lines = ["module", "import Fir"]
        lines.extend(f"#print axioms Fir.{name}" for name in names)
        path.write_text("\n".join(lines) + "\n", encoding="utf-8")
        result = subprocess.run(["lake", "env", "lean", str(path)], cwd=ROOT,
                                text=True, encoding="utf-8", stdout=subprocess.PIPE)
        if result.returncode:
            raise SystemExit(result.stdout)
    used = set()
    for name in names:
        prefix = f"'Fir.{name}' "
        if prefix + "does not depend on any axioms" in result.stdout:
            continue
        match = re.search(re.escape(prefix) + r"depends on axioms:\s*\[([^]]*)\]", result.stdout)
        if not match:
            raise SystemExit(f"no dependency report for {name}: {result.stdout[:500]}")
        deps = {x.strip() for x in match[1].split(",")}
        if deps - ALLOWED:
            raise SystemExit(f"{name}: unexpected dependencies: {deps - ALLOWED}")
        used.update(deps)
    print(f"OK: {len(names)} public theorems; dependencies: {sorted(used)}")


if __name__ == "__main__":
    audit()
