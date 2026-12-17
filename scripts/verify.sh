#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."

for tool in lake lean bwrap python3; do
  command -v "$tool" >/dev/null || { echo "Missing $tool" >&2; exit 1; }
done
prefix=$(lean --print-prefix)
for kernel in leanexport leanchecker nanoda_bin con-ron; do
  test -x "$prefix/bin/$kernel" || { echo "Missing $kernel in $prefix" >&2; exit 1; }
done
# Fetch only the external modules actually imported by this project.
mapfile -t mathlib_imports < <(python3 - <<'PY'
from pathlib import Path
import re
paths = [Path("Challenge.lean"), Path("Solution.lean"), *Path("Closure").glob("*.lean")]
modules = set()
for path in paths:
    modules.update(re.findall(r"(?m)^(?:public )?import (Mathlib\.[\w.]+)$", path.read_text()))
print(*sorted(modules), sep="\n")
PY
)
lake exe cache get "${mathlib_imports[@]}"
lake build Challenge Solution
python3 scripts/test.py
# Use the bundled kernels by default, or reproduce the recorded con-ron run.
config=$(mktemp)
trap 'rm -f "$config"' EXIT
python3 - "$prefix" "$config" <<'PY'
from pathlib import Path
import hashlib, json, os, sys
prefix = Path(sys.argv[1]) / "bin"
config = json.loads(Path("comparator.json").read_text())
con_ron = prefix / "con-ron"
if os.getenv("PALOMAR_CON_RON"):
    con_ron = Path(os.environ["PALOMAR_CON_RON"]).resolve(strict=True)
    if hashlib.sha256(con_ron.read_bytes()).hexdigest() != "ef7244959fe53aa85dfab5ce08ae0d53c3830f24258871620c8c10957287d5de":
        raise SystemExit("PALOMAR_CON_RON does not match the recorded Linux checker")
config["external_kernels"] = {
    "con-ron": [str(con_ron), "--jobs=2", "--verified"],
    "nanoda": [str(prefix / "nanoda_bin")],
}
Path(sys.argv[2]).write_text(json.dumps(config))
PY
lake comparator --config "$config"
