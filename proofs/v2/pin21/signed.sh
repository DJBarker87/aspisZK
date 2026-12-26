#!/usr/bin/env bash
# Run from the isolated build workspace, after vaultbump/build.sh.
set -euo pipefail
v=$(cd "$(dirname "$0")/.." && pwd)
p=$(realpath "${1:?prepared PIN-6 workspace}")
export RAYON_NUM_THREADS=2
python3 -B - "$v" <<'PY'
from pathlib import Path
import csv, hashlib, sys
v = Path(sys.argv[1])
def pins(n):
    with (v / f"pin{n}/pin{n}-elf.tsv").open() as f:
        return {row["artifact"]: row["sha256"] for row in csv.DictReader(f, delimiter="\t")}
old, new = pins(18), pins(21)
dst = Path("conformance")
dst.mkdir()
for name in ("v2_pin6_fuzz6.rs", "run_fuzz6.sh"):
    text = (v / "fuzz6" / name).read_text()
    for program, digest in new.items():
        assert text.count(old[program]) == 1
        assert hashlib.sha256((Path("elf") / program).read_bytes()).hexdigest() == digest
        text = text.replace(old[program], digest)
    (dst / name).write_text(text.replace("V2-PIN-6", "V2-PIN-7").replace("pin18/pin18", "pin21/pin21"))
PY
bash "$v/vaultbump/suites.sh" "$p" matrix
bash conformance/run_fuzz6.sh . evidence/fuzz6.json
