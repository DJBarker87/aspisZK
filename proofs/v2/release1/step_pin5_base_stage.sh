#!/usr/bin/env bash
# Stages the 1,209 compiled V2-PIN-5 modules (port5b/compiled6.sha256) from the repository and the raw translations.
source "$(dirname "$0")/common.sh"
[[ ! -e "$PIN5_BASE" ]]
python3 -B "$V2/port5b/stage.py" --compiled-only ${PIN6_NOCHECK:+--no-check} \
  --pin5-verifier-dir "$RAW/AspisV2" --pin5-prover-dir "$RAW/AspisV2Prover" "$PIN5_BASE"
mkdir "$PIN5_BASE/lib" "$PIN5_BASE/logs"
echo 'name = "pin5_base"' > "$PIN5_BASE/lakefile.toml"
awk '{print $2}' "$V2/port5b/compiled6.sha256" | sed 's/\.lean$//; s|/|.|g' | sort > "$PIN5_BASE/modules.txt"
wc -l "$PIN5_BASE/modules.txt"
# stage.py writes every repository module next to the compiled ones whatever the flag; the base package is
# exactly the 1,209 compiled modules (the later layers come from MAIN and the other staged trees)
python3 - "$PIN5_BASE" "$V2/port5b/compiled6.sha256" <<'PY'
import sys, pathlib
root = pathlib.Path(sys.argv[1]) / "src"
keep = {l.split(None, 1)[1].strip() for l in open(sys.argv[2])}
gone = 0
for p in list(root.rglob("*.lean")):
    if str(p.relative_to(root)) not in keep:
        p.unlink(); gone += 1
for d in sorted((q for q in root.rglob("*") if q.is_dir()), reverse=True):
    if not any(d.iterdir()): d.rmdir()
left = sum(1 for _ in root.rglob("*.lean"))
print(f"removed {gone} sources outside the compiled list, {left} remain")
assert left == len(keep)
PY
