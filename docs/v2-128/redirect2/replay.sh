#!/usr/bin/env bash
# Run in an empty build directory with the prepared caches.
# --check validates local sources and the exact nine-point grid without Lean.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
prior="$src/../campaign"
redir="$src/../redirect"
python3 -B "$src/evaluate.py" --check
python3 -B - "$src" <<'CHECK'
import csv, hashlib, subprocess, sys
from pathlib import Path
src = Path(sys.argv[1])
for row in csv.DictReader((src / "runs.tsv").open(), delimiter="\t"):
    path = Path(row["target"])
    if path.stem == "Witness":
        data = subprocess.check_output([sys.executable, "-B", str(src / "witness.py")])
    else:
        data = (src / path).read_bytes()
    if hashlib.sha256(data).hexdigest() != row["source_sha256"]:
        raise SystemExit("Source mismatch in " + str(path))
print("Verified all seven Lean sources")
CHECK
if [[ "${1:-}" == --check ]]; then exit 0; fi
if [[ -n "$(ls -A)" ]]; then
  echo "Use an empty build directory" >&2
  exit 1
fi
while IFS=$'\t' read -r file status seconds peak swaps hash revision; do
  [[ "$file" == target ]] && continue
  test -f "$CAMPAIGN/${file%.lean}.olean"
  [[ "$(sha256sum "$CAMPAIGN/$file" | cut -d' ' -f1)" == "$hash" ]]
done < "$prior/runs.tsv"
while IFS=$'\t' read -r file status seconds peak swaps hash revision; do
  [[ "$file" == target ]] && continue
  test -f "$REDIRECT/${file%.lean}.olean"
  [[ "$(sha256sum "$REDIRECT/$file" | cut -d' ' -f1)" == "$hash" ]]
done < "$redir/runs.tsv"
python3 -B "$src/witness.py" > Witness.lean
cp "$src"/*.lean .
while IFS=$'\t' read -r cache name hash; do
  [[ "$cache" == cache ]] && continue
  path=${!cache}
  test -f "$path/lib/${name%.lean}.olean"
  [[ "$(sha256sum "$path/src/$name" | cut -d' ' -f1)" == "$hash" ]]
done < "$prior/inputs.tsv"
[[ "$(sha256sum "$PRIV/src/Priv/P15/NonVacuity.lean" | cut -d' ' -f1)" == \
  b6798a5899e7aee97ec0c5b692d6f1253ed6a6a036b84504d57f37a783572124 ]]
test -f "$PRIV/lib/Priv/P15/NonVacuity.olean"
export PATH="$LEAN_BIN_DIR:$PATH"
export LEAN_PATH="$PWD:$REDIRECT:$CAMPAIGN:$BCHLINK/lib:$FORWARD/lib:$COST/lib:$COST2/lib:$AENEAS_LEAN/.lake/build/lib/lean"
for dep in "$AENEAS_LEAN"/.lake/packages/*; do
  LEAN_PATH="$LEAN_PATH:$dep/.lake/build/lib/lean"
done
LEAN_PATH="$LEAN_PATH:$PRIV/lib:$COST3/lib:$COST2REF/lib"
printf 'name = "redirect2"\n' > lakefile.toml
scope=(systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0)
"${scope[@]}" lake env lean --version | grep -F '4.36.0-rc2'
while IFS=$'\t' read -r file rest; do
  [[ "$file" == target ]] && continue
  unit=${file%.lean}
  echo "$file"
  "${scope[@]}" /usr/bin/time -o "$unit.time" -f '%x %e %M %W' \
    lake env lean -j1 -M7000 -DElab.async=false -o "$unit.olean" "$file" > "$unit.out" 2>&1
  cat "$unit.time"
done < "$src/runs.tsv"
python3 -B - "$src" <<'PY'
import csv, re, sys
from pathlib import Path
src = Path(sys.argv[1])
rows = list(csv.DictReader((src / "axioms.tsv").open(), delimiter="\t"))
for file in dict.fromkeys(row["target"] for row in rows):
    output = Path(file).with_suffix(".out").read_text()
    records = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", output)
    if [(name, " ".join(ax.split())) for name, ax in records] != [
        (row["name"], row["axioms"]) for row in rows if row["target"] == file
    ]:
        raise SystemExit("Axiom mismatch in " + file)
print("Verified all axiom checks")
PY
