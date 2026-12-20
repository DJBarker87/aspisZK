#!/usr/bin/env bash
# Run in a fresh directory with the prepared libraries. --check only validates local sources.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
if [[ -n "$(ls -A)" ]]; then
  echo "Use an empty build directory" >&2
  exit 1
fi
python3 -B "$src/transfer.py"
python3 -B "$src/evaluate.py" --check
while IFS=$'\t' read -r file status seconds peak swaps hash revision; do
  [[ "$file" == target ]] && continue
  if [[ "$file" != Transfer.lean ]]; then cp "$src/$file" .; fi
  [[ "$(shasum -a 256 "$file" | cut -d' ' -f1)" == "$hash" ]]
done < "$src/runs.tsv"
if [[ "${1:-}" == --check ]]; then exit 0; fi
while IFS=$'\t' read -r cache name hash; do
  [[ "$cache" == cache ]] && continue
  path=${!cache}
  test -f "$path/lib/${name%.lean}.olean"
  [[ "$(sha256sum "$path/src/$name" | cut -d' ' -f1)" == "$hash" ]]
done < "$src/inputs.tsv"
export PATH="$LEAN_BIN_DIR:$PATH"
export LEAN_PATH="$PWD:$BCHLINK/lib:$FORWARD/lib:$COST/lib:$COST2/lib:$AENEAS_LEAN/.lake/build/lib/lean"
for dep in "$AENEAS_LEAN"/.lake/packages/*; do
  LEAN_PATH="$LEAN_PATH:$dep/.lake/build/lib/lean"
done
LEAN_PATH="$LEAN_PATH:$PRIV/lib:$COST3/lib:$COST2REF/lib"
printf 'name = "campaign"\n' > lakefile.toml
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
cmp Audit.out "$src/statements.txt"
python3 -B - "$src" <<'PY'
import csv, re, sys
from pathlib import Path
src = Path(sys.argv[1])
rows = list(csv.DictReader((src/'axioms.tsv').open(), delimiter='\t'))
for file in dict.fromkeys(row['target'] for row in rows):
    output = Path(file).with_suffix('.out').read_text()
    records = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", output)
    if [(name, ' '.join(ax.split())) for name, ax in records] != [
        (row['name'], row['axioms']) for row in rows if row['target'] == file
    ]:
        raise SystemExit('Axiom mismatch in ' + file)
PY
