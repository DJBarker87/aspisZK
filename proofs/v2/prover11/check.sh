#!/usr/bin/env bash
# Start in the fresh work directory produced by stage.sh.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
bash "$here/../prover9/check.sh" --sources
(cd src && awk 'NR>1 {print $6 "  " $1 ".lean"}' "$here/runs.tsv" | sha256sum --quiet -c -)
base=$(realpath "${PIN5_BASE:?}")
a=$(realpath "${AENEAS_LEAN:?}")
bch=$(realpath "${BCHLINK_LIB:?}")
(cd "$base/src" && sha256sum --quiet -c "$here/../port5b/compiled6.sha256")
export PATH="${LEAN_BIN_DIR:?}:$PATH"
export LEAN_PATH="$PWD/lib:$base/lib:$bch:$a/.lake/build/lib/lean"
for pkg in "$a"/.lake/packages/*/.lake/build/lib/lean; do
  LEAN_PATH="$LEAN_PATH:$pkg"
done
scope=(systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0)
"${scope[@]}" lean --version | grep -F 'version 4.36.0-rc2,'
mkdir lib logs
mkdir lib/compose logs/compose
printf 'name = "prover11"\n' >lakefile.toml
while read -r name status wall rss swap sha; do
  if [[ $name == module ]]; then continue; fi
  "${scope[@]}" /usr/bin/time -o "logs/$name.time" -f "$name\t%x\t%e\t%M\t%W\t$sha" \
    lake env lean -j1 -M7000 -DElab.async=false -o "lib/$name.olean" "src/$name.lean" \
    >"logs/$name.log" 2>&1 || { tail -40 "logs/$name.log"; exit 1; }
  cat "logs/$name.time"
done < "$here/runs.tsv"
python3 -B "$here/receipts11.py"
diff -u "$here/axioms.tsv" logs/axioms11.tsv
