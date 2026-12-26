#!/usr/bin/env bash
# Run in the new stage.py --compiled-only --with-prover5 output directory.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
base=$(realpath "${PIN5_BASE:?}")
a=$(realpath "${AENEAS_LEAN:?}")
bch=$(realpath "${BCHLINK_LIB:?}")
export PATH="${LEAN_BIN_DIR:?}:$PATH"
export LEAN_PATH="$PWD/lib:$base/lib:$bch:$a/.lake/build/lib/lean"
for pkg in "$a"/.lake/packages/*/.lake/build/lib/lean; do
  LEAN_PATH="$LEAN_PATH:$pkg"
done
for item in lib logs lakefile.toml lake-manifest.json .lake; do
  if [[ -e $item || -L $item ]]; then
    echo "Expected a fresh workspace, found $item" >&2
    exit 1
  fi
done
scope=(systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0)
"${scope[@]}" lean --version | grep -F 'version 4.36.0-rc2,'
(cd "$base/src" && sha256sum --quiet -c "$here/../port5b/compiled6.sha256")
(cd src && sha256sum --quiet -c "$here/../port5b/compiled6.sha256" &&
  sha256sum --quiet -c "$here/../prover-refine5/compiled.sha256")
mkdir lib logs
printf 'name = "prover6"\n' > lakefile.toml
for file in "$here"/*.lean; do
  cp "$file" src/
done
for flag in '' '--check'; do
  "${scope[@]}" python3 -B "$here/fixture.py" src/Withdrawal7.lean ${flag:+"$flag"}
  python3 -B "$here/checkpoint.py" src ${flag:+"$flag"}
done
while read -r name status wall rss swap expected; do
  if [[ $name == module ]]; then continue; fi
  sha=$(sha256sum "src/$name.lean" | cut -d' ' -f1)
  [[ $sha == "$expected" ]] || { echo "Source changed in $name" >&2; exit 1; }
  "${scope[@]}" /usr/bin/time -o "logs/$name.time" -f "$name\t%x\t%e\t%M\t%W\t$sha" \
    lake env lean -j1 -M7000 -DElab.async=false -o "lib/$name.olean" "src/$name.lean" \
    >"logs/$name.log" 2>&1 || { tail -40 "logs/$name.log"; exit 1; }
  cat "logs/$name.time"
  if grep -E 'sorryAx|uses .sorry.|: error|Lean.ofReduceBool|Lean.trustCompiler' "logs/$name.log"; then exit 1; fi
done < "$here/runs.tsv"
python3 "$here/receipts.py" > logs/axioms.tsv
diff -u "$here/axioms.tsv" logs/axioms.tsv
