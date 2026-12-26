#!/usr/bin/env bash
# Run from the fresh directory populated by port5b/stage.py --compiled-only --with-prover5.
# PIN5_BASE contains src/ and lib/ for the 1,209 port5b dependencies only.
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
    echo "Expected a fresh workspace, found $item"
    exit 1
  fi
done
lean --version | grep -F 'version 4.36.0-rc2,'
(cd "$base/src" && sha256sum --quiet -c "$here/../port5b/compiled6.sha256")
(cd src && sha256sum --quiet -c "$here/../port5b/compiled6.sha256" && sha256sum --quiet -c "$here/compiled.sha256")
mkdir lib logs
printf 'name = "prover6"\n' > lakefile.toml
scope=(systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0)
while read -r name _; do
  if [[ $name == module ]]; then continue; fi
  sha=$(sha256sum "src/$name.lean" | cut -d' ' -f1)
  "${scope[@]}" /usr/bin/time -o "logs/$name.time" -f "$name\t%x\t%e\t%M\t%W\t$sha" \
    lake env lean -j1 -M7000 -DElab.async=false -o "lib/$name.olean" "src/$name.lean" \
    >"logs/$name.log" 2>&1 || { tail -40 "logs/$name.log"; exit 1; }
  cat "logs/$name.time"
  if grep -E 'sorryAx|uses .sorry.|: error:' "logs/$name.log"; then exit 1; fi
done < "$here/runs.tsv"
"${scope[@]}" /usr/bin/time -o logs/audit.time -f 'audit\t%x\t%e\t%M\t%W' \
  strace -f -e trace=openat -o logs/openat.log lean -j1 -M7000 -DElab.async=false "$here/audit/Probe.lean" \
  >logs/audit.log 2>&1
python3 "$here/receipts6.py" "$base" "$bch" "$a" "$LEAN_BIN_DIR"
