#!/usr/bin/env bash
# Single-file Lean 4.36.0-rc2 compilation and axiom audit for docs/v2-128/retry5/.
# Runs in a fresh working directory with its own lib/ directory.
# Reuses read-only V2-PIN-5 base objects via LEAN_PATH only (no symlinks or copies into lib/).
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
base=$(realpath "${PIN5_BASE:?}")
a=$(realpath "${AENEAS_LEAN:?}")
bch=$(realpath "${BCHLINK_LIB:?}")
export PATH="${LEAN_BIN_DIR:?}:$PATH"

# Verify pinned V2-PIN-5 prover and verifier translation hashes before loading base oleans.
printf '%s  %s\n' \
  6449e344f37fa40dd838a59e187f14f8378429d3a1eeeb17e64a2ec362a7eaa4 "$base/src/AspisV2/Funs.lean" \
  16506334836f688a1e3bd99a3ca924f08222833447f536cc5aeefe4c4549b267 "$base/src/AspisV2Prover/Funs.lean" \
  | sha256sum --quiet -c -

for item in lib logs src lakefile.toml lake-manifest.json .lake; do
  if [[ -e $item || -L $item ]]; then
    echo "Expected a fresh workspace, found $item"
    exit 1
  fi
done

lean --version | grep -F 'version 4.36.0-rc2,'
mkdir lib logs src
printf 'name = "retry5"\n' > lakefile.toml

export LEAN_PATH="$PWD/lib:$base/lib:$bch:$a/.lake/build/lib/lean"
for pkg in "$a"/.lake/packages/*/.lake/build/lib/lean; do
  LEAN_PATH="$LEAN_PATH:$pkg"
done

scope=(systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0)
printf 'module\texit\twall_s\trss_kib\tswap\tsha256\n' > logs/runs.tsv

for name in Driver Bounds; do
  cp "$here/$name.lean" "src/$name.lean"
  src="src/$name.lean"
  sha=$(sha256sum "$src" | cut -d' ' -f1)
  "${scope[@]}" /usr/bin/time -o "logs/$name.time" -f "$name\t%x\t%e\t%M\t%W\t$sha" \
    lake env lean -j1 -M7000 -DElab.async=false --root=src -o "lib/$name.olean" "$src" \
    >"logs/$name.log" 2>&1 || { cat "logs/$name.time" 2>/dev/null || true; tail -60 "logs/$name.log"; exit 1; }
  cat "logs/$name.time" | tee -a logs/runs.tsv
  if grep -E 'sorryAx|uses .sorry.|: error:' "logs/$name.log"; then
    cat "logs/$name.log"
    exit 1
  fi
done

echo "=== Driver axioms ==="
grep "depends on axioms" logs/Driver.log
echo "=== Bounds axioms ==="
grep "depends on axioms" logs/Bounds.log
