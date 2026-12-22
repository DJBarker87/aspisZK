#!/usr/bin/env bash
# Run inside an isolated, capped scope. Keep a receipt even for a failed target.
set -euo pipefail
name=${1:?module}
limit=${2:-600}
if [[ $name == Digest14_* ]]; then
    blocks=$(grep -c 'compression (by decide +kernel)' "src/$name.lean")
    # The short digest pilot takes 8.13 s for six blocks, including imports.
    limit=$(( (8478 * blocks + 4999) / 5000 ))
    [[ $name != Digest14_148 ]] || limit=34
    [[ $name != Digest14_160 ]] || limit=17
fi
export PATH="${LEAN_BIN_DIR:?}:$PATH"
export LEAN_PATH="$PWD/lib:${PIN5_BASE:?}/lib:${BCHLINK_LIB:?}:${AENEAS_LEAN:?}/.lake/build/lib/lean"
for pkg in "$AENEAS_LEAN"/.lake/packages/*/.lake/build/lib/lean; do
    LEAN_PATH="$LEAN_PATH:$pkg"
done
cg=/sys/fs/cgroup$(cut -d: -f3 /proc/self/cgroup)
[[ $(cat "$cg/memory.max") == 8589934592 && $(cat "$cg/memory.high") == 6442450944 && $(cat "$cg/memory.swap.max") == 0 ]]
src=src/$name.lean
sha=$(sha256sum "$src" | cut -d' ' -f1)
[[ ! -e lib/$name.olean && ! -L lib && ! -L lib/compose ]]
log="logs/$name.$sha"
(set -C; echo "$limit" > "$log.limit")
options=(-j1 -DElab.async=false)
if [[ $name == Part14_noise_8193 || $name == Part14_legacy_2561 || $name == Part14_d_769 ]]; then options=(-j3 -DElab.async=true); fi
status=0
/usr/bin/time -o "$log.time" -f "$name\t%x\t%e\t%M\t%W\t$sha" \
    timeout -k 5 "$limit" lake env lean "${options[@]}" -M7000 -o "lib/$name.olean" "$src" > "$log.log" 2>&1 || status=$?
tail -1 "$log.time"
if (( status != 0 )); then tail -30 "$log.log"; exit "$status"; fi
if grep -E 'sorryAx|uses .sorry.|: error|Lean.ofReduceBool|Lean.trustCompiler' "$log.log"; then exit 1; fi
