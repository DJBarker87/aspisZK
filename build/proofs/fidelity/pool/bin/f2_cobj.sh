#!/usr/bin/env bash
# F2 (tool record, not a proof): compile the C files of the import closure of the Aeneas library
# into object files under <out>, four at a time, -O3 -DNDEBUG.
# Usage: f2_cobj.sh <closure.tsv> <out dir>
set -euo pipefail
TCD="${F2_LEAN_TOOLCHAIN:-$HOME/.elan/toolchains/leanprover--lean4---v4.36.0-rc2}"
L="$1"
D="$2"
JOBS="${F2_COBJ_JOBS:-4}"
mkdir -p "$D"
cut -f1,3 "$L" | awk -v D="$D" '{o=D"/"$1".o"; print $2" "o}' > "$D/jobs.txt"
t0=$(date +%s)
: > "$D/failed.txt"
xargs -P "$JOBS" -n 2 sh -c '[ -s "$1" ] || "'"$TCD"'/bin/leanc" -c -O3 -DNDEBUG -o "$1" "$0" 2>> "'"$D"'/cc-errors.log" || echo "FAILED $0" >> "'"$D"'/failed.txt"' < "$D/jobs.txt"
n_obj=$(find "$D" -maxdepth 1 -name '*.o' | wc -l)
n_tot=$(wc -l < "$D/jobs.txt")
n_fail=$(wc -l < "$D/failed.txt")
echo "objects $n_obj of $n_tot; failed $n_fail; wall $(( $(date +%s) - t0 )) s" > "$D/summary.txt"
cat "$D/summary.txt"
[ ! -s "$D/failed.txt" ]
