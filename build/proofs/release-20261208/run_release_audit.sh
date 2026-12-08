#!/usr/bin/env bash
# Run the release audit files on the build host against the finished release replay objects.
# usage: run_release_audit.sh <replay build dir (…/single)> <audit dir with src/*.lean>
# Each file: own capped scope (MemoryHigh 6G, MemoryMax 8G, swap 0), lean -j1 -M7000, LEAN_PATH as in the replay's
# ENVIRONMENT.txt. Writes <audit>/out/<name>.out and <audit>/AUDITS.tsv (file, exit, wall s, max RSS kB, swap, sha16, sorryAx).
set -uo pipefail
B=${1:?build dir}; A=${2:?audit dir}
O=$HOME/project-offloads; LEAN=$O/base-20261125/work2/toolchain/bin/lean
LP=$(awk '/^LEAN_PATH:/{f=1;next} f&&/^  /{sub(/^  OFFLOADS/,"'"$O"'");gsub(/^ +/,"");printf "%s:",$0}' "$B/ENVIRONMENT.txt")
mkdir -p "$A/out"
printf "file\texit\twall_s\tmax_rss_kb\tswap\tsource_sha16\tsorryAx\n" > "$A/AUDITS.tsv"
for f in "$A"/src/*.lean; do
  n=$(basename "$f" .lean)
  /usr/bin/time -f "TIME %e %M %W" -o "$A/out/$n.time" \
    systemd-run --user --scope -q -p MemoryMax=8G -p MemoryHigh=6G -p MemorySwapMax=0 \
    env LEAN_PATH="$LP" "$LEAN" -j1 -M7000 -DElab.async=false "$f" > "$A/out/$n.out" 2>&1
  ec=$?
  read -r _ wall rss swap < <(tail -1 "$A/out/$n.time")
  s=$(sha256sum "$f" | cut -c1-16)
  grep -q sorryAx "$A/out/$n.out" && so=True || so=False
  printf "%s\t%s\t%s\t%s\t%s\t%s\t%s\n" "$n" "$ec" "$wall" "$rss" "$swap" "$s" "$so" >> "$A/AUDITS.tsv"
done
cat "$A/AUDITS.tsv"
