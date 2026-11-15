#!/bin/bash
# Status: target not yet established. Completed compiler caches only.
set -eu
W=/home/dombarker/project-offloads/future-version-20261111
mkdir -p "$W/r2i/results/reclaim-completed-1"
df -h "$W" > "$W/r2i/results/reclaim-completed-1/before.txt"
for D in "$W/r2i/target" "$W/r2i/x7/target/21257e92f27"; do
  case "$D" in "$W/r2i/target"|"$W/r2i/x7/target/21257e92f27") ;; *) exit 2;; esac
  if [ -d "$D" ]; then du -sh "$D" >> "$W/r2i/results/reclaim-completed-1/before.txt"; rm -rf -- "$D"; fi
done
df -h "$W" > "$W/r2i/results/reclaim-completed-1/after.txt"
