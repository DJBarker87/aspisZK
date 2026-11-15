#!/bin/bash
# Status: target not yet established
# Only task-created compiler caches. No wallet or account keys were created by this lane.
set -eu
W=/home/dombarker/project-offloads/future-version-20261111
D=$W/r2i/target
mkdir -p "$W/r2i/results/cache-prune-1"
df -h "$W" > "$W/r2i/results/cache-prune-1/before.txt"
du -sh "$D" >> "$W/r2i/results/cache-prune-1/before.txt"
test "$D" = /home/dombarker/project-offloads/future-version-20261111/r2i/target
rm -rf -- "$D"
df -h "$W" > "$W/r2i/results/cache-prune-1/after.txt"
