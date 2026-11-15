#!/bin/bash
# Status: target not yet established. Completed compiler target only; emitted outputs retained.
set -eu
W=/home/dombarker/project-offloads/future-version-20261111
O=$W/r2i/x7/runs/f75314f3394
[ "$(cat "$O.status")" = 0 ]
[ "$(cat "$W/receipts/R2I-f75314f3394-post-1/exit")" = 0 ]
T=$W/r2i/x7/target/f75314f3394
case "$T" in "$W/r2i/x7/target/f75314f3394") ;; *) exit 2;; esac
du -sh "$T"
rm -rf -- "$T"
df -h "$W"
