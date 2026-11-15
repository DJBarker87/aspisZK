#!/bin/bash
W=/home/dombarker/project-offloads/future-version-20261111
for P in verifier pool; do echo "== $P: A = pin 677d4b17d78, B = F3 80a44547ef4"; python3 -I $W/y1/bin-tree/y1_llbc_diffpaths.py $W/y1/final/runs/pin-677d4b17d78/$P/charon/out.llbc $W/f3/r2g/x7c/runs/r2g-80a44547ef4/$P/charon/out.llbc; done
