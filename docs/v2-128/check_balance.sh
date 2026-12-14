#!/usr/bin/env bash
set -eu
export PATH="$HOME/.elan/bin:$PATH"
file="$PWD/MaskBalance.lean"
sha256sum "$file"
cd "${BASE_ROOT:-$HOME/project-offloads/base-20261125/work2/aeneas/backends/lean}"
lake env lean --version
/usr/bin/time -f 'exit=%x wall=%e peak_KiB=%M swap=%W' lake env lean -j1 -M4096 "$file"
