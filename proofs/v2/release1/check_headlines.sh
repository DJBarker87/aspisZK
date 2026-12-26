#!/usr/bin/env bash
# Read only the objects of a completed release1 run. Write logs in a new directory.
set -euo pipefail
source "$(dirname "$0")/common.sh"
out="$WORK/headline-audit"
mkdir "$out"
cd "$out"
printf 'name = "auditmain"\n' > lakefile.toml
imports=""
for pkg in keys12 fix11 expiry6 complete10 link10 proof10 proof9 proof8 proof6 proof5 proof4 proof3 proof client local join10 arith10 main_cone10 pin5_vref10 vref10 pin5_above10 bal10 pin5_below10 main_clean10 ext10; do
    imports="$imports:$WORK/run/$pkg/lib"
done
for name in Base Arith Joint; do
    f="Audit$name"
    cp "$V2/release1/$f.lean" .
    lp="${imports#:}:$PIN5_BASE/lib:$WORK/run/cone_lib:$LP_TAIL"
    if [[ $name == Base ]]; then lp="$PIN5_BASE/lib:$LP_TAIL"; fi
    LEAN_PATH="$lp" systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 \
        /usr/bin/time -f '%x %e %M %W' -o "$f.time" lake env lean -j1 -M7000 -DElab.async=false "$f.lean" > "$f.log" 2>&1
done
python3 -B "$V2/replay/check_main.py" --logs "$out"
