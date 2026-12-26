#!/usr/bin/env bash
# Compiles every module of the PIN-5 base into the fresh object directory pin5_base/lib.  The search path holds
# only that directory and the pinned dependency packages.
source "$(dirname "$0")/common.sh"
python3 -B "$V2/release1/build_modules.py" "$PIN5_BASE" "$LP_TAIL" "$PIN5_BASE/modules.txt" --workers "$CONE_WORKERS"
