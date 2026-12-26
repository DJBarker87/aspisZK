#!/usr/bin/env bash
# The pin checkers, run on the clean checkout.  pin_check19 runs pin_check18 (the V2-PIN-6 sources, ELF
# hashes, evidence gates and client R12 file list), the PIN-6 retargeting checks of the Lean chain and the
# closure-source check of the R12 client translation (419 files) in the three modes of closure_check6.py.
source "$(dirname "$0")/common.sh"
mkdir -p "$WORK/pins"
rc=0
bash "$V2/pin_check_main.sh" "$REPO" > "$WORK/pins/pin_check_main.log" 2>&1 || rc=1
tail -n 1 "$WORK/pins/pin_check_main.log"
bash "$V2/pin20/pin_check20.sh" "$REPO" > "$WORK/pins/pin_check20.log" 2>&1 || rc=1
tail -n 1 "$WORK/pins/pin_check20.log"
exit $rc
