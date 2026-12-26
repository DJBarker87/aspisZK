#!/usr/bin/env python3
"""Build read-only symlink views of the REPLAY7PRE main-lane object directory.

The cone lanes (clientproof9, arith) expect three separate read-only caches:
PIN5_BASE (the 1,209 port5b modules), BCHLINK_LIB (the ArkLib/BCH/BCHLink
modules) and MAIN (everything else).  The main lane compiles all of them into
one lib/.  Every file below is a symlink to the main-lane object compiled from
the same source bytes; nothing is written through a link.

usage: lane_libs.py MAIN_LIB PIN5_SRC OUT_PIN5_LIB OUT_BCH_LIB OUT_MAIN_LIB
"""
import os
import pathlib
import sys

BCH_TOPS = {"ArkLib", "BCH", "BCHLink", "CompPoly", "Cslib", "PolyFun", "ToCslib", "ToMathlib", "VCVio"}

main_lib, pin5_src, out_pin5, out_bch, out_main = map(pathlib.Path, sys.argv[1:6])
pin5_mods = set()
for p in pin5_src.rglob("*.lean"):
    pin5_mods.add(".".join(p.relative_to(pin5_src).with_suffix("").parts))

counts = {"pin5": 0, "bch": 0, "main": 0}
for f in sorted(main_lib.rglob("*")):
    if not f.is_file():
        continue
    rel = f.relative_to(main_lib)
    mod = ".".join(list(rel.parent.parts) + [rel.name.split(".")[0]])
    top = rel.parts[0].split(".")[0]
    if top in BCH_TOPS:
        dest, key = out_bch, "bch"
    elif mod in pin5_mods:
        dest, key = out_pin5, "pin5"
    else:
        dest, key = out_main, "main"
    target = dest / rel
    target.parent.mkdir(parents=True, exist_ok=True)
    if target.is_symlink() or target.exists():
        target.unlink()
    os.symlink(f, target)
    if f.suffix == ".olean":
        counts[key] += 1
print(counts)
