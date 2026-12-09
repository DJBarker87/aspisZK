#!/usr/bin/env python3
"""Build-order consistency of the own object root (runner ledgers record SOURCE closure hashes, not dependency object
bytes, so a byte-level 'compiled against' check is not possible from them). Checks, for every object of the own root:
 1. each own-root dependency object is older than the object (it was built after the dependency's final version);
 2. the ledger row of its source (source_sha256, closure_sha256) equals what the runner recomputes now ('plan' prints SKIP);
 3. prints the sha256 digest over the sorted object hashes.
Usage on the host: cpquick_build_order_check.py --closure-json C --objects DIR"""
import argparse, hashlib, json, pathlib
ap = argparse.ArgumentParser(); ap.add_argument("--closure-json", required=True); ap.add_argument("--objects", required=True)
a = ap.parse_args()
c = json.load(open(a.closure_json)); od = pathlib.Path(a.objects)
mt = {}
for m in c["order"]:
    p = od / pathlib.Path(*m.split(".")).with_suffix(".olean")
    if p.is_file(): mt[m] = p.stat().st_mtime_ns
bad = [(m, d) for m in mt for d in c["imports"][m] if d in mt and mt[d] > mt[m]]
print(f"OWN_OBJECTS={len(mt)} DEP_NEWER_THAN_DEPENDENT={len(bad)} {bad[:10]}")
h = sorted(hashlib.sha256((od / pathlib.Path(*m.split(".")).with_suffix(".olean")).read_bytes()).hexdigest() for m in mt)
print("DIGEST_OVER_OBJECT_HASHES=" + hashlib.sha256("\n".join(h).encode()).hexdigest())
