#!/usr/bin/env python3
"""Check that the Pool translation's solmath_fields items equal the crate's own translation.

  compare_crate_bodies.py POOL_Funs.lean CRATE_Funs.lean

Doc comments are dropped and whitespace is collapsed (Aeneas wraps lines at a fixed width, so
the longer `solmath_fields.` names move line breaks); the Pool's `solmath_fields.` prefix is
removed.  Attributes such as `@[global_simps, irreducible]` are compared.  Exit status 1 if any
Pool item differs from, or is missing in, the crate translation.
"""
import re
import sys


def defs(path: str, prefix: str) -> dict[str, str]:
    t = re.sub(r"/--.*?-/", "", open(path).read(), flags=re.S)
    t = " ".join(t.replace(prefix, "").split())
    out = {}
    for b in re.split(r" (?=(?:@\[[^\]]*\] )*(?:divergent )?def )", t):
        m = re.match(r"(?:@\[[^\]]*\] )*(?:divergent )?def ([\w.]+)", b)
        if m:
            out[m.group(1)] = b
    return out


pool = {k: v for k, v in defs(sys.argv[1], "solmath_fields.").items() if k.startswith(("m31.", "poseidon2."))}
crate = defs(sys.argv[2], "\0")
bad = [k for k in pool if crate.get(k) != pool[k]]
print(f"{len(pool)} solmath_fields items in the Pool translation; {len(pool) - len(bad)} identical to the crate translation")
for k in bad:
    print("DIFFERS:", k)
sys.exit(1 if bad else 0)
