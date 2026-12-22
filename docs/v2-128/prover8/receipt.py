"""Validate the draw order and emit the interior SHA-256 replies as integers."""
import argparse
from hashlib import sha256
from pathlib import Path
from inputs import calls


def source(limit=None):
    keys = calls()
    dig = [sha256(x).digest() for x in keys]
    mask = b"aspis:state-only:private-mask-expand:v1" + dig[5]
    noise = b"UNPROVED:V2:F5W24:TRACE-NOISE" + dig[2677]
    cols = [10926,11951,12976]
    groups = [("legacy",6,2669,mask,8,"mask","allWords"),
              ("noise",2680,8246,noise,8,"noise","headWord")]
    for i, name in zip(cols,["d","h1","h2"]):
        groups.append((name,i+1,1024,dig[i],4,"column","fieldOK"))
    out = ["""import Bounds8
namespace V2.Prover8.Record
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000"""]
    for name, start, size, prefix, width, check, test in groups:
        for j in range(size):
            if keys[start+j] != prefix + j.to_bytes(width,"little"):
                raise ValueError(f"counter mismatch in {name} at {j}")
        values = [int.from_bytes(d,"little") for d in dig[start+1:start+size-1]]
        if limit:
            values = values[:limit]
        terms = []
        for k in range(0,len(values),64):
            part = values[k:k+64]
            tag = f"{name}Piece{k//64}"
            items = ",\n  ".join(hex(v) for v in part)
            out.append(f"""private def {tag} : List ℕ := [
  {items}]
private theorem {tag}_ok : Valid {test} {tag} {len(part)} :=
  {check}_check rfl (by decide +kernel)""")
            terms.append((tag, tag+"_ok"))
        while len(terms) > 1:
            pairs = []
            for i in range(0,len(terms)-1,2):
                (a,x),(b,y) = terms[i:i+2]
                pairs.append((f"({a} ++ {b})",f"(append {x} {y})"))
            terms = pairs + (terms[-1:] if len(terms)%2 else [])
        data, proof = terms[0]
        out.append(f"""def {name} : List ℕ := {data}
theorem {name}_ok : Valid {test} {name} {len(values)} :=
  {proof}
#print axioms {name}_ok""")
    return "\n\n".join(out)+"\nend V2.Prover8.Record\n"


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("output", type=Path)
    p.add_argument("--check", action="store_true")
    p.add_argument("--preflight", action="store_true")
    args = p.parse_args()
    data = source(64 if args.preflight else None)
    if args.check:
        if data != args.output.read_text():
            raise SystemExit("receipt differs")
    else:
        args.output.write_text(data)
