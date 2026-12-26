"""Build the restriction of the withdrawal log to the events read by Wire.encode."""
from hashlib import sha256
import argparse
import csv
from pathlib import Path
import sys

base = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(base))
from extract6.generate import projection, replay_data as rd

if not __debug__:
    raise RuntimeError("fixture replay requires assertions")


def fixture():
    f = rd.replay_fixture(rd.WITHDRAWAL_STEM,rd.load_verified_fixtures())
    with (base/"extract6/logs.tsv").open() as fp:
        m = next(x for x in csv.DictReader(fp,delimiter="\t") if x["payment"]=="withdrawal")
    records = set(projection(m,f))
    assert all((q["key"],q["digest"]) in records for q in f["trans_qs"])
    proof = (base/"b3replay/chain-fixtures"/(rd.WITHDRAWAL_STEM+".proof.bin")).read_bytes()
    assert proof == f["proof_bytes"] and len(proof) == 65372
    assert sha256(proof).hexdigest() == "ae8c6915a176868e987d367896b2c9b6be63c7d7881f67198fb8e7470cb9705f"
    return f


def word(b):
    return hex(int.from_bytes(b,"little"))


def data(b):
    parts = [b[i:i+64] for i in range(0,len(b),64)]
    return "List.flatten ["+", ".join(f"unpack {len(p)} {word(p)}" for p in parts)+"]"


def lookup(key, entries):
    if len(entries) == 1:
        i,(k,d) = entries[0]
        assert sha256(k).digest() == d
        return f"(if {key} = {i} then some ({data(k)},{word(d)}) else none)"
    h = len(entries)//2
    return (f"(if {key} < {entries[h][0]} then\n"+lookup(key,entries[:h])+
            " else\n"+lookup(key,entries[h:])+")")


header = """namespace V2.Prover8.Witness
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Run
open V2.ZK3.Campaign.Seeded.Online
open scoped V2.Sound.Concrete
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1100000
set_option exponentiation.threshold 512
set_option linter.style.longLine false
"""
end = "end\nend V2.Prover8.Witness\n"


def source(observe=None):
    f = fixture()
    q = f["trans_qs"]
    events = {}
    for r, slot in ([(r,1+3*r) for r in range(28)]+list(zip(range(30,35),[133,193,196,200,204]))+
                    [(r,227+3*(r-50)) for r in range(50,56)]):
        events[slot] = q[f["row_abs_idx"][r]]
    for j, idx in enumerate(f["row_squeeze_idx"][34]):
        events[205+2*j] = q[idx]
    out = ["import Order8",header]
    def emit(name, entries):
        if observe is not None:
            observe(name, entries)
        body = lookup("k", sorted(entries.items()))
        out.append(f"def {name} (k : ℕ) : Option (Bytes × Digest) :=\n  "+body.replace("\n","\n  "))
    emit("frames",{i:(a['key'],a['digest']) for i,a in events.items()})
    for t, tree in enumerate(f["merkle_trees"]):
        nodes = {}
        for j, leaf in zip(tree["locs"],tree["leaves"],strict=True):
            nodes[2**21+j] = (leaf,sha256(leaf).digest())
        for lvl, pi, left, right, digest in tree["parents"]:
            nodes[2**(20-lvl)+pi] = (b"\x52\x02"+left+right,digest)
        assert nodes[1][1] == tree["root"]
        emit(f"tree{t}",nodes)
    out.append(f"""def log : Log
  | .inr (a,j) => if a = 0 then frames j.val else none
  | .inl ((a,t),v) =>
    if a ≠ 0 then none else
    if t = 0 then tree0 (v.val+1) else if t = 1 then tree1 (v.val+1) else tree2 (v.val+1)

def positions : List ℕ := {f["ord"]}

def loc (k : ℕ) : Line₁ := (Fin.ofNat _ (k/4),Fin.ofNat _ (k%4))
def atLine (i : Fin 21) := loc (positions[i.val]?.getD 0)
def addresses (t : Fin 3) : Locations := fun j => location t (atLine j)

theorem indices : Wire.indices log 0 = atLine := by
  apply order
  · exact (show ∀ i j, atLine i = atLine j → i = j by decide +kernel)
  · decide +kernel

#print axioms indices
""")
    return "\n\n".join(out)+end


def emit_file(src):
    p = argparse.ArgumentParser()
    p.add_argument("output", type=Path)
    p.add_argument("--check", action="store_true")
    args = p.parse_args()
    if args.check:
        if args.output.read_text() != src:
            raise SystemExit("wire source differs")
    else:
        args.output.write_text(src)


if __name__ == "__main__":
    emit_file(source())
