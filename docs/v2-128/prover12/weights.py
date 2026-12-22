"""Reuse the checked tuple arithmetic independently of certificate inputs."""
from pathlib import Path
import argparse
import sys
from hashlib import sha256

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "prover9"))
import audit


def algebra(src):
    body = (src / "Algebra11.lean").read_text()
    body = body[:body.index("theorem evalF_quinticBasis_symm")]
    return (body.replace("import Reads11", "import OpeningAndFoldRefine")
            .replace("V2.Prover11.Arith", "V2.Prover12.Num")
            + "#print axioms evalG_gMul\nend\nend V2.Prover12.Num\n")


HEADER = """
namespace V2.Prover12.Num
open V2.Sound
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
"""
END = """
end
end V2.Prover12.Num
"""


def circles(c):
    rd = audit.rd
    points = []
    for t in c["ood"]:
        sq = rd.f_mul(t, t)
        inv = rd.f_inv(rd.f_add(rd.F1, sq))
        points.append((rd.f_mul(rd.f_sub(rd.F1, sq), inv), rd.f_mul(rd.f_add(t,t), inv)))
    return points


def fixture(src):
    text = (src / "AspisV2Prover/Funs.lean").read_bytes()
    if sha256(text).hexdigest() != "6dd16b61185fdb73cca750831a60d80c6e7f320bc8902b3c3356f377c46113d8":
        raise ValueError("PIN-5 prover")
    rd = audit.rd
    f = audit.fixture()
    c = f["coins"]
    points = circles(c)
    nodes = []
    for q in f["ord"]:
        x, _ = rd.factored_pt(q // 4 * 4)
        for _ in range(3):
            x = rd.dbl_m(x)
        nodes.append(x)
    u = list(audit.initial(text.decode(), f))
    return "import Dual12\n" + HEADER + f"""
def fixed : Inputs where
  a i := {c["masked"]}.getD i.val fZero
  b i := {points}.getD i.val (fZero,fZero)
  kappa := {c["kappa"]}
  rho := {c["residual"]}
  lam := {c["finalBatch"]}
  u := {c["fold0"]}
  v := {c["fold1"]}
  node i := {nodes}.getD i.val 0

def parameters (i : Fin 3) := {c["ood"]}.getD i.val fZero

def expected (j : ℕ) := {u}.getD j gZero
""" + END


def chunks():
    for j in range(0, 64, 8):
        code = "".join(f"""theorem entry_{i} : result fixed {i} = expected {i} := by decide +kernel
#print axioms entry_{i}
""" for i in range(j, j+8))
        yield f"Entries12_{j}", "import Inputs12\n" + HEADER + code + END


def all_weights():
    imports = "".join(f"import {name}\n" for name, _ in chunks())
    cases = "".join(f"  · exact entry_{i}\n" for i in range(64))
    return imports + HEADER + """
attribute [local irreducible] result expected fixed

theorem checked (i : Fin 64) : result fixed i.val = expected i.val := by
  fin_cases i
""" + cases + """
#print axioms checked
""" + END


def arguments():
    f = audit.fixture()
    c = f["coins"]

    def quintic(t):
        return "Array.make 5#usize [" + ",".join(f"{x}#u32" for x in t) + "]"

    def pair(p):
        return "⟨" + quintic(p[0]) + "," + quintic(p[1]) + "⟩"

    points = circles(c)
    return "import Inputs12\n" + HEADER + """open Aeneas Aeneas.Std AspisV2Prover V2.ProverRefine2 V2.ProverRefine4
open aspis_core.field.quintic aspis_core.field.decic
""" + f"""
def fields (buf : alloc.vec.Vec U8) (st : Block) : ReplayIn where
  buf := buf
  alpha := Array.make 10#usize [{",".join(map(quintic,c["masked"]))}]
  z := Array.make 3#usize [{",".join(map(pair,points))}]
  kappa := {quintic(c["kappa"])}
  rho := {quintic(c["residual"])}
  pair := Array.make 2#usize [{pair(c["fold0"])},{pair(c["fold1"])}]
  queries := Array.make 21#usize [{",".join(f"{i}#u32" for i in f["ord"])}]
  state := st
""" + END


def nodes(src):
    base = Path(__file__).resolve().parents[1] / "b3replay"
    geometry = (base / "Geometry.lean").read_text()
    geom = geometry[geometry.index("def point "):geometry.index("def GoodRow ")]
    rows = (base / "WGeom.lean").read_text()
    facts = []
    cases = []
    for i in range(21):
        lo = rows.index(f"private theorem wFact_lo_{i} :")
        hi = rows.index(f"private theorem wFact_hi_{i} :")
        fact = rows[lo:hi].replace("V2.ZK.Honest", "V2.ZK3.Honest")
        facts.append(fact)
        q, _, _, x, y = fact.split("factored ")[1].split(" :=")[0].split()
        cases.append(f"  · exact checkNode ⟨{i},by decide⟩ {q} {x} {y} (by decide) wFact_lo_{i} (by decide)\n")
    return "import WireAssemblyPart1\nimport Args12\n" + HEADER + """
namespace Node
open V2.ZK3.Honest.Trial.Domain V2.ProverRefine4 V2.ProverRefine2
open Aeneas Aeneas.Std
""" + geom.replace(": Point", ": V2.ZK3.Honest.Trial.Domain.Point") + "".join(facts) + """
attribute [local irreducible] power factored

def query (i : Fin 21) :=
  ((fields (alloc.vec.Vec.new _) (Array.repeat 32#usize 0#u8)).queries.val[i.val]?.getD 0#u32).val

theorem checkNode (i : Fin 21) (q x y : ℕ) (e : query i / 4 * 4 = q)
    (p : factored q = point x y)
    (c : let d := fun a : M => 2 * a ^ 2 - 1
         d (d (d x)) = (fixed.node i : M)) :
    replayNode (query i) = (fixed.node i : M) := by
  rw [replayNode,replayLineZ,e,p]
  exact c

theorem nodes_ok (i : Fin 21) : replayNode (query i) = (fixed.node i : M) := by
  fin_cases i
""" + "".join(cases) + """
#print axioms nodes_ok
end Node
""" + END


def sources(src):
    yield "Num12", algebra(src)
    yield "Inputs12", fixture(src)
    yield from chunks()
    yield "Weights12", all_weights()
    yield "Args12", arguments()
    yield "Nodes12", nodes(src)


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("src", type=Path)
    cli.add_argument("--check", action="store_true")
    args = cli.parse_args()
    for name, contents in sources(args.src):
        file = args.src / (name + ".lean")
        if args.check:
            if file.read_text() != contents:
                raise SystemExit(f"Unexpected contents in {file}")
        else:
            file.write_text(contents)
