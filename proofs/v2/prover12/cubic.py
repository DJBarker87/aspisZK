"""Compute candidate coefficients for the translated cubic checks."""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "prover11"))
from relations import decic, fixture, rd, recording


def coefficients():
    f = fixture()
    rho = rd.g_of_f(f["coins"]["residual"])
    left, right = [], []
    add, sub, mul = rd.g_add, rd.g_sub, rd.g_mul_m
    for cols, lanes, geom in zip(f["lane_cols"], f["fold_lanes"], f["geom_data"], strict=True):
        raw = []
        for row in cols:
            acc = rd.g_of_f(row[0])
            for c, y in zip(f["coins"]["affineBatch"], row[1:], strict=True):
                acc = add(acc, rd.g_mul_f(y, c))
            raw.append(acc)
        x, y, lx, ly, z = geom["hints"]
        a, b, c, d = raw
        left.append([add(add(a, b), add(c, d)), mul(y, sub(sub(a, b), sub(c, d))),
                     mul(x, sub(add(a, b), add(c, d))), mul(x*y, add(sub(a, b), sub(c, d)))])
        a, b, c, d = lanes
        e, g = mul(lx, sub(a, b)), mul(ly, sub(d, c))
        right.append([add(add(a, b), add(c, d)), add(e, g),
                      mul(z, sub(add(a, b), add(c, d))), mul(z, sub(e, g)),
                      mul(4, lanes[geom["lane"]])])

    def batch(rows):
        return [mul(rd.INV4, rd.g_eval(col, rho)) for col in zip(*rows, strict=True)]

    joint, lines = batch(left), batch(right)
    if rd.g_eval(joint, f["coins"]["fold0"]) != lines[4]:
        raise ValueError("left polynomial")
    if rd.g_eval(lines[:4], f["coins"]["fold1"]) != f["ordered_query_claim"]:
        raise ValueError("right polynomial")
    return joint, lines


def source():
    joint, lines = coefficients()
    header = """import Relation11
import Recorded12
namespace V2.Prover12.Poly
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Prover11.Arith
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4
open aspis_core.field.decic aspis_core.field.quintic
open scoped V2.Sound.Concrete
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

def limbs (d : Decic) := (raw d.lo,raw d.hi)

def eval (x : GNat) (a b c d : Decic) :=
  gAdd (gMul (gAdd (gMul (gAdd (gMul (limbs d) x) (limbs c)) x) (limbs b)) x) (limbs a)
"""
    out = [header]
    for n, values in [("a", joint), ("b", lines)]:
        for i, d in enumerate(values):
            out.append(f"""def {n}{i} : Decic := {decic(d)}
theorem c{n}{i} : CanonG {n}{i} := by unfold CanonG CanonF CanonM31; decide +kernel""")
    out.append("""
def merged := Array.make 4#usize [a0,a1,a2,a3]
def low := Array.make 5#usize [b0.lo,b1.lo,b2.lo,b3.lo,b4.lo]
def high := Array.make 5#usize [b0.hi,b1.hi,b2.hi,b3.hi,b4.hi]

theorem left : eval alpha0 a0 a1 a2 a3 = limbs b4 := by decide +kernel
theorem right : eval alpha1 b0 b1 b2 b3 = queryClaim := by decide +kernel
#print axioms left
#print axioms right
end
end V2.Prover12.Poly
""")
    return "\n".join(out)


if __name__ == "__main__":
    recording.emit([("Cubic12", source())])
