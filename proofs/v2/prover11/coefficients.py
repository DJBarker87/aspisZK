"""Emit one small cumulative identity per pair of entries and one module per round."""
from pathlib import Path
from hashlib import sha256
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "prover9"))
import audit
import recording
from audit import rd


def values(name, data):
    return (f"def {name} : Values := fun j => ([\n  " +
            ",\n  ".join(map(str, data)) + "][j]?).getD gZero\n")


def folded(data, coin):
    return [rd.g_add(a, rd.g_mul_f(coin, rd.g_sub(b,a)))
            for a,b in zip(data[::2], data[1::2], strict=True)]


def generate(root):
    src = (root / "AspisV2Prover/Funs.lean").read_bytes()
    if sha256(src).hexdigest() != "16506334836f688a1e3bd99a3ca924f08222833447f536cc5aeefe4c4549b267":
        raise ValueError("PIN-5 prover")
    f = audit.fixture()
    v = f["final_vec"]
    u = list(audit.initial(src.decode(), f))
    for k in range(6):
        prior = "Pairs11" if k == 0 else f"Pair11_{k-1}"
        out = [f"""import {prior}
namespace V2.Prover11.Arith
open V2.Sound V2.Prover10.Frames V2.Prover9 V2.ProverRefine2
open scoped V2.Sound.Concrete
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
"""]
        if k == 0:
            out.extend([values("v0", v), values("u0", u), """
def supplied : Series := fun j => evalG (u0 j)

def raw (x : AspisV2Prover.aspis_core.field.quintic.Quintic) : FNat :=
  ((limb x 0).val,(limb x 1).val,(limb x 2).val,(limb x 3).val,(limb x 4).val)

theorem initialV : Represents (Size 0) vector v0 := by
  have e : ∀ j : Fin 64, (raw (fm j).lo, raw (fm j).hi) = v0 j.val := by decide +kernel
  intro j hj
  change j < 64 at hj
  rw [vector,dite_eq_left hj,← show (raw (fm ⟨j,hj⟩).lo, raw (fm ⟨j,hj⟩).hi) = v0 j from e ⟨j,hj⟩]
  rfl

theorem initialU : Represents (Size 0) supplied u0 := fun _ _ => rfl

#print axioms initialV
"""])
        a, b = rd.G0, rd.G0
        out.append(f"private theorem s{k}_0 : pairSum v{k} u{k} 0 = (gZero,gZero) := rfl")
        n = len(v)//2
        for j in range(n):
            i = 2*j
            a = rd.g_add(a, rd.g_mul(v[i],u[i]))
            b = rd.g_add(b, rd.g_mul(rd.g_sub(v[i+1],v[i]),rd.g_sub(u[i+1],u[i])))
            out.append(f"""private theorem s{k}_{j+1} : pairSum v{k} u{k} ({j}+1) = ({a},{b}) := by
  rw [pairSum,s{k}_{j}]
  apply Prod.ext <;> decide +kernel""")
        out.append(f"""
theorem total{k} : Total {k} v{k} u{k} = part {k} := by
  have e : 32 / 2^{k} = {n-1}+1 := by decide
  unfold Total
  rw [e,s{k}_{n}]
  decide +kernel

#print axioms total{k}""")
        if k < 5:
            coin = f["coins"]["finalRounds"][k]
            v, u = folded(v,coin), folded(u,coin)
            out.extend([values(f"v{k+1}", v), values(f"u{k+1}", u)])
            out.append(f"""def c{k} : FNat := {coin}

theorem c{k}_ok : coin {k} = c{k} := by decide +kernel""")
            for name in ["v","u"]:
                out.append(f"""theorem {name}{k}_ok : ∀ j : Fin (Size ({k}+1)),
    combine c{k} {name}{k} j.val = {name}{k+1} j.val := by decide +kernel""")
        out.append("end\nend V2.Prover11.Arith\n")
        yield f"Pair11_{k}", "\n\n".join(out)


if __name__ == "__main__":
    recording.emit(generate(Path(sys.argv[1])))
