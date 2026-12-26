"""Instantiate both padded relation rounds with the recorded limbs."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "prover9"))
import recording
from log import fixture, rd


def decic(d):
    def field(f):
        return "Array.make 5#usize [" + ",".join(f"{x}#u32" for x in f) + "]"
    return f"⟨{field(d[0])},{field(d[1])}⟩"


def source():
    f = fixture()
    batches = []
    for ans in f["answers"][:7]:
        acc = rd.g_of_f(ans[0])
        for x,y in zip(f["coins"]["affineBatch"],ans[1:],strict=True):
            acc = rd.g_add(acc,rd.g_mul_f(y,x))
        batches.append(acc)
    claim = rd.g_eval([f["inactive_claim"]]+batches,rd.g_of_f(f["coins"]["kappa"]))
    out = ["""import Rounds11
namespace V2.Prover11.Arith
open Aeneas Aeneas.Std AspisV2Prover V2.Sound
open V2.ProverRefine2 V2.ProverRefine4 V2.Prover10.Frames V2.Prover9 V2.Prover8.Witness
open aspis_core.field.decic f5w24_one_tx
open scoped V2.Sound.Concrete
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096
attribute [local irreducible] paddedVec padded body round0 round1

def claim0 : GNat := """ + str(claim)]
    for i, name in enumerate(["first", "second"]):
        cs = f[name+"_raw"]
        alpha = f["coins"]["fold"+str(i)]
        nxt = f[name+"_out"]
        if len(cs) != 6:
            raise ValueError("wrong number of coefficients")
        out.append(f"""def alpha{i} : GNat := {alpha}
def claim{i+1} : GNat := {nxt}
def cs{i} (j : Fin 6) : Decic := ([
  """ + ",\n  ".join(map(decic,cs)) + f"""][j.val]?).getD Decic.ZERO
def g{i} (j : Fin 6) : GNat := (raw (cs{i} j).lo,raw (cs{i} j).hi)

theorem eval{i} : horner alpha{i} claim{i} g{i} = claim{i+1} := by
  unfold horner""")
        c4 = rd.g_sub(rd.g_div_m(claim,4),cs[0])
        out.append(f"  rw [show gSub (gMul claim{i} quarter) (g{i} 0) = {c4} by decide +kernel]")
        prev = f"g{i} 5"
        a = cs[5]
        for k in reversed(range(6)):
            b = (cs + [None])[k] if k < 4 else (cs[4] if k == 5 else c4)
            a = rd.g_add(b,rd.g_mul(alpha,a))
            first = str(c4) if k == 4 else f"g{i} {min(k,4)}"
            out.append(f"  have t{k} : gAdd ({first}) (gMul alpha{i} ({prev})) = {a} := by decide +kernel")
            prev = str(a)
        if a != nxt:
            raise ValueError("mismatched evaluation")
        out.append("  rw [t5,t4,t3,t2,t1,t0]\n  rfl")
        claim = nxt
        data = "foldsPart2" if i == 0 else "(foldsPart3.drop 32)"
        out.append(f"""
theorem run{i} (x y : Decic) (hx : CanonG x) (hy : CanonG y)
    (xa : absG x = evalG alpha{i}) (yb : absG y = evalG claim{i}) :
    ∃ w, finish_relation_round_g round{i} x y = Result.ok (.Ok w) ∧ CanonG w ∧
      absG w = evalG claim{i+1} := by
  have hlen : round{i}.val.length = 240 := by
    have h := congrArg List.length r{i}
    simpa only [bytes,List.length_map,List.length_drop,foldsPart{i+2}_len] using h
  have e : ∀ k : Fin 6, ({data}.drop (40*k.val)).take 40 = decicBytes (cs{i} k) := by
    decide +kernel
  rw [← eval{i}]
  exact finish _ cs{i} (by unfold CanonG CanonF CanonM31; decide +kernel) hlen
    (by rw [r{i}]; exact e) _ _ hx hy xa yb

#print axioms eval{i}
#print axioms run{i}""")
    out.append(f"""def queryClaim : GNat := {f["ordered_query_claim"]}

theorem combine_claims (rel query : Decic) (hr : CanonG rel) (hq : CanonG query)
    (er : absG rel = evalG claim2) (eq : absG query = evalG queryClaim) :
    decicBytes rel ++ decicBytes query = fixture.claims := by
  rw [← pack_bytes rel hr,← pack_bytes query hq,er,eq,pack_ok,pack_ok]
  decide +kernel

#print axioms combine_claims
end
end V2.Prover11.Arith
""")
    return "\n".join(out)


if __name__ == "__main__":
    recording.emit([("Relation11", source())])
