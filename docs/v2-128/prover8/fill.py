"""Specialise the same vector and balancing inductions at M31 and QM31."""
import argparse
from pathlib import Path

header = """import Expansion8

namespace V2.Prover8.Fill
open Aeneas Aeneas.Std AspisV2Prover V2.Prover7.Withdrawal
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4
open aspis_prover.state_only_hiding aspis_core.field alloc.vec
open aspis_statement.state_only_poseidon
noncomputable section
set_option maxHeartbeats 700000
set_option maxRecDepth 4096

abbrev Flags := Array Bool 1024#usize
def Inactive (a : Flags) (d : Usize) := Array.index_usize a d = Result.ok false ∧ d.val < 1024

theorem splitReads (n m : ℕ) {s t} (h : Reads (n+m) s t) :
    ∃ u, Reads n s u ∧ Reads m u t := by
  induction n generalizing s with
  | zero => rw [Nat.zero_add] at h; exact ⟨s,rfl,h⟩
  | succ n ih =>
    rw [Nat.succ_add,Reads] at h
    obtain ⟨w,v,hv,tail⟩ := h
    obtain ⟨u,h1,h2⟩ := ih tail
    exact ⟨u,by rw [Reads]; exact ⟨w,v,hv,h1⟩,h2⟩

theorem inc (i : Usize) (hi : i.val < 30000) : (i.wrapping_add 1#usize).val = i.val+1 := by
  rw [Usize.wrapping_add_val_eq,UScalar.size_def,show (1#usize).val = 1 from rfl]
  exact Nat.mod_eq_of_lt (usize_lt_pow_big _ (by omega))

theorem push {T : Type} (v : Vec T) (x : T) (h : v.val.length < 30000) :
    ∃ w, Vec.push v x = Result.ok w ∧ w.val.length = v.val.length+1 := by
  have hlt : v.length < Usize.max := by
    have := usize_max_ge_big 30000 (by decide)
    change v.val.length < Usize.max; omega
  refine ⟨Vec.from (v.val ++ [x]) (by simp; omega),?_,by simp⟩
  simp [Vec.push,hlt]

theorem br {T : Type} (x : T) : core.result.Result.Insts.CoreOpsTry.branch
    (core.result.Result.Ok (E := StateOnlyMaskBuildError) x) =
    Result.ok (core.ops.control_flow.ControlFlow.Continue x) := rfl

theorem scalar {s t} (h : Reads 1 s t) : ∃ w, SeedExpander.m31 alg s = Result.ok (.Ok w,t) := by
  rw [Reads] at h
  obtain ⟨w,u,hu,tail⟩ := h
  rw [Reads] at tail
  exact ⟨w,tail ▸ hu⟩

theorem flag (a : Flags) (i : Usize) (hi : i.val < 1024) :
    Array.index_usize a i = Result.ok (a.val[i.val]'(by rw [a.property]; exact hi)) := by
  have h : i.val < a.val.length := by rw [a.property]; exact hi
  simp [Array.index_usize,List.getElem?_eq_getElem h]
"""
rows = (Path(__file__).resolve().parents[1] / 'prover7/Iterator7.lean').read_text()
rows = rows[rows.index('private theorem trace_rows'):rows.index('private theorem at_aux')]
rows = rows.replace('private theorem','theorem').replace('POOL_V1_PAIR_TRACE_ROWS','STATE_ONLY_POSEIDON_TRACE_ROWS')
rows = rows.replace("usize_lt_pow'", "usize_lt_pow_big")

vector = """
theorem fill_KIND (n : ℕ) (s t : Expander) (v : Vec TYPE) (count i : Usize)
    (len : v.val.length = i.val) (endAt : i.val + n = count.val)
    (bound : count.val ≤ 30000) (h : Reads (WIDTH*n) s t) :
    ∃ w, sample_KIND_into_loop alg s v count i = Result.ok (.Ok (),t,w) ∧ w.val.length = count.val := by
  induction n generalizing s v i with
  | zero =>
    simp only [Reads] at h
    subst t
    refine ⟨v,?_,by omega⟩
    unfold sample_KIND_into_loop
    rw [loop]
    dsimp only [sample_KIND_into_loop.body]
    rw [ite_eq_right (show ¬ i < count from Nat.not_lt.mpr (by omega)),bind_ok]
  | succ n ih =>
    rw [show WIDTH*(n+1)=WIDTH+WIDTH*n by omega] at h
    obtain ⟨u,front,tail⟩ := splitReads WIDTH (WIDTH*n) h
    obtain ⟨x,hx⟩ := DRAW front
    obtain ⟨v',hp,lp⟩ := push v x (by omega)
    have hi := inc i (by omega)
    obtain ⟨w,hw,lw⟩ := ih u v' (i.wrapping_add 1#usize) (by omega) (by omega) tail
    refine ⟨w,?_,lw⟩
    unfold sample_KIND_into_loop
    rw [loop]
    dsimp only [sample_KIND_into_loop.body]
    rw [ite_eq_left (show i < count from (by change i.val < count.val; omega)),hx,prod_bind_ok,br,bind_ok]
    dsimp only
    rw [hp,bind_ok,bind_lift,bind_ok]
    exact hw

#print axioms fill_KIND
"""

def source():
    out = [header,rows]
    for k,w,d in [('m31','1','scalar'),('qm31','4','four')]:
        out.append(vector.replace("WIDTH",w).replace("KIND",k).replace("TYPE",k.upper()).replace("DRAW",d))
    return "\n".join(out)+"\nend\nend V2.Prover8.Fill\n"


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("output", type=Path)
    p.add_argument("--check", action="store_true")
    args = p.parse_args()
    data = source()
    if args.check:
        if data != args.output.read_text():
            raise SystemExit("fill source differs")
    else:
        args.output.write_text(data)
