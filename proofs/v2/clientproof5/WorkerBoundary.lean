import WorkerCalls
noncomputable section
namespace V2.ClientProof.Interval
open Aeneas Aeneas.Std AspisV2Client f5w24_prover
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 400000

theorem necessary (total : Total) (w : WorkerScratch24) (hw : WorkerScratch24.new = .ok (.Ok w))
    (data : Slice U8) (seed : Seed) (ev : c1Eval w data seed) : reversals := by
  obtain ⟨job,dec⟩ := Decoding.c1Decode data ev.1
  have required (i : Usize) (hi : i.val < 2048) :
      (∃ y, AspisV2Client.core.num.U32.reverse_bits
        (UScalar.cast .U32 (Usize.wrapping_mul i 1024#usize)) = .ok y) ∧
      ∀ j : Usize, j.val < 128 →
      (∃ y, AspisV2Client.core.num.U8.reverse_bits
        (UScalar.cast .U8 (Usize.wrapping_mul 2#usize j)) = .ok y) ∧
      (∃ y, AspisV2Client.core.num.U8.reverse_bits
        (UScalar.cast .U8 (Usize.wrapping_add (Usize.wrapping_mul 2#usize j) 1#usize)) = .ok y) := by
    obtain ⟨_,_,h,_⟩ := c1Success total w hw data seed ev i hi.le
    have size := (Workspace.workerTable w hw).2.1
    have lower : ¬ 0#usize > i := Nat.not_lt.mpr (Nat.zero_le _)
    have upper : ¬ i > 2048#usize := Nat.not_lt.mpr hi.le
    simp only [c1_subtrees_range_24,lower,upper,ite_false,blocks,bind_ok,dec,
      core.result.Result.Insts.CoreOpsTry.branch,lift,alloc.vec.Vec.with_capacity,
      subtreeSize,size,groups] at h
    obtain ⟨⟨d,u,c,s,l,t,o⟩,run,_⟩ := returned h
    obtain ⟨_,_,_,_,_,fill,encode,_⟩ := ev.2 job dec i hi d u c s l t o run
    exact ⟨fillCalls _ _ _ _ fill,encodeCalls _ _ _ _ _ _ _ _ _ _ encode⟩
  exact ⟨fun i hi => (required i hi).1,(required 0#usize (by decide)).2⟩

#print axioms necessary
end V2.ClientProof.Interval

namespace V2.ClientProof.Shared
open Lean
set_option maxHeartbeats 4000000 in
run_cmd do
  Lean.Elab.Command.liftCoreM do
    let _ ← (abstractHash ``V2.ClientProof.Interval.necessary (mkFVar (← mkFreshFVarId))
      (mkFVar (← mkFreshFVarId))).run {}
end V2.ClientProof.Shared

namespace V2.ClientProof.Workspace
open Aeneas Aeneas.Std AspisV2Client f5w24_prover
open V2.ClientProof.Interval (Seed Output reversals)
open Coupling Sound.RO Sound.RO.Exchange
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 400000

theorem submittedCalls (H : MultiRho3.Hash) (w : WorkerScratch24)
    (hw : WorkerScratch24.new = .ok (.Ok w)) (s : CPublic) (t : CTrace) (seed : Seed)
    (jobs : tasks H w s t seed) (state : ProverSessionC1) (bytes : Output) (salt : Seed)
    (run : ClientHash.AspisV2Client.f5w24_prover.ProverSessionC1.start_attempt
      (host H) (fast H) s t seed = .ok (.Ok (state,bytes,salt))) : reversals := by
  have h := (submitted H w s t seed jobs state bytes salt run).1
  exact ClientHash.V2.ClientProof.Interval.necessary (host H) (fast H) (fun _ => ⟨_,rfl⟩)
    w hw bytes.deref salt h

#print axioms submittedCalls
end V2.ClientProof.Workspace
