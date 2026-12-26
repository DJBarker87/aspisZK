import ClientFolded
import Sessions

namespace V2.ClientProof.Shared
open Lean
set_option maxHeartbeats 4000000 in
run_cmd do
  Lean.Elab.Command.liftCoreM do
    let _ ← (abstractHash ``V2.ClientProof.Interval.foldedBuffers
      (mkFVar (← mkFreshFVarId)) (mkFVar (← mkFreshFVarId))).run {}
end V2.ClientProof.Shared

noncomputable section
namespace V2.ClientProof.Dispatch
open Aeneas Aeneas.Std AspisV2Client f5w24_prover
open Coupling Coupling.Fourteen.Worker Sound.RO Sound.RO.Exchange
open V2.ClientProof.Interval (pos Seed SameInputs)
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 650000

variable (H : MultiRho3.Hash)

theorem replayFolded (data : Slice U8) (s : Seed) (a b : Nat)
    (u v : WorkerScratch24) (h : SameInputs u v) :
    transfer H .folded data s a b u v :=
  fun out last => ClientHash.V2.ClientProof.Interval.foldedBuffers (host H) (fast H)
    u v data s (pos a) (pos b) out last h

def emptyTable (alloc : Allocation) : Allocation := fun p bytes salt =>
  let r := alloc p bytes salt
  { r with initial := { r.initial with shared1024 := { r.initial.shared1024 with len := 0#usize } } }

theorem noUniformAllocation (s : CPublic) (t : CTrace) (seed : Seed)
    (alloc : Allocation) (state : ProverSessionC1) (bytes : V2.ClientProof.Interval.Output) (salt : Seed)
    (start : ClientHash.AspisV2Client.f5w24_prover.ProverSessionC1.start_attempt
      (host H) (fast H) s t seed = .ok (.Ok (state,bytes,salt))) :
    ¬ prepared H (emptyTable alloc) s t seed := by
  intro h
  obtain ⟨ready,_⟩ := h state bytes salt start
  have bad : 0#usize = 1024#usize := ready.1
  exact (by decide : (0#usize : Usize) ≠ 1024#usize) bad

theorem emptyDispatch (s : CPublic) (t : CTrace) (seed : Seed)
    (alloc : Allocation) (state : ProverSessionC1) (bytes : V2.ClientProof.Interval.Output)
    (salt : Seed) (plan : Plan)
    (start : ClientHash.AspisV2Client.f5w24_prover.ProverSessionC1.start_attempt
      (host H) (fast H) s t seed = .ok (.Ok (state,bytes,salt))) :
    run plan (stages H (emptyTable alloc) s t seed true) = .div := by
  have bad : ¬ Ready H (emptyTable alloc .c1 bytes.deref salt) bytes.deref salt := by
    intro ready
    have eq : 0#usize = 1024#usize := ready.1
    exact (by decide : (0#usize : Usize) ≠ 1024#usize) eq
  simp only [stages,start,branch,Result.match.ok,send,ite_true,dite_eq_right bad,Fourteen.Worker.run]

#print axioms emptyDispatch
#print axioms replayFolded
#print axioms noUniformAllocation
end V2.ClientProof.Dispatch
