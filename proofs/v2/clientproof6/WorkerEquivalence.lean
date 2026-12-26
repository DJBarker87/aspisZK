import FoldWork
import EncodedJobs

namespace V2.ClientProof.Shared
open Lean
set_option maxHeartbeats 4000000 in
run_cmd do
  Lean.Elab.Command.liftCoreM do
    for n in [``V2.ClientProof.Interval.c1Always,
              ``V2.ClientProof.Interval.c1Replace,
              ``V2.ClientProof.Interval.c2Always,
              ``V2.ClientProof.Interval.c2Replace,
              ``V2.ClientProof.Interval.foldedAlways,
              ``V2.ClientProof.Interval.foldedReplace] do
      let _ ← (abstractHash n (mkFVar (← mkFreshFVarId)) (mkFVar (← mkFreshFVarId))).run {}
end V2.ClientProof.Shared

noncomputable section
namespace V2.ClientProof.Workspace
open Aeneas Aeneas.Std AspisV2Client f5w24_prover
open V2.ClientProof.Dispatch
open V2.ClientProof.Interval (Seed Output reversals pos)
open Coupling Coupling.Fourteen.Worker Sound.RO Sound.RO.Exchange
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 450000
set_option pp.maxSteps 120

variable (H : MultiRho3.Hash) (w : WorkerScratch24)
theorem allBuffers (new : WorkerScratch24.new = .ok (.Ok w)) (calls : reversals)
    (p : Phase) (b : Slice U8) (s : Seed) : encode H w p b s ∧ buffers H w p b s := by
  have good := Domain.constructed w new
  have size := (workerTable w new).2.2
  obtain ⟨h1,h2,h3⟩ := Buffer.sizes w new
  constructor
  · cases p
    · exact ClientHash.V2.ClientProof.Interval.c1Always (host H) (fast H) calls w new b s
    · exact ClientHash.V2.ClientProof.Interval.c2Always (host H) (fast H) calls w new b s
    exact ClientHash.V2.ClientProof.Interval.foldedAlways (host H) (fast H) calls w new b s
  intro k _ front mid done o last run
  cases p
  · have r := ClientHash.V2.ClientProof.Interval.c1Replace (host H) (fast H) calls
    have fit := (r w w b s 0#usize (pos (k.val*chunk .c1)) front mid good h1 h1 size rfl rfl rfl rfl done).1
    exact (r {prior w .c1 mid with dom := w.dom} w b s (pos (k.val*chunk .c1))
      (pos ((k.val+1)*chunk .c1)) o last good fit h1 size rfl rfl rfl rfl run).2
  · have r := ClientHash.V2.ClientProof.Interval.c2Replace (host H) (fast H) calls
    have fit := (r w w b s 0#usize (pos (k.val*chunk .c2)) front mid good h2 h2 size rfl rfl rfl rfl done).1
    exact (r {prior w .c2 mid with dom := w.dom} w b s (pos (k.val*chunk .c2))
      (pos ((k.val+1)*chunk .c2)) o last good fit h2 size rfl rfl rfl rfl run).2
  · have r := ClientHash.V2.ClientProof.Interval.foldedReplace (host H) (fast H) calls
    have fit := (r w w b s 0#usize (pos (k.val*chunk .folded)) front mid good h3 h3 size rfl rfl rfl done).1
    exact (r {prior w .folded mid with dom := w.dom} w b s (pos (k.val*chunk .folded))
      (pos ((k.val+1)*chunk .folded)) o last good fit h3 size rfl rfl rfl run).2

def requiredCalls (s : CPublic) (t : CTrace) (seed : Seed) :=
  ∀ state bytes salt, ClientHash.AspisV2Client.f5w24_prover.ProverSessionC1.start_attempt
    (host H) (fast H) s t seed = .ok (.Ok (state,bytes,salt)) → reversals

theorem workerIff (new : WorkerScratch24.new = .ok (.Ok w))
    (s : CPublic) (t : CTrace) (seed : Seed) :
    readyJobs H w s t seed ↔ requiredCalls H s t seed := by
  refine ⟨fun h => h.2,fun h => ⟨?_,h⟩⟩
  intro x a f first
  have all := allBuffers H w new (h x a f first)
  refine ⟨(all .c1 _ _).1,(all .c1 _ _).2,?_⟩
  intro _ _ _ b g _
  refine ⟨(all .c2 _ _).1,(all .c2 _ _).2,?_⟩
  intro _ _ _ c k _
  exact ⟨(all .folded _ _).1,(all .folded _ _).2,fun _ _ => trivial⟩

#print axioms workerIff
end V2.ClientProof.Workspace
