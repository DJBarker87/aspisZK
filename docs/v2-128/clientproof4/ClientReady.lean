import ClientScheduled
noncomputable section
namespace V2.ClientProof.Workspace
open Aeneas Aeneas.Std AspisV2Client f5w24_prover
open V2.ClientProof.Dispatch
open V2.ClientProof.Interval (pos Seed Output)
open Coupling Coupling.Fourteen.Worker Sound.RO Sound.RO.Exchange
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 400000

variable (H : MultiRho3.Hash) (w : WorkerScratch24)

def checkJob {S : Type} (op : Coordinator.Next S) (p : Phase) (k : S → Slice U8 → Prop) :=
  ∀ state data salt, op = .ok (.Ok (state,data,salt)) →
    evaluation H w p data.deref salt ∧ independent H w p data.deref salt ∧
    ∀ o, Full H w p data.deref salt o → k state o.deref

def pending (s : CPublic) (t : CTrace) (seed : Seed) :=
  checkJob H w (ClientHash.AspisV2Client.f5w24_prover.ProverSessionC1.start_attempt
    (host H) (fast H) s t seed) .c1 fun x a =>
  checkJob H w (ClientHash.AspisV2Client.f5w24_prover.ProverSessionC1.finish_c1
    (host H) (fast H) x a) .c2 fun y b =>
  checkJob H w (ClientHash.AspisV2Client.f5w24_prover.ProverSessionC2.finish_c2
    (host H) (fast H) y b) .folded fun _ _ => True

theorem submit (hw : WorkerScratch24.new = .ok (.Ok w))
    {S : Type} (op : Coordinator.Next S) (p : Phase) (k k' : S → Slice U8 → Prop)
    (h : checkJob H w op p k) (step : ∀ x u, k x u → k' x u) : need H w op p k' := by
  intro x data salt run
  obtain ⟨ev,ind,next⟩ := h x data salt run
  obtain ⟨o,last,ok,_⟩ := runPrefix H w hw p data.deref salt ev _ le_rfl
  exact ⟨o,⟨last,ok⟩,replay H w hw p data.deref salt ev ind,step _ _ (next o ⟨last,ok⟩)⟩

theorem ready (hw : WorkerScratch24.new = .ok (.Ok w)) (s : CPublic) (t : CTrace) (seed : Seed)
    (h : pending H w s t seed) : jobs H w s t seed := by
  unfold jobs
  apply submit H w hw _ _ _ _ h
  intro x a first
  apply submit H w hw _ _ _ _ first
  intro y b second
  exact submit H w hw _ _ _ _ second (fun _ _ _ => trivial)

#print axioms ready
end V2.ClientProof.Workspace
