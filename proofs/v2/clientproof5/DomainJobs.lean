import DomainFold

namespace V2.ClientProof.Shared
open Lean
set_option maxHeartbeats 4000000 in
run_cmd do
  Lean.Elab.Command.liftCoreM do
    for n in [``V2.ClientProof.Interval.c1Domain,``V2.ClientProof.Interval.c2Domain,
              ``V2.ClientProof.Interval.foldedDomain] do
      let _ ← (abstractHash n (mkFVar (← mkFreshFVarId)) (mkFVar (← mkFreshFVarId))).run {}
end V2.ClientProof.Shared

noncomputable section
namespace V2.ClientProof.Workspace
open Aeneas Aeneas.Std AspisV2Client f5w24_prover
open V2.ClientProof.Dispatch
open V2.ClientProof.Interval (pos Seed Output)
open Coupling Coupling.Fourteen.Worker Sound.RO Sound.RO.Exchange
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 650000

variable (H : MultiRho3.Hash) (w : WorkerScratch24)

theorem replaceDomain (hw : WorkerScratch24.new = .ok (.Ok w))
    (p : Phase) (b : Slice U8) (s : Seed) (i j : Usize) (u : WorkerScratch24)
    (hu : Domain.Shape u.dom) (shared : u.shared1024 = w.shared1024)
    (o : Output) (v : WorkerScratch24) (run : work H p u b s i j = .ok (.Ok o,v)) :
    Domain.Shape v.dom ∧ ∃ last, work H p {u with dom := w.dom} b s i j = .ok (.Ok o,last) := by
  have good := Domain.constructed w hw
  have len : u.shared1024.lo_pts.val.length = 1024 := shared.symm ▸ (workerTable w hw).2.2
  cases p
  · exact ClientHash.V2.ClientProof.Interval.c1Domain (host H) (fast H)
      u {u with dom := w.dom} b s i j o v hu good len rfl run
  · exact ClientHash.V2.ClientProof.Interval.c2Domain (host H) (fast H)
      u {u with dom := w.dom} b s i j o v hu good len rfl run
  · exact ClientHash.V2.ClientProof.Interval.foldedDomain (host H) (fast H)
      u {u with dom := w.dom} b s i j o v hu good len rfl run

def buffers (p : Phase) (b : Slice U8) (s : Seed) :=
  ∀ k : Fin (count p), active p (k.val*chunk p) → ∀ front mid,
    work H p w b s 0#usize (pos (k.val*chunk p)) = .ok (.Ok front,mid) →
      transfer H p b s (k.val*chunk p) ((k.val+1)*chunk p) {prior w p mid with dom := w.dom} w

theorem withDomain (hw : WorkerScratch24.new = .ok (.Ok w)) (p : Phase) (b : Slice U8)
    (s : Seed) (h : buffers H w p b s) : independent H w p b s := by
  intro k active front mid done o v run
  have good := (replaceDomain H w hw p b s _ _ w (Domain.constructed w hw) rfl _ mid done).1
  have shape : Domain.Shape (prior w p mid).dom := by cases p <;> exact good
  have shared : (prior w p mid).shared1024 = w.shared1024 := by cases p <;> rfl
  obtain ⟨last,ok⟩ := (replaceDomain H w hw p b s _ _ _ shape shared o v run).2
  exact h k active front mid done o last ok

def job {S : Type} (op : Coordinator.Next S) (p : Phase) (k : S → Slice U8 → Prop) :=
  ∀ state data salt, op = .ok (.Ok (state,data,salt)) →
    compute H w p data.deref salt ∧ buffers H w p data.deref salt ∧
    ∀ o, Full H w p data.deref salt o → k state o.deref

def bufferJobs (s : CPublic) (t : CTrace) (seed : Seed) :=
  job H w (ClientHash.AspisV2Client.f5w24_prover.ProverSessionC1.start_attempt
    (host H) (fast H) s t seed) .c1 fun x a =>
  job H w (ClientHash.AspisV2Client.f5w24_prover.ProverSessionC1.finish_c1
    (host H) (fast H) x a) .c2 fun y b =>
  job H w (ClientHash.AspisV2Client.f5w24_prover.ProverSessionC2.finish_c2
    (host H) (fast H) y b) .folded fun _ _ => True

theorem restore (hw : WorkerScratch24.new = .ok (.Ok w)) {S : Type}
    (op : Coordinator.Next S) (p : Phase) (k k' : S → Slice U8 → Prop)
    (h : job H w op p k) (step : ∀ x u, k x u → k' x u) : task H w op p k' := by
  intro x data salt run
  obtain ⟨ev,ind,next⟩ := h x data salt run
  exact ⟨ev,withDomain H w hw p _ _ ind,fun o ok => step _ _ (next o ok)⟩

theorem scheduled (hw : WorkerScratch24.new = .ok (.Ok w))
    (s : CPublic) (t : CTrace) (seed : Seed) (h : bufferJobs H w s t seed) : tasks H w s t seed := by
  unfold tasks
  apply restore H w hw _ .c1 _ _ h
  intro x a first
  apply restore H w hw _ .c2 _ _ first
  intro y b second
  apply restore H w hw _ .folded _ _ second
  exact fun _ _ h => h

#print axioms scheduled
end V2.ClientProof.Workspace
