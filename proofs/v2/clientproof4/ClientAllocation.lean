import ClientConstructor
import Sessions
noncomputable section
namespace V2.ClientProof.Workspace
open Aeneas Aeneas.Std AspisV2Client f5w24_prover
open V2.ClientProof.Dispatch
open scoped Classical
open V2.ClientProof.Interval (pos Seed Output)
open Coupling Coupling.Fourteen.Worker Sound.RO Sound.RO.Exchange
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 300000

-- A separate initial value for each ticket. Successful calls of new return
-- the same value because there is no argument or incoming state.
def fresh (w : WorkerScratch24) : Allocation := fun _ _ _ => ⟨w,fun _ => w⟩

theorem unique (w : WorkerScratch24) (hw : WorkerScratch24.new = .ok (.Ok w))
    (a : Allocation)
    (initial : ∀ p b s, WorkerScratch24.new = .ok (.Ok (a p b s).initial))
    (each : ∀ p b s k, WorkerScratch24.new = .ok (.Ok ((a p b s).scratch k))) :
    a = fresh w := by
  funext p b s
  have hi := core.result.Result.Ok.inj (Result.ok_injective ((initial p b s).symm.trans hw))
  have hs : (a p b s).scratch = fun _ => w :=
    funext fun k => core.result.Result.Ok.inj (Result.ok_injective ((each p b s k).symm.trans hw))
  unfold fresh
  rw [← hs,← hi]

variable (H : MultiRho3.Hash) (w : WorkerScratch24)

def Full (p : Phase) (b : Slice U8) (s : Seed) (o : Output) :=
  ∃ last, work H p w b s 0#usize (pos (units p)) = .ok (.Ok o,last)

def Replay (p : Phase) (b : Slice U8) (s : Seed) :=
  ∀ k : Fin (count p), ∀ front mid,
    work H p w b s 0#usize (pos (k.val*chunk p)) = .ok (.Ok front,mid) →
      if active p (k.val*chunk p) then
        transfer H p b s (k.val*chunk p) ((k.val+1)*chunk p) mid w
      else mid.sub_buf.slice.val.length = w.sub_buf.slice.val.length

theorem readyIff (hw : WorkerScratch24.new = .ok (.Ok w)) (p : Phase) (b : Slice U8) (s : Seed) :
    Ready H (fresh w p b s) b s ↔ (∃ o, Full H w p b s o) ∧ Replay H w p b s :=
  ⟨fun h => h.2,fun h => ⟨(workerTable w hw).2.1,h⟩⟩

def need {S : Type} (op : Coordinator.Next S) (p : Phase) (k : S → Slice U8 → Prop) :=
  ∀ state data salt, op = .ok (.Ok (state,data,salt)) →
    ∃ o, Full H w p data.deref salt o ∧ Replay H w p data.deref salt ∧ k state o.deref

theorem submitIff (hw : WorkerScratch24.new = .ok (.Ok w))
    {S : Type} (op : Coordinator.Next S) (p : Phase) (k : S → Slice U8 → Prop) :
    reached H (fresh w) op p k ↔ need H w op p k := by
  constructor
  · intro h x b s run
    obtain ⟨r,next⟩ := h x b s run
    exact ⟨_,r.2.1.choose_spec,r.2.2,next⟩
  intro h x b s run
  obtain ⟨o,⟨u,ok⟩,replay,next⟩ := h x b s run
  have r := (readyIff H w hw p b.deref s).mpr ⟨⟨o,u,ok⟩,replay⟩
  refine ⟨r,?_⟩
  obtain ⟨v,ok'⟩ := r.2.1.choose_spec
  have eq : whole H _ _ _ r = o := core.result.Result.Ok.inj
    (congrArg Prod.fst (Result.ok_injective (ok'.symm.trans ok)))
  rw [eq]
  exact next

def jobs (s : CPublic) (t : CTrace) (seed : Seed) :=
  need H w (ClientHash.AspisV2Client.f5w24_prover.ProverSessionC1.start_attempt
    (host H) (fast H) s t seed) .c1 fun x a =>
  need H w (ClientHash.AspisV2Client.f5w24_prover.ProverSessionC1.finish_c1
    (host H) (fast H) x a) .c2 fun y b =>
  need H w (ClientHash.AspisV2Client.f5w24_prover.ProverSessionC2.finish_c2
    (host H) (fast H) y b) .folded fun _ _ => True

theorem preparedIff (hw : WorkerScratch24.new = .ok (.Ok w))
    (s : CPublic) (t : CTrace) (seed : Seed) :
    prepared H (fresh w) s t seed ↔ jobs H w s t seed := by
  simp only [prepared,jobs,submitIff H w hw]

#print axioms unique
#print axioms preparedIff
end V2.ClientProof.Workspace
