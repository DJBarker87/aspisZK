"""Project the evaluation conjunct from the checked range specifications."""
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
src = Path(sys.argv[1])
print("""import ClientSubmission
noncomputable section
namespace V2.ClientProof.Interval
open Aeneas Aeneas.Std AspisV2Client f5w24_prover
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 400000""")
for phase in ['c1','c2','folded']:
    text = (src / ('ClientFoldRange.lean' if phase == 'folded' else 'ClientRanges.lean')).read_text()
    field = phase+'Eval'
    spec = text[text.index('def '+field+' '):].split('\n\n')[0]
    assert spec.count('data.val.length = ') == 1
    print(spec.split('data.val.length')[0].replace(field,phase+'Only') + spec.split(' ∧ ',1)[1])

print("""end V2.ClientProof.Interval
namespace V2.ClientProof.Shared
open Lean
set_option maxHeartbeats 4000000 in
run_cmd do
  Lean.Elab.Command.liftCoreM do
    for n in [``V2.ClientProof.Interval.c1Only,``V2.ClientProof.Interval.c2Only,
              ``V2.ClientProof.Interval.foldedOnly] do
      let _ ← (abstractHash n (mkFVar (← mkFreshFVarId)) (mkFVar (← mkFreshFVarId))).run {}
end V2.ClientProof.Shared

namespace V2.ClientProof.Workspace
open Aeneas Aeneas.Std AspisV2Client f5w24_prover
open V2.ClientProof.Interval (Seed)
open Coupling Coupling.Fourteen.Worker Sound.RO Sound.RO.Exchange
variable (H : MultiRho3.Hash) (w : WorkerScratch24)

def sizeOfJob : Phase → Nat
  | .c1 => 131072
  | .c2 => 49152
  | .folded => 12288

def compute (p : Phase) (b : Slice U8) (s : Seed) :=
  match p with
  | .c1 => ClientHash.V2.ClientProof.Interval.c1Only (host H) (fast H) w b s
  | .c2 => ClientHash.V2.ClientProof.Interval.c2Only (host H) (fast H) w b s
  | .folded => ClientHash.V2.ClientProof.Interval.foldedOnly (host H) (fast H) w b s
""")
text = (here/'ClientReady.lean').read_text()
print(text[text.index('def checkJob'):text.index('theorem submit')].replace(
    'checkJob','task').replace('pending','tasks').replace('evaluation','compute'))
print("""theorem combine {S : Type} (op : Coordinator.Next S) (p : Phase) (k k' : S → Slice U8 → Prop)
    (size : Produced (sizeOfJob p) op) (h : task H w op p k)
    (step : ∀ x u, k x u → k' x u) : checkJob H w op p k' := by
  intro x data salt run
  obtain ⟨ev,ind,next⟩ := h x data salt run
  refine ⟨?_,ind,fun o ok => step _ _ (next o ok)⟩
  specialize size x data salt run
  cases p <;> exact ⟨size,ev⟩

theorem submitted (s : CPublic) (t : CTrace) (seed : Seed) (h : tasks H w s t seed) :
    pending H w s t seed := by
  unfold pending
  apply combine H w _ .c1 _ _ (submittedFirst H s t seed) h
  intro x a first
  apply combine H w _ .c2 _ _ (submittedSecond H x a) first
  intro y b second
  exact combine H w _ .folded _ _ (submittedFolded H y b) second (fun _ _ _ => trivial)

#print axioms submitted
end V2.ClientProof.Workspace""")
