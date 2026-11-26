import AspisPrivacyCertificate63_64v2

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-- Exact source-code interpretation of the immediate exhaustion example. -/
theorem streamCode_reject64 (H : Hash) (source : Bool) (seed : State) (n : Nat)
    (block0_added : answer H (.expand source seed 0) = rejectBlock64)
    (block1_added : answer H (.expand source seed 1) = rejectBlock64) :
    eval H (streamCode source seed (n+1) initial) =
      ([((ExtraFrame.expand source seed 0).address,rejectBlock64),
        ((ExtraFrame.expand source seed 1).address,rejectBlock64)],
       ⟨none,⟨2,rejectBlock64,8⟩,[.expand source seed 0,.expand source seed 1]⟩) := by
  rw [streamCode_eval,stream_reject64 H source seed n block0_added block1_added]
  simp only [reads,List.map_cons,List.map_nil,block0_added,block1_added]

/-- Exact source-code interpretation of exhaustion after one acceptance. -/
theorem streamCode_delayed_reject64 (H : Hash) (source : Bool) (seed : State) (n : Nat)
    (block0_added : answer H (.expand source seed 0) = firstAcceptBlock64)
    (block1_added : answer H (.expand source seed 1) = rejectBlock64)
    (block2_added : answer H (.expand source seed 2) = rejectBlock64) :
    eval H (streamCode source seed (n+2) initial) =
      ([((ExtraFrame.expand source seed 0).address,firstAcceptBlock64),
        ((ExtraFrame.expand source seed 1).address,rejectBlock64),
        ((ExtraFrame.expand source seed 2).address,rejectBlock64)],
       ⟨none,⟨3,rejectBlock64,1⟩,[.expand source seed 0,.expand source seed 1,.expand source seed 2]⟩) := by
  rw [streamCode_eval,stream_delayed_reject64 H source seed n block0_added block1_added block2_added]
  simp only [reads,List.map_cons,List.map_nil,block0_added,block1_added,block2_added]

/-- The source stream's failure value alone does not determine its read count.
This is not yet an actual-call same-class/selected-coordinate counterexample. -/
theorem stream_failure_read_counts64 (H H' : Hash) (source : Bool) (seed seed' : State) (n : Nat)
    (old0_added : answer H (.expand source seed 0) = rejectBlock64)
    (old1_added : answer H (.expand source seed 1) = rejectBlock64)
    (new0_added : answer H' (.expand source seed' 0) = firstAcceptBlock64)
    (new1_added : answer H' (.expand source seed' 1) = rejectBlock64)
    (new2_added : answer H' (.expand source seed' 2) = rejectBlock64) :
    let a := eval H (streamCode source seed (n+2) initial)
    let b := eval H' (streamCode source seed' (n+2) initial)
    a.2.value = none ∧ b.2.value = none ∧ a.1.length = 2 ∧ b.1.length = 3 := by
  dsimp only
  rw [show n+2 = (n+1)+1 by omega,
    streamCode_reject64 H source seed (n+1) old0_added old1_added,
    show (n+1)+1 = n+2 by omega,
    streamCode_delayed_reject64 H' source seed' n new0_added new1_added new2_added]
  exact ⟨rfl,rfl,rfl,rfl⟩

#print axioms streamCode_reject64
#print axioms streamCode_delayed_reject64
#print axioms stream_failure_read_counts64
end PTOP.AspisPrivacyCertificate62
