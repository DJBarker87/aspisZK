import AspisPrivacyCertificate63_69fn
noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
/-- Pure stopped-match projection. ADDED facts describe only its explicit
recovered prefix, accepted branch, and stopped semantic run. -/
theorem finish_stopped_tag69 {C D : Type} (s : CallInputs21 C D) (d : AttemptData)
    (pad : Semantic.Padding) (rs : List (Bytes × State)) (o : Result6)
    (p : Prelude.Result) (ready : Ready) (run : Semantic.Run) (why : Semantic.Stop)
    (prefix_added : prefixRun7 d s.publicInput rs s.helper pad (backbone21 s).encodeC2 (backbone21 s).maskSum = (p,some run))
    (accepted_added : p.outcome = .Accepted ready)
    (stopped_added : run.outcome = .stopped why) :
    (finishAttempt21 s d pad rs o).outcome = semanticFailure21 why := by
  unfold finishAttempt21
  dsimp only
  rw [prefix_added,accepted_added]
  dsimp only
  rw [stopped_added]
#print axioms finish_stopped_tag69
end PTOP.AspisPrivacyCertificate62
