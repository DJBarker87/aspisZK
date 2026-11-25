import AspisPrivacyCertificate63_64v1

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-- Recovery from the prelude's own actual log is exact, including collisions.
The only ADDED hypothesis names the rejection branch. -/
theorem rejected_prelude_recovery64 (H : Hash) (d : AttemptData) (x : AspisRR.Public)
    (helper : Semantic.Helper) (pad : Semantic.Padding) (enc : Semantic.EncodeC2)
    (mask : Semantic.MaskSum) (why : Rejection)
    (rejected_added : (eval H (preludeProgram14m d x)).2.outcome = .Rejected why) :
    prefixRun7 d x (eval H (preludeProgram14m d x)).1 helper pad enc mask =
      ((eval H (preludeProgram14m d x)).2,none) := by
  have replay := received_subprogram9 H (preludeProgram14m d x) (preludeProgram14m d x)
    (fun av member_added => member_added)
  simp only [prefixRun7,preludeProgram14m] at replay ⊢
  simp only [preludeProgram14m] at rejected_added
  rw [replay,rejected_added]

#print axioms rejected_prelude_recovery64
end PTOP.AspisPrivacyCertificate62
