import AspisPrivacyCertificate63_64w1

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

/-- No arithmetic or opening ask follows an actually rejected prelude.
ADDED rejected_added names only that native prelude branch. -/
theorem afterPrelude_rejected64 {C D : Type} (H : Hash) (a : Nat) (d : AttemptData)
    (x : AspisRR.Public) (history : AspisRR.History) (helper : Semantic.Helper)
    (pad : Semantic.Padding) (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum)
    (a4 : Arith4 C) (a5 : Arith5 D) (why : Rejection)
    (rejected_added : (eval H (preludeProgram14m d x)).2.outcome = .Rejected why) :
    ∃ o, afterPrelude33 a d x history helper pad enc mask a4 a5
      (eval H (preludeProgram14m d x)) = .done o := by
  have replay := received_subprogram9 H (preludeProgram14m d x) (preludeProgram14m d x)
    (fun av member_added => member_added)
  have pm : prefixMaterial4 d x (eval H (preludeProgram14m d x)).1 helper pad enc mask = none := by
    simp only [prefixMaterial4,preludeProgram14m] at replay ⊢
    simp only [preludeProgram14m] at rejected_added
    rw [replay,rejected_added]
  simp only [afterPrelude33,afterPrelude314m,rejected_added,record33,mark33,
    AspisV8R19.OracleProgramOps.bind,List.append_nil,afterPrefix4,pm,afterPrefix6,openingMaterial6]
  exact ⟨_,rfl⟩


#print axioms afterPrelude_rejected64
end PTOP.AspisPrivacyCertificate62
