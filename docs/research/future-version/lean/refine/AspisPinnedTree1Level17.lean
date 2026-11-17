import AspisPinnedTree1Data
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Pinned
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortFrozenOrder
open PinnedCertificates
attribute [local instance] Classical.propDecidable
theorem tree1Level17_of_recorded (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (runLevel tree1Live17.length tree1Live17 tree1Tail286)).2 =
      some (tree1Live18,tree1Tail286) := by
  have step1 : (eval H (runLevel 1 [] tree1Tail286)).2 = some ([],tree1Tail286) := level_nil H _ _
  have step0 : (eval H (runLevel 2 [(0,reply0791),(1,reply0792)] tree1Tail286)).2 = some ([(0,reply0793)],tree1Tail286) := by
    exact level_pair H 1 0 1 reply0791 reply0792 reply0793 [] tree1Tail286 ([],tree1Tail286) (by constructor <;> omega) (by change H request0793 = reply0793; exact recorded_answer0793 H h) step1
  exact step0
#print axioms tree1Level17_of_recorded
end AspisRefine.Pinned
