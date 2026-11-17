import AspisPinnedTree1Data
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Pinned
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortFrozenOrder
open PinnedCertificates
attribute [local instance] Classical.propDecidable
theorem tree1Level16_of_recorded (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (runLevel tree1Live16.length tree1Live16 tree1Tail286)).2 =
      some (tree1Live17,tree1Tail286) := by
  have step2 : (eval H (runLevel 2 [] tree1Tail286)).2 = some ([],tree1Tail286) := level_nil H _ _
  have step1 : (eval H (runLevel 3 [(2,reply0789),(3,reply0790)] tree1Tail286)).2 = some ([(1,reply0792)],tree1Tail286) := by
    exact level_pair H 2 2 3 reply0789 reply0790 reply0792 [] tree1Tail286 ([],tree1Tail286) (by constructor <;> omega) (by change H request0792 = reply0792; exact recorded_answer0792 H h) step2
  have step0 : (eval H (runLevel 4 [(0,reply0787),(1,reply0788),(2,reply0789),(3,reply0790)] tree1Tail286)).2 = some ([(0,reply0791),(1,reply0792)],tree1Tail286) := by
    exact level_pair H 3 0 1 reply0787 reply0788 reply0791 [(2,reply0789),(3,reply0790)] tree1Tail286 ([(1,reply0792)],tree1Tail286) (by constructor <;> omega) (by change H request0791 = reply0791; exact recorded_answer0791 H h) step1
  exact step0
#print axioms tree1Level16_of_recorded
end AspisRefine.Pinned
