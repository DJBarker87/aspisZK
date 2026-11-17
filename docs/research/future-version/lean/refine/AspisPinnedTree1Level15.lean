import AspisPinnedTree1Data
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Pinned
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortFrozenOrder
open PinnedCertificates
attribute [local instance] Classical.propDecidable
theorem tree1Level15_of_recorded (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (runLevel tree1Live15.length tree1Live15 tree1Tail286)).2 =
      some (tree1Live16,tree1Tail286) := by
  have step4 : (eval H (runLevel 4 [] tree1Tail286)).2 = some ([],tree1Tail286) := level_nil H _ _
  have step3 : (eval H (runLevel 5 [(6,reply0785),(7,reply0786)] tree1Tail286)).2 = some ([(3,reply0790)],tree1Tail286) := by
    exact level_pair H 4 6 7 reply0785 reply0786 reply0790 [] tree1Tail286 ([],tree1Tail286) (by constructor <;> omega) (by change H request0790 = reply0790; exact recorded_answer0790 H h) step4
  have step2 : (eval H (runLevel 6 [(4,reply0783),(5,reply0784),(6,reply0785),(7,reply0786)] tree1Tail286)).2 = some ([(2,reply0789),(3,reply0790)],tree1Tail286) := by
    exact level_pair H 5 4 5 reply0783 reply0784 reply0789 [(6,reply0785),(7,reply0786)] tree1Tail286 ([(3,reply0790)],tree1Tail286) (by constructor <;> omega) (by change H request0789 = reply0789; exact recorded_answer0789 H h) step3
  have step1 : (eval H (runLevel 7 [(2,reply0781),(3,reply0782),(4,reply0783),(5,reply0784),(6,reply0785),(7,reply0786)] tree1Tail286)).2 = some ([(1,reply0788),(2,reply0789),(3,reply0790)],tree1Tail286) := by
    exact level_pair H 6 2 3 reply0781 reply0782 reply0788 [(4,reply0783),(5,reply0784),(6,reply0785),(7,reply0786)] tree1Tail286 ([(2,reply0789),(3,reply0790)],tree1Tail286) (by constructor <;> omega) (by change H request0788 = reply0788; exact recorded_answer0788 H h) step2
  have step0 : (eval H (runLevel 8 [(0,reply0779),(1,reply0780),(2,reply0781),(3,reply0782),(4,reply0783),(5,reply0784),(6,reply0785),(7,reply0786)] tree1Tail286)).2 = some ([(0,reply0787),(1,reply0788),(2,reply0789),(3,reply0790)],tree1Tail286) := by
    exact level_pair H 7 0 1 reply0779 reply0780 reply0787 [(2,reply0781),(3,reply0782),(4,reply0783),(5,reply0784),(6,reply0785),(7,reply0786)] tree1Tail286 ([(1,reply0788),(2,reply0789),(3,reply0790)],tree1Tail286) (by constructor <;> omega) (by change H request0787 = reply0787; exact recorded_answer0787 H h) step1
  exact step0
#print axioms tree1Level15_of_recorded
end AspisRefine.Pinned
