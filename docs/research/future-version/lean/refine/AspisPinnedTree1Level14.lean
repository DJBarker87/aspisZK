import AspisPinnedTree1Data
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Pinned
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortFrozenOrder
open PinnedCertificates
attribute [local instance] Classical.propDecidable
theorem tree1Level14_of_recorded (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (runLevel tree1Live14.length tree1Live14 tree1Tail283)).2 =
      some (tree1Live15,tree1Tail286) := by
  have step8 : (eval H (runLevel 5 [] tree1Tail286)).2 = some ([],tree1Tail286) := level_nil H _ _
  have step7 : (eval H (runLevel 6 [(14,reply0777),(15,reply0778)] tree1Tail286)).2 = some ([(7,reply0786)],tree1Tail286) := by
    exact level_pair H 5 14 15 reply0777 reply0778 reply0786 [] tree1Tail286 ([],tree1Tail286) (by constructor <;> omega) (by change H request0786 = reply0786; exact recorded_answer0786 H h) step8
  have step6 : (eval H (runLevel 7 [(12,reply0775),(13,reply0776),(14,reply0777),(15,reply0778)] tree1Tail286)).2 = some ([(6,reply0785),(7,reply0786)],tree1Tail286) := by
    exact level_pair H 6 12 13 reply0775 reply0776 reply0785 [(14,reply0777),(15,reply0778)] tree1Tail286 ([(7,reply0786)],tree1Tail286) (by constructor <;> omega) (by change H request0785 = reply0785; exact recorded_answer0785 H h) step7
  have step5 : (eval H (runLevel 8 [(10,reply0773),(11,reply0774),(12,reply0775),(13,reply0776),(14,reply0777),(15,reply0778)] tree1Tail286)).2 = some ([(5,reply0784),(6,reply0785),(7,reply0786)],tree1Tail286) := by
    exact level_pair H 7 10 11 reply0773 reply0774 reply0784 [(12,reply0775),(13,reply0776),(14,reply0777),(15,reply0778)] tree1Tail286 ([(6,reply0785),(7,reply0786)],tree1Tail286) (by constructor <;> omega) (by change H request0784 = reply0784; exact recorded_answer0784 H h) step6
  have step4 : (eval H (runLevel 9 [(8,reply0772),(10,reply0773),(11,reply0774),(12,reply0775),(13,reply0776),(14,reply0777),(15,reply0778)] tree1Tail285)).2 = some ([(4,reply0783),(5,reply0784),(6,reply0785),(7,reply0786)],tree1Tail286) := by
    exact level_single H 8 8 reply0772 reply0783 [(10,reply0773),(11,reply0774),(12,reply0775),(13,reply0776),(14,reply0777),(15,reply0778)] tree1Word285 tree1Tail286 ([(5,reply0784),(6,reply0785),(7,reply0786)],tree1Tail286) (by change decide (paired 8 10) = false; rw [decide_eq_false_iff_not]; unfold paired; omega) tree1Word285_length (by change H request0783 = reply0783; exact recorded_answer0783 H h) step5
  have step3 : (eval H (runLevel 10 [(7,reply0771),(8,reply0772),(10,reply0773),(11,reply0774),(12,reply0775),(13,reply0776),(14,reply0777),(15,reply0778)] tree1Tail284)).2 = some ([(3,reply0782),(4,reply0783),(5,reply0784),(6,reply0785),(7,reply0786)],tree1Tail286) := by
    exact level_single H 9 7 reply0771 reply0782 [(8,reply0772),(10,reply0773),(11,reply0774),(12,reply0775),(13,reply0776),(14,reply0777),(15,reply0778)] tree1Word284 tree1Tail285 ([(4,reply0783),(5,reply0784),(6,reply0785),(7,reply0786)],tree1Tail286) (by change decide (paired 7 8) = false; rw [decide_eq_false_iff_not]; unfold paired; omega) tree1Word284_length (by change H request0782 = reply0782; exact recorded_answer0782 H h) step4
  have step2 : (eval H (runLevel 11 [(4,reply0770),(7,reply0771),(8,reply0772),(10,reply0773),(11,reply0774),(12,reply0775),(13,reply0776),(14,reply0777),(15,reply0778)] tree1Tail283)).2 = some ([(2,reply0781),(3,reply0782),(4,reply0783),(5,reply0784),(6,reply0785),(7,reply0786)],tree1Tail286) := by
    exact level_single H 10 4 reply0770 reply0781 [(7,reply0771),(8,reply0772),(10,reply0773),(11,reply0774),(12,reply0775),(13,reply0776),(14,reply0777),(15,reply0778)] tree1Word283 tree1Tail284 ([(3,reply0782),(4,reply0783),(5,reply0784),(6,reply0785),(7,reply0786)],tree1Tail286) (by change decide (paired 4 7) = false; rw [decide_eq_false_iff_not]; unfold paired; omega) tree1Word283_length (by change H request0781 = reply0781; exact recorded_answer0781 H h) step3
  have step1 : (eval H (runLevel 12 [(2,reply0768),(3,reply0769),(4,reply0770),(7,reply0771),(8,reply0772),(10,reply0773),(11,reply0774),(12,reply0775),(13,reply0776),(14,reply0777),(15,reply0778)] tree1Tail283)).2 = some ([(1,reply0780),(2,reply0781),(3,reply0782),(4,reply0783),(5,reply0784),(6,reply0785),(7,reply0786)],tree1Tail286) := by
    exact level_pair H 11 2 3 reply0768 reply0769 reply0780 [(4,reply0770),(7,reply0771),(8,reply0772),(10,reply0773),(11,reply0774),(12,reply0775),(13,reply0776),(14,reply0777),(15,reply0778)] tree1Tail283 ([(2,reply0781),(3,reply0782),(4,reply0783),(5,reply0784),(6,reply0785),(7,reply0786)],tree1Tail286) (by constructor <;> omega) (by change H request0780 = reply0780; exact recorded_answer0780 H h) step2
  have step0 : (eval H (runLevel 13 [(0,reply0766),(1,reply0767),(2,reply0768),(3,reply0769),(4,reply0770),(7,reply0771),(8,reply0772),(10,reply0773),(11,reply0774),(12,reply0775),(13,reply0776),(14,reply0777),(15,reply0778)] tree1Tail283)).2 = some ([(0,reply0779),(1,reply0780),(2,reply0781),(3,reply0782),(4,reply0783),(5,reply0784),(6,reply0785),(7,reply0786)],tree1Tail286) := by
    exact level_pair H 12 0 1 reply0766 reply0767 reply0779 [(2,reply0768),(3,reply0769),(4,reply0770),(7,reply0771),(8,reply0772),(10,reply0773),(11,reply0774),(12,reply0775),(13,reply0776),(14,reply0777),(15,reply0778)] tree1Tail283 ([(1,reply0780),(2,reply0781),(3,reply0782),(4,reply0783),(5,reply0784),(6,reply0785),(7,reply0786)],tree1Tail286) (by constructor <;> omega) (by change H request0779 = reply0779; exact recorded_answer0779 H h) step1
  exact step0
#print axioms tree1Level14_of_recorded
end AspisRefine.Pinned
