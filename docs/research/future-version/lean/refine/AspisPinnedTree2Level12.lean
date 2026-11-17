import AspisPinnedTree2Data
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Pinned
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortFrozenOrder
open PinnedCertificates
attribute [local instance] Classical.propDecidable
theorem tree2Level12_of_recorded (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (runLevel tree2Live12.length tree2Live12 tree2Tail239)).2 =
      some (tree2Live13,tree2Tail242) := by
  have step8 : (eval H (runLevel 5 [] tree2Tail242)).2 = some ([],tree2Tail242) := level_nil H _ _
  have step7 : (eval H (runLevel 6 [(14,reply1062),(15,reply1063)] tree2Tail242)).2 = some ([(7,reply1071)],tree2Tail242) := by
    exact level_pair H 5 14 15 reply1062 reply1063 reply1071 [] tree2Tail242 ([],tree2Tail242) (by constructor <;> omega) (by change H request1071 = reply1071; exact recorded_answer1071 H h) step8
  have step6 : (eval H (runLevel 7 [(12,reply1060),(13,reply1061),(14,reply1062),(15,reply1063)] tree2Tail242)).2 = some ([(6,reply1070),(7,reply1071)],tree2Tail242) := by
    exact level_pair H 6 12 13 reply1060 reply1061 reply1070 [(14,reply1062),(15,reply1063)] tree2Tail242 ([(7,reply1071)],tree2Tail242) (by constructor <;> omega) (by change H request1070 = reply1070; exact recorded_answer1070 H h) step7
  have step5 : (eval H (runLevel 8 [(10,reply1058),(11,reply1059),(12,reply1060),(13,reply1061),(14,reply1062),(15,reply1063)] tree2Tail242)).2 = some ([(5,reply1069),(6,reply1070),(7,reply1071)],tree2Tail242) := by
    exact level_pair H 7 10 11 reply1058 reply1059 reply1069 [(12,reply1060),(13,reply1061),(14,reply1062),(15,reply1063)] tree2Tail242 ([(6,reply1070),(7,reply1071)],tree2Tail242) (by constructor <;> omega) (by change H request1069 = reply1069; exact recorded_answer1069 H h) step6
  have step4 : (eval H (runLevel 9 [(8,reply1057),(10,reply1058),(11,reply1059),(12,reply1060),(13,reply1061),(14,reply1062),(15,reply1063)] tree2Tail241)).2 = some ([(4,reply1068),(5,reply1069),(6,reply1070),(7,reply1071)],tree2Tail242) := by
    exact level_single H 8 8 reply1057 reply1068 [(10,reply1058),(11,reply1059),(12,reply1060),(13,reply1061),(14,reply1062),(15,reply1063)] tree2Word241 tree2Tail242 ([(5,reply1069),(6,reply1070),(7,reply1071)],tree2Tail242) (by change decide (paired 8 10) = false; rw [decide_eq_false_iff_not]; unfold paired; omega) tree2Word241_length (by change H request1068 = reply1068; exact recorded_answer1068 H h) step5
  have step3 : (eval H (runLevel 10 [(7,reply1056),(8,reply1057),(10,reply1058),(11,reply1059),(12,reply1060),(13,reply1061),(14,reply1062),(15,reply1063)] tree2Tail240)).2 = some ([(3,reply1067),(4,reply1068),(5,reply1069),(6,reply1070),(7,reply1071)],tree2Tail242) := by
    exact level_single H 9 7 reply1056 reply1067 [(8,reply1057),(10,reply1058),(11,reply1059),(12,reply1060),(13,reply1061),(14,reply1062),(15,reply1063)] tree2Word240 tree2Tail241 ([(4,reply1068),(5,reply1069),(6,reply1070),(7,reply1071)],tree2Tail242) (by change decide (paired 7 8) = false; rw [decide_eq_false_iff_not]; unfold paired; omega) tree2Word240_length (by change H request1067 = reply1067; exact recorded_answer1067 H h) step4
  have step2 : (eval H (runLevel 11 [(4,reply1055),(7,reply1056),(8,reply1057),(10,reply1058),(11,reply1059),(12,reply1060),(13,reply1061),(14,reply1062),(15,reply1063)] tree2Tail239)).2 = some ([(2,reply1066),(3,reply1067),(4,reply1068),(5,reply1069),(6,reply1070),(7,reply1071)],tree2Tail242) := by
    exact level_single H 10 4 reply1055 reply1066 [(7,reply1056),(8,reply1057),(10,reply1058),(11,reply1059),(12,reply1060),(13,reply1061),(14,reply1062),(15,reply1063)] tree2Word239 tree2Tail240 ([(3,reply1067),(4,reply1068),(5,reply1069),(6,reply1070),(7,reply1071)],tree2Tail242) (by change decide (paired 4 7) = false; rw [decide_eq_false_iff_not]; unfold paired; omega) tree2Word239_length (by change H request1066 = reply1066; exact recorded_answer1066 H h) step3
  have step1 : (eval H (runLevel 12 [(2,reply1053),(3,reply1054),(4,reply1055),(7,reply1056),(8,reply1057),(10,reply1058),(11,reply1059),(12,reply1060),(13,reply1061),(14,reply1062),(15,reply1063)] tree2Tail239)).2 = some ([(1,reply1065),(2,reply1066),(3,reply1067),(4,reply1068),(5,reply1069),(6,reply1070),(7,reply1071)],tree2Tail242) := by
    exact level_pair H 11 2 3 reply1053 reply1054 reply1065 [(4,reply1055),(7,reply1056),(8,reply1057),(10,reply1058),(11,reply1059),(12,reply1060),(13,reply1061),(14,reply1062),(15,reply1063)] tree2Tail239 ([(2,reply1066),(3,reply1067),(4,reply1068),(5,reply1069),(6,reply1070),(7,reply1071)],tree2Tail242) (by constructor <;> omega) (by change H request1065 = reply1065; exact recorded_answer1065 H h) step2
  have step0 : (eval H (runLevel 13 [(0,reply1051),(1,reply1052),(2,reply1053),(3,reply1054),(4,reply1055),(7,reply1056),(8,reply1057),(10,reply1058),(11,reply1059),(12,reply1060),(13,reply1061),(14,reply1062),(15,reply1063)] tree2Tail239)).2 = some ([(0,reply1064),(1,reply1065),(2,reply1066),(3,reply1067),(4,reply1068),(5,reply1069),(6,reply1070),(7,reply1071)],tree2Tail242) := by
    exact level_pair H 12 0 1 reply1051 reply1052 reply1064 [(2,reply1053),(3,reply1054),(4,reply1055),(7,reply1056),(8,reply1057),(10,reply1058),(11,reply1059),(12,reply1060),(13,reply1061),(14,reply1062),(15,reply1063)] tree2Tail239 ([(1,reply1065),(2,reply1066),(3,reply1067),(4,reply1068),(5,reply1069),(6,reply1070),(7,reply1071)],tree2Tail242) (by constructor <;> omega) (by change H request1064 = reply1064; exact recorded_answer1064 H h) step1
  exact step0
#print axioms tree2Level12_of_recorded
end AspisRefine.Pinned
