import AspisPinnedTree0Data
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Pinned
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortFrozenOrder
open PinnedCertificates
attribute [local instance] Classical.propDecidable
theorem tree0Level14_of_recorded (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (runLevel tree0Live14.length tree0Live14 tree0Tail283)).2 =
      some (tree0Live15,tree0Tail286) := by
  have step8 : (eval H (runLevel 5 [] tree0Tail286)).2 = some ([],tree0Tail286) := level_nil H _ _
  have step7 : (eval H (runLevel 6 [(14,reply0448),(15,reply0449)] tree0Tail286)).2 = some ([(7,reply0457)],tree0Tail286) := by
    exact level_pair H 5 14 15 reply0448 reply0449 reply0457 [] tree0Tail286 ([],tree0Tail286) (by constructor <;> omega) (by change H request0457 = reply0457; exact recorded_answer0457 H h) step8
  have step6 : (eval H (runLevel 7 [(12,reply0446),(13,reply0447),(14,reply0448),(15,reply0449)] tree0Tail286)).2 = some ([(6,reply0456),(7,reply0457)],tree0Tail286) := by
    exact level_pair H 6 12 13 reply0446 reply0447 reply0456 [(14,reply0448),(15,reply0449)] tree0Tail286 ([(7,reply0457)],tree0Tail286) (by constructor <;> omega) (by change H request0456 = reply0456; exact recorded_answer0456 H h) step7
  have step5 : (eval H (runLevel 8 [(10,reply0444),(11,reply0445),(12,reply0446),(13,reply0447),(14,reply0448),(15,reply0449)] tree0Tail286)).2 = some ([(5,reply0455),(6,reply0456),(7,reply0457)],tree0Tail286) := by
    exact level_pair H 7 10 11 reply0444 reply0445 reply0455 [(12,reply0446),(13,reply0447),(14,reply0448),(15,reply0449)] tree0Tail286 ([(6,reply0456),(7,reply0457)],tree0Tail286) (by constructor <;> omega) (by change H request0455 = reply0455; exact recorded_answer0455 H h) step6
  have step4 : (eval H (runLevel 9 [(8,reply0443),(10,reply0444),(11,reply0445),(12,reply0446),(13,reply0447),(14,reply0448),(15,reply0449)] tree0Tail285)).2 = some ([(4,reply0454),(5,reply0455),(6,reply0456),(7,reply0457)],tree0Tail286) := by
    exact level_single H 8 8 reply0443 reply0454 [(10,reply0444),(11,reply0445),(12,reply0446),(13,reply0447),(14,reply0448),(15,reply0449)] tree0Word285 tree0Tail286 ([(5,reply0455),(6,reply0456),(7,reply0457)],tree0Tail286) (by change decide (paired 8 10) = false; rw [decide_eq_false_iff_not]; unfold paired; omega) tree0Word285_length (by change H request0454 = reply0454; exact recorded_answer0454 H h) step5
  have step3 : (eval H (runLevel 10 [(7,reply0442),(8,reply0443),(10,reply0444),(11,reply0445),(12,reply0446),(13,reply0447),(14,reply0448),(15,reply0449)] tree0Tail284)).2 = some ([(3,reply0453),(4,reply0454),(5,reply0455),(6,reply0456),(7,reply0457)],tree0Tail286) := by
    exact level_single H 9 7 reply0442 reply0453 [(8,reply0443),(10,reply0444),(11,reply0445),(12,reply0446),(13,reply0447),(14,reply0448),(15,reply0449)] tree0Word284 tree0Tail285 ([(4,reply0454),(5,reply0455),(6,reply0456),(7,reply0457)],tree0Tail286) (by change decide (paired 7 8) = false; rw [decide_eq_false_iff_not]; unfold paired; omega) tree0Word284_length (by change H request0453 = reply0453; exact recorded_answer0453 H h) step4
  have step2 : (eval H (runLevel 11 [(4,reply0441),(7,reply0442),(8,reply0443),(10,reply0444),(11,reply0445),(12,reply0446),(13,reply0447),(14,reply0448),(15,reply0449)] tree0Tail283)).2 = some ([(2,reply0452),(3,reply0453),(4,reply0454),(5,reply0455),(6,reply0456),(7,reply0457)],tree0Tail286) := by
    exact level_single H 10 4 reply0441 reply0452 [(7,reply0442),(8,reply0443),(10,reply0444),(11,reply0445),(12,reply0446),(13,reply0447),(14,reply0448),(15,reply0449)] tree0Word283 tree0Tail284 ([(3,reply0453),(4,reply0454),(5,reply0455),(6,reply0456),(7,reply0457)],tree0Tail286) (by change decide (paired 4 7) = false; rw [decide_eq_false_iff_not]; unfold paired; omega) tree0Word283_length (by change H request0452 = reply0452; exact recorded_answer0452 H h) step3
  have step1 : (eval H (runLevel 12 [(2,reply0439),(3,reply0440),(4,reply0441),(7,reply0442),(8,reply0443),(10,reply0444),(11,reply0445),(12,reply0446),(13,reply0447),(14,reply0448),(15,reply0449)] tree0Tail283)).2 = some ([(1,reply0451),(2,reply0452),(3,reply0453),(4,reply0454),(5,reply0455),(6,reply0456),(7,reply0457)],tree0Tail286) := by
    exact level_pair H 11 2 3 reply0439 reply0440 reply0451 [(4,reply0441),(7,reply0442),(8,reply0443),(10,reply0444),(11,reply0445),(12,reply0446),(13,reply0447),(14,reply0448),(15,reply0449)] tree0Tail283 ([(2,reply0452),(3,reply0453),(4,reply0454),(5,reply0455),(6,reply0456),(7,reply0457)],tree0Tail286) (by constructor <;> omega) (by change H request0451 = reply0451; exact recorded_answer0451 H h) step2
  have step0 : (eval H (runLevel 13 [(0,reply0437),(1,reply0438),(2,reply0439),(3,reply0440),(4,reply0441),(7,reply0442),(8,reply0443),(10,reply0444),(11,reply0445),(12,reply0446),(13,reply0447),(14,reply0448),(15,reply0449)] tree0Tail283)).2 = some ([(0,reply0450),(1,reply0451),(2,reply0452),(3,reply0453),(4,reply0454),(5,reply0455),(6,reply0456),(7,reply0457)],tree0Tail286) := by
    exact level_pair H 12 0 1 reply0437 reply0438 reply0450 [(2,reply0439),(3,reply0440),(4,reply0441),(7,reply0442),(8,reply0443),(10,reply0444),(11,reply0445),(12,reply0446),(13,reply0447),(14,reply0448),(15,reply0449)] tree0Tail283 ([(1,reply0451),(2,reply0452),(3,reply0453),(4,reply0454),(5,reply0455),(6,reply0456),(7,reply0457)],tree0Tail286) (by constructor <;> omega) (by change H request0450 = reply0450; exact recorded_answer0450 H h) step1
  exact step0
#print axioms tree0Level14_of_recorded
end AspisRefine.Pinned
