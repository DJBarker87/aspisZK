import AspisPinnedTree0Data
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Pinned
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortFrozenOrder
open PinnedCertificates
attribute [local instance] Classical.propDecidable
theorem tree0Level15_of_recorded (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (runLevel tree0Live15.length tree0Live15 tree0Tail286)).2 =
      some (tree0Live16,tree0Tail286) := by
  have step4 : (eval H (runLevel 4 [] tree0Tail286)).2 = some ([],tree0Tail286) := level_nil H _ _
  have step3 : (eval H (runLevel 5 [(6,reply0456),(7,reply0457)] tree0Tail286)).2 = some ([(3,reply0461)],tree0Tail286) := by
    exact level_pair H 4 6 7 reply0456 reply0457 reply0461 [] tree0Tail286 ([],tree0Tail286) (by constructor <;> omega) (by change H request0461 = reply0461; exact recorded_answer0461 H h) step4
  have step2 : (eval H (runLevel 6 [(4,reply0454),(5,reply0455),(6,reply0456),(7,reply0457)] tree0Tail286)).2 = some ([(2,reply0460),(3,reply0461)],tree0Tail286) := by
    exact level_pair H 5 4 5 reply0454 reply0455 reply0460 [(6,reply0456),(7,reply0457)] tree0Tail286 ([(3,reply0461)],tree0Tail286) (by constructor <;> omega) (by change H request0460 = reply0460; exact recorded_answer0460 H h) step3
  have step1 : (eval H (runLevel 7 [(2,reply0452),(3,reply0453),(4,reply0454),(5,reply0455),(6,reply0456),(7,reply0457)] tree0Tail286)).2 = some ([(1,reply0459),(2,reply0460),(3,reply0461)],tree0Tail286) := by
    exact level_pair H 6 2 3 reply0452 reply0453 reply0459 [(4,reply0454),(5,reply0455),(6,reply0456),(7,reply0457)] tree0Tail286 ([(2,reply0460),(3,reply0461)],tree0Tail286) (by constructor <;> omega) (by change H request0459 = reply0459; exact recorded_answer0459 H h) step2
  have step0 : (eval H (runLevel 8 [(0,reply0450),(1,reply0451),(2,reply0452),(3,reply0453),(4,reply0454),(5,reply0455),(6,reply0456),(7,reply0457)] tree0Tail286)).2 = some ([(0,reply0458),(1,reply0459),(2,reply0460),(3,reply0461)],tree0Tail286) := by
    exact level_pair H 7 0 1 reply0450 reply0451 reply0458 [(2,reply0452),(3,reply0453),(4,reply0454),(5,reply0455),(6,reply0456),(7,reply0457)] tree0Tail286 ([(1,reply0459),(2,reply0460),(3,reply0461)],tree0Tail286) (by constructor <;> omega) (by change H request0458 = reply0458; exact recorded_answer0458 H h) step1
  exact step0
#print axioms tree0Level15_of_recorded
end AspisRefine.Pinned
