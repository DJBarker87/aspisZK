import AspisPinnedTree0Data
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Pinned
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortFrozenOrder
open PinnedCertificates
attribute [local instance] Classical.propDecidable
theorem tree0Level17_of_recorded (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (runLevel tree0Live17.length tree0Live17 tree0Tail286)).2 =
      some (tree0Live18,tree0Tail286) := by
  have step1 : (eval H (runLevel 1 [] tree0Tail286)).2 = some ([],tree0Tail286) := level_nil H _ _
  have step0 : (eval H (runLevel 2 [(0,reply0462),(1,reply0463)] tree0Tail286)).2 = some ([(0,reply0464)],tree0Tail286) := by
    exact level_pair H 1 0 1 reply0462 reply0463 reply0464 [] tree0Tail286 ([],tree0Tail286) (by constructor <;> omega) (by change H request0464 = reply0464; exact recorded_answer0464 H h) step1
  exact step0
#print axioms tree0Level17_of_recorded
end AspisRefine.Pinned
