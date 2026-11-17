import AspisPinnedTree0Data
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Pinned
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortFrozenOrder
open PinnedCertificates
attribute [local instance] Classical.propDecidable
theorem tree0Level16_of_recorded (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (runLevel tree0Live16.length tree0Live16 tree0Tail286)).2 =
      some (tree0Live17,tree0Tail286) := by
  have step2 : (eval H (runLevel 2 [] tree0Tail286)).2 = some ([],tree0Tail286) := level_nil H _ _
  have step1 : (eval H (runLevel 3 [(2,reply0460),(3,reply0461)] tree0Tail286)).2 = some ([(1,reply0463)],tree0Tail286) := by
    exact level_pair H 2 2 3 reply0460 reply0461 reply0463 [] tree0Tail286 ([],tree0Tail286) (by constructor <;> omega) (by change H request0463 = reply0463; exact recorded_answer0463 H h) step2
  have step0 : (eval H (runLevel 4 [(0,reply0458),(1,reply0459),(2,reply0460),(3,reply0461)] tree0Tail286)).2 = some ([(0,reply0462),(1,reply0463)],tree0Tail286) := by
    exact level_pair H 3 0 1 reply0458 reply0459 reply0462 [(2,reply0460),(3,reply0461)] tree0Tail286 ([(1,reply0463)],tree0Tail286) (by constructor <;> omega) (by change H request0462 = reply0462; exact recorded_answer0462 H h) step1
  exact step0
#print axioms tree0Level16_of_recorded
end AspisRefine.Pinned
