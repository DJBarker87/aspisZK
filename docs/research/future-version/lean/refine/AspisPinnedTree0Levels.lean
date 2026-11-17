import AspisPinnedTree0Level00
import AspisPinnedTree0Level01
import AspisPinnedTree0Level02
import AspisPinnedTree0Level03
import AspisPinnedTree0Level04
import AspisPinnedTree0Level05
import AspisPinnedTree0Level06
import AspisPinnedTree0Level07
import AspisPinnedTree0Level08
import AspisPinnedTree0Level09
import AspisPinnedTree0Level10
import AspisPinnedTree0Level11
import AspisPinnedTree0Level12
import AspisPinnedTree0Level13
import AspisPinnedTree0Level14
import AspisPinnedTree0Level15
import AspisPinnedTree0Level16
import AspisPinnedTree0Level17
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Pinned
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortFrozenOrder
open PinnedCertificates
attribute [local instance] Classical.propDecidable
theorem tree0Levels18_of_recorded (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (runLevels 0 tree0Live18 tree0Tail286)).2 = some ([(0,reply0464)],[]) := by
  rfl
theorem tree0Levels17_of_recorded (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (runLevels 1 tree0Live17 tree0Tail286)).2 = some ([(0,reply0464)],[]) := by
  exact levels_cons H 0 tree0Live17 tree0Live18 tree0Tail286 tree0Tail286 _ (tree0Level17_of_recorded H h) (tree0Levels18_of_recorded H h)
theorem tree0Levels16_of_recorded (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (runLevels 2 tree0Live16 tree0Tail286)).2 = some ([(0,reply0464)],[]) := by
  exact levels_cons H 1 tree0Live16 tree0Live17 tree0Tail286 tree0Tail286 _ (tree0Level16_of_recorded H h) (tree0Levels17_of_recorded H h)
theorem tree0Levels15_of_recorded (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (runLevels 3 tree0Live15 tree0Tail286)).2 = some ([(0,reply0464)],[]) := by
  exact levels_cons H 2 tree0Live15 tree0Live16 tree0Tail286 tree0Tail286 _ (tree0Level15_of_recorded H h) (tree0Levels16_of_recorded H h)
theorem tree0Levels14_of_recorded (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (runLevels 4 tree0Live14 tree0Tail283)).2 = some ([(0,reply0464)],[]) := by
  exact levels_cons H 3 tree0Live14 tree0Live15 tree0Tail283 tree0Tail286 _ (tree0Level14_of_recorded H h) (tree0Levels15_of_recorded H h)
theorem tree0Levels13_of_recorded (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (runLevels 5 tree0Live13 tree0Tail276)).2 = some ([(0,reply0464)],[]) := by
  exact levels_cons H 4 tree0Live13 tree0Live14 tree0Tail276 tree0Tail283 _ (tree0Level13_of_recorded H h) (tree0Levels14_of_recorded H h)
theorem tree0Levels12_of_recorded (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (runLevels 6 tree0Live12 tree0Tail258)).2 = some ([(0,reply0464)],[]) := by
  exact levels_cons H 5 tree0Live12 tree0Live13 tree0Tail258 tree0Tail276 _ (tree0Level12_of_recorded H h) (tree0Levels13_of_recorded H h)
theorem tree0Levels11_of_recorded (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (runLevels 7 tree0Live11 tree0Tail239)).2 = some ([(0,reply0464)],[]) := by
  exact levels_cons H 6 tree0Live11 tree0Live12 tree0Tail239 tree0Tail258 _ (tree0Level11_of_recorded H h) (tree0Levels12_of_recorded H h)
theorem tree0Levels10_of_recorded (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (runLevels 8 tree0Live10 tree0Tail218)).2 = some ([(0,reply0464)],[]) := by
  exact levels_cons H 7 tree0Live10 tree0Live11 tree0Tail218 tree0Tail239 _ (tree0Level10_of_recorded H h) (tree0Levels11_of_recorded H h)
theorem tree0Levels09_of_recorded (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (runLevels 9 tree0Live09 tree0Tail198)).2 = some ([(0,reply0464)],[]) := by
  exact levels_cons H 8 tree0Live09 tree0Live10 tree0Tail198 tree0Tail218 _ (tree0Level09_of_recorded H h) (tree0Levels10_of_recorded H h)
theorem tree0Levels08_of_recorded (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (runLevels 10 tree0Live08 tree0Tail176)).2 = some ([(0,reply0464)],[]) := by
  exact levels_cons H 9 tree0Live08 tree0Live09 tree0Tail176 tree0Tail198 _ (tree0Level08_of_recorded H h) (tree0Levels09_of_recorded H h)
theorem tree0Levels07_of_recorded (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (runLevels 11 tree0Live07 tree0Tail154)).2 = some ([(0,reply0464)],[]) := by
  exact levels_cons H 10 tree0Live07 tree0Live08 tree0Tail154 tree0Tail176 _ (tree0Level07_of_recorded H h) (tree0Levels08_of_recorded H h)
theorem tree0Levels06_of_recorded (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (runLevels 12 tree0Live06 tree0Tail132)).2 = some ([(0,reply0464)],[]) := by
  exact levels_cons H 11 tree0Live06 tree0Live07 tree0Tail132 tree0Tail154 _ (tree0Level06_of_recorded H h) (tree0Levels07_of_recorded H h)
theorem tree0Levels05_of_recorded (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (runLevels 13 tree0Live05 tree0Tail110)).2 = some ([(0,reply0464)],[]) := by
  exact levels_cons H 12 tree0Live05 tree0Live06 tree0Tail110 tree0Tail132 _ (tree0Level05_of_recorded H h) (tree0Levels06_of_recorded H h)
theorem tree0Levels04_of_recorded (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (runLevels 14 tree0Live04 tree0Tail088)).2 = some ([(0,reply0464)],[]) := by
  exact levels_cons H 13 tree0Live04 tree0Live05 tree0Tail088 tree0Tail110 _ (tree0Level04_of_recorded H h) (tree0Levels05_of_recorded H h)
theorem tree0Levels03_of_recorded (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (runLevels 15 tree0Live03 tree0Tail066)).2 = some ([(0,reply0464)],[]) := by
  exact levels_cons H 14 tree0Live03 tree0Live04 tree0Tail066 tree0Tail088 _ (tree0Level03_of_recorded H h) (tree0Levels04_of_recorded H h)
theorem tree0Levels02_of_recorded (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (runLevels 16 tree0Live02 tree0Tail044)).2 = some ([(0,reply0464)],[]) := by
  exact levels_cons H 15 tree0Live02 tree0Live03 tree0Tail044 tree0Tail066 _ (tree0Level02_of_recorded H h) (tree0Levels03_of_recorded H h)
theorem tree0Levels01_of_recorded (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (runLevels 17 tree0Live01 tree0Tail022)).2 = some ([(0,reply0464)],[]) := by
  exact levels_cons H 16 tree0Live01 tree0Live02 tree0Tail022 tree0Tail044 _ (tree0Level01_of_recorded H h) (tree0Levels02_of_recorded H h)
theorem tree0Levels00_of_recorded (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (runLevels 18 tree0Live00 tree0Tail000)).2 = some ([(0,reply0464)],[]) := by
  exact levels_cons H 17 tree0Live00 tree0Live01 tree0Tail000 tree0Tail022 _ (tree0Level00_of_recorded H h) (tree0Levels01_of_recorded H h)
#print axioms tree0Levels00_of_recorded
end AspisRefine.Pinned
