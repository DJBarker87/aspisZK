import AspisPinnedTree1Level00
import AspisPinnedTree1Level01
import AspisPinnedTree1Level02
import AspisPinnedTree1Level03
import AspisPinnedTree1Level04
import AspisPinnedTree1Level05
import AspisPinnedTree1Level06
import AspisPinnedTree1Level07
import AspisPinnedTree1Level08
import AspisPinnedTree1Level09
import AspisPinnedTree1Level10
import AspisPinnedTree1Level11
import AspisPinnedTree1Level12
import AspisPinnedTree1Level13
import AspisPinnedTree1Level14
import AspisPinnedTree1Level15
import AspisPinnedTree1Level16
import AspisPinnedTree1Level17
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Pinned
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortFrozenOrder
open PinnedCertificates
attribute [local instance] Classical.propDecidable
theorem tree1Levels18_of_recorded (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (runLevels 0 tree1Live18 tree1Tail286)).2 = some ([(0,reply0793)],[]) := by
  rfl
theorem tree1Levels17_of_recorded (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (runLevels 1 tree1Live17 tree1Tail286)).2 = some ([(0,reply0793)],[]) := by
  exact levels_cons H 0 tree1Live17 tree1Live18 tree1Tail286 tree1Tail286 _ (tree1Level17_of_recorded H h) (tree1Levels18_of_recorded H h)
theorem tree1Levels16_of_recorded (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (runLevels 2 tree1Live16 tree1Tail286)).2 = some ([(0,reply0793)],[]) := by
  exact levels_cons H 1 tree1Live16 tree1Live17 tree1Tail286 tree1Tail286 _ (tree1Level16_of_recorded H h) (tree1Levels17_of_recorded H h)
theorem tree1Levels15_of_recorded (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (runLevels 3 tree1Live15 tree1Tail286)).2 = some ([(0,reply0793)],[]) := by
  exact levels_cons H 2 tree1Live15 tree1Live16 tree1Tail286 tree1Tail286 _ (tree1Level15_of_recorded H h) (tree1Levels16_of_recorded H h)
theorem tree1Levels14_of_recorded (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (runLevels 4 tree1Live14 tree1Tail283)).2 = some ([(0,reply0793)],[]) := by
  exact levels_cons H 3 tree1Live14 tree1Live15 tree1Tail283 tree1Tail286 _ (tree1Level14_of_recorded H h) (tree1Levels15_of_recorded H h)
theorem tree1Levels13_of_recorded (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (runLevels 5 tree1Live13 tree1Tail276)).2 = some ([(0,reply0793)],[]) := by
  exact levels_cons H 4 tree1Live13 tree1Live14 tree1Tail276 tree1Tail283 _ (tree1Level13_of_recorded H h) (tree1Levels14_of_recorded H h)
theorem tree1Levels12_of_recorded (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (runLevels 6 tree1Live12 tree1Tail258)).2 = some ([(0,reply0793)],[]) := by
  exact levels_cons H 5 tree1Live12 tree1Live13 tree1Tail258 tree1Tail276 _ (tree1Level12_of_recorded H h) (tree1Levels13_of_recorded H h)
theorem tree1Levels11_of_recorded (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (runLevels 7 tree1Live11 tree1Tail239)).2 = some ([(0,reply0793)],[]) := by
  exact levels_cons H 6 tree1Live11 tree1Live12 tree1Tail239 tree1Tail258 _ (tree1Level11_of_recorded H h) (tree1Levels12_of_recorded H h)
theorem tree1Levels10_of_recorded (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (runLevels 8 tree1Live10 tree1Tail218)).2 = some ([(0,reply0793)],[]) := by
  exact levels_cons H 7 tree1Live10 tree1Live11 tree1Tail218 tree1Tail239 _ (tree1Level10_of_recorded H h) (tree1Levels11_of_recorded H h)
theorem tree1Levels09_of_recorded (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (runLevels 9 tree1Live09 tree1Tail198)).2 = some ([(0,reply0793)],[]) := by
  exact levels_cons H 8 tree1Live09 tree1Live10 tree1Tail198 tree1Tail218 _ (tree1Level09_of_recorded H h) (tree1Levels10_of_recorded H h)
theorem tree1Levels08_of_recorded (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (runLevels 10 tree1Live08 tree1Tail176)).2 = some ([(0,reply0793)],[]) := by
  exact levels_cons H 9 tree1Live08 tree1Live09 tree1Tail176 tree1Tail198 _ (tree1Level08_of_recorded H h) (tree1Levels09_of_recorded H h)
theorem tree1Levels07_of_recorded (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (runLevels 11 tree1Live07 tree1Tail154)).2 = some ([(0,reply0793)],[]) := by
  exact levels_cons H 10 tree1Live07 tree1Live08 tree1Tail154 tree1Tail176 _ (tree1Level07_of_recorded H h) (tree1Levels08_of_recorded H h)
theorem tree1Levels06_of_recorded (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (runLevels 12 tree1Live06 tree1Tail132)).2 = some ([(0,reply0793)],[]) := by
  exact levels_cons H 11 tree1Live06 tree1Live07 tree1Tail132 tree1Tail154 _ (tree1Level06_of_recorded H h) (tree1Levels07_of_recorded H h)
theorem tree1Levels05_of_recorded (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (runLevels 13 tree1Live05 tree1Tail110)).2 = some ([(0,reply0793)],[]) := by
  exact levels_cons H 12 tree1Live05 tree1Live06 tree1Tail110 tree1Tail132 _ (tree1Level05_of_recorded H h) (tree1Levels06_of_recorded H h)
theorem tree1Levels04_of_recorded (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (runLevels 14 tree1Live04 tree1Tail088)).2 = some ([(0,reply0793)],[]) := by
  exact levels_cons H 13 tree1Live04 tree1Live05 tree1Tail088 tree1Tail110 _ (tree1Level04_of_recorded H h) (tree1Levels05_of_recorded H h)
theorem tree1Levels03_of_recorded (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (runLevels 15 tree1Live03 tree1Tail066)).2 = some ([(0,reply0793)],[]) := by
  exact levels_cons H 14 tree1Live03 tree1Live04 tree1Tail066 tree1Tail088 _ (tree1Level03_of_recorded H h) (tree1Levels04_of_recorded H h)
theorem tree1Levels02_of_recorded (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (runLevels 16 tree1Live02 tree1Tail044)).2 = some ([(0,reply0793)],[]) := by
  exact levels_cons H 15 tree1Live02 tree1Live03 tree1Tail044 tree1Tail066 _ (tree1Level02_of_recorded H h) (tree1Levels03_of_recorded H h)
theorem tree1Levels01_of_recorded (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (runLevels 17 tree1Live01 tree1Tail022)).2 = some ([(0,reply0793)],[]) := by
  exact levels_cons H 16 tree1Live01 tree1Live02 tree1Tail022 tree1Tail044 _ (tree1Level01_of_recorded H h) (tree1Levels02_of_recorded H h)
theorem tree1Levels00_of_recorded (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (runLevels 18 tree1Live00 tree1Tail000)).2 = some ([(0,reply0793)],[]) := by
  exact levels_cons H 17 tree1Live00 tree1Live01 tree1Tail000 tree1Tail022 _ (tree1Level00_of_recorded H h) (tree1Levels01_of_recorded H h)
#print axioms tree1Levels00_of_recorded
end AspisRefine.Pinned
