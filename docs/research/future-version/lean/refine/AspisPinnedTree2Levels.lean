import AspisPinnedTree2Level00
import AspisPinnedTree2Level01
import AspisPinnedTree2Level02
import AspisPinnedTree2Level03
import AspisPinnedTree2Level04
import AspisPinnedTree2Level05
import AspisPinnedTree2Level06
import AspisPinnedTree2Level07
import AspisPinnedTree2Level08
import AspisPinnedTree2Level09
import AspisPinnedTree2Level10
import AspisPinnedTree2Level11
import AspisPinnedTree2Level12
import AspisPinnedTree2Level13
import AspisPinnedTree2Level14
import AspisPinnedTree2Level15
import AspisPinnedTree2Level16
import AspisPinnedTree2Level17
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Pinned
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortFrozenOrder
open PinnedCertificates
attribute [local instance] Classical.propDecidable
theorem tree2Levels18_of_recorded (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (runLevels 0 tree2Live18 tree2Tail244)).2 = some ([(0,reply1080)],[]) := by
  rfl
theorem tree2Levels17_of_recorded (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (runLevels 1 tree2Live17 tree2Tail243)).2 = some ([(0,reply1080)],[]) := by
  exact levels_cons H 0 tree2Live17 tree2Live18 tree2Tail243 tree2Tail244 _ (tree2Level17_of_recorded H h) (tree2Levels18_of_recorded H h)
theorem tree2Levels16_of_recorded (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (runLevels 2 tree2Live16 tree2Tail242)).2 = some ([(0,reply1080)],[]) := by
  exact levels_cons H 1 tree2Live16 tree2Live17 tree2Tail242 tree2Tail243 _ (tree2Level16_of_recorded H h) (tree2Levels17_of_recorded H h)
theorem tree2Levels15_of_recorded (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (runLevels 3 tree2Live15 tree2Tail242)).2 = some ([(0,reply1080)],[]) := by
  exact levels_cons H 2 tree2Live15 tree2Live16 tree2Tail242 tree2Tail242 _ (tree2Level15_of_recorded H h) (tree2Levels16_of_recorded H h)
theorem tree2Levels14_of_recorded (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (runLevels 4 tree2Live14 tree2Tail242)).2 = some ([(0,reply1080)],[]) := by
  exact levels_cons H 3 tree2Live14 tree2Live15 tree2Tail242 tree2Tail242 _ (tree2Level14_of_recorded H h) (tree2Levels15_of_recorded H h)
theorem tree2Levels13_of_recorded (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (runLevels 5 tree2Live13 tree2Tail242)).2 = some ([(0,reply1080)],[]) := by
  exact levels_cons H 4 tree2Live13 tree2Live14 tree2Tail242 tree2Tail242 _ (tree2Level13_of_recorded H h) (tree2Levels14_of_recorded H h)
theorem tree2Levels12_of_recorded (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (runLevels 6 tree2Live12 tree2Tail239)).2 = some ([(0,reply1080)],[]) := by
  exact levels_cons H 5 tree2Live12 tree2Live13 tree2Tail239 tree2Tail242 _ (tree2Level12_of_recorded H h) (tree2Levels13_of_recorded H h)
theorem tree2Levels11_of_recorded (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (runLevels 7 tree2Live11 tree2Tail232)).2 = some ([(0,reply1080)],[]) := by
  exact levels_cons H 6 tree2Live11 tree2Live12 tree2Tail232 tree2Tail239 _ (tree2Level11_of_recorded H h) (tree2Levels12_of_recorded H h)
theorem tree2Levels10_of_recorded (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (runLevels 8 tree2Live10 tree2Tail214)).2 = some ([(0,reply1080)],[]) := by
  exact levels_cons H 7 tree2Live10 tree2Live11 tree2Tail214 tree2Tail232 _ (tree2Level10_of_recorded H h) (tree2Levels11_of_recorded H h)
theorem tree2Levels09_of_recorded (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (runLevels 9 tree2Live09 tree2Tail195)).2 = some ([(0,reply1080)],[]) := by
  exact levels_cons H 8 tree2Live09 tree2Live10 tree2Tail195 tree2Tail214 _ (tree2Level09_of_recorded H h) (tree2Levels10_of_recorded H h)
theorem tree2Levels08_of_recorded (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (runLevels 10 tree2Live08 tree2Tail174)).2 = some ([(0,reply1080)],[]) := by
  exact levels_cons H 9 tree2Live08 tree2Live09 tree2Tail174 tree2Tail195 _ (tree2Level08_of_recorded H h) (tree2Levels09_of_recorded H h)
theorem tree2Levels07_of_recorded (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (runLevels 11 tree2Live07 tree2Tail154)).2 = some ([(0,reply1080)],[]) := by
  exact levels_cons H 10 tree2Live07 tree2Live08 tree2Tail154 tree2Tail174 _ (tree2Level07_of_recorded H h) (tree2Levels08_of_recorded H h)
theorem tree2Levels06_of_recorded (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (runLevels 12 tree2Live06 tree2Tail132)).2 = some ([(0,reply1080)],[]) := by
  exact levels_cons H 11 tree2Live06 tree2Live07 tree2Tail132 tree2Tail154 _ (tree2Level06_of_recorded H h) (tree2Levels07_of_recorded H h)
theorem tree2Levels05_of_recorded (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (runLevels 13 tree2Live05 tree2Tail110)).2 = some ([(0,reply1080)],[]) := by
  exact levels_cons H 12 tree2Live05 tree2Live06 tree2Tail110 tree2Tail132 _ (tree2Level05_of_recorded H h) (tree2Levels06_of_recorded H h)
theorem tree2Levels04_of_recorded (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (runLevels 14 tree2Live04 tree2Tail088)).2 = some ([(0,reply1080)],[]) := by
  exact levels_cons H 13 tree2Live04 tree2Live05 tree2Tail088 tree2Tail110 _ (tree2Level04_of_recorded H h) (tree2Levels05_of_recorded H h)
theorem tree2Levels03_of_recorded (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (runLevels 15 tree2Live03 tree2Tail066)).2 = some ([(0,reply1080)],[]) := by
  exact levels_cons H 14 tree2Live03 tree2Live04 tree2Tail066 tree2Tail088 _ (tree2Level03_of_recorded H h) (tree2Levels04_of_recorded H h)
theorem tree2Levels02_of_recorded (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (runLevels 16 tree2Live02 tree2Tail044)).2 = some ([(0,reply1080)],[]) := by
  exact levels_cons H 15 tree2Live02 tree2Live03 tree2Tail044 tree2Tail066 _ (tree2Level02_of_recorded H h) (tree2Levels03_of_recorded H h)
theorem tree2Levels01_of_recorded (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (runLevels 17 tree2Live01 tree2Tail022)).2 = some ([(0,reply1080)],[]) := by
  exact levels_cons H 16 tree2Live01 tree2Live02 tree2Tail022 tree2Tail044 _ (tree2Level01_of_recorded H h) (tree2Levels02_of_recorded H h)
theorem tree2Levels00_of_recorded (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (runLevels 18 tree2Live00 tree2Tail000)).2 = some ([(0,reply1080)],[]) := by
  exact levels_cons H 17 tree2Live00 tree2Live01 tree2Tail000 tree2Tail022 _ (tree2Level00_of_recorded H h) (tree2Levels01_of_recorded H h)
#print axioms tree2Levels00_of_recorded
end AspisRefine.Pinned
