import AspisPinnedSemanticRow00
import AspisPinnedSemanticRow01
import AspisPinnedSemanticRow02
import AspisPinnedSemanticRow03
import AspisPinnedSemanticRow04
import AspisPinnedSemanticRow05
import AspisPinnedSemanticRow06
import AspisPinnedSemanticRow07
import AspisPinnedSemanticRow08
import AspisPinnedSemanticRow09
import AspisPinnedSemanticRow10
import AspisPinnedSemanticRow11
import AspisPinnedSemanticRow12
import AspisPinnedSemanticRow13
import AspisPinnedSemanticRow14
import AspisPinnedSemanticRow15
import AspisPinnedSemanticRow16
import AspisPinnedSemanticRow17
import AspisPinnedSemanticRow18
import AspisPinnedSemanticRow19
import AspisPinnedSemanticRow20
import AspisPinnedSemanticRow21
import AspisPinnedSemanticRow22
import AspisPinnedSemanticRow23
import AspisPinnedSemanticRow24
import AspisPinnedSemanticRow25
import AspisPinnedSemanticRow26
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Pinned
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortFrozenOrder
open PinnedCertificates
attribute [local instance] Classical.propDecidable
open HonestCompactRows
def pinnedSemanticRows : List Bytes := [sem00Logical,sem01Logical,sem02Logical,sem03Logical,sem04Logical,sem05Logical,sem06Logical,sem07Logical,sem08Logical,sem09Logical,sem10Logical,sem11Logical,sem12Logical,sem13Logical,sem14Logical,sem15Logical,sem16Logical,sem17Logical,sem18Logical,sem19Logical,sem20Logical,sem21Logical,sem22Logical,sem23Logical,sem24Logical,sem25Logical,sem26Logical]
theorem semanticParse27 : semanticRows 0 27 (slice proofBytes 7031 0) = some [] := by
  rfl
theorem semanticParse26 : semanticRows 1 26 (slice proofBytes 6562 469) = some [sem26Logical] := by
  rw [slice_join proofBytes 6562 469 0, slice_join proofBytes 6562 5 464, sem26Header_read, sem26Physical_read]
  rw [semanticRows_cons 0 26 sem26Physical sem26Physical_length (fun _ => sem26Physical_canonical)]
  rw [semanticParse27]
  rfl
theorem semanticParse25 : semanticRows 2 25 (slice proofBytes 4701 2330) = some [sem25Logical,sem26Logical] := by
  rw [slice_join proofBytes 4701 1861 469, slice_join proofBytes 4701 5 1856, sem25Header_read, sem25Physical_read]
  rw [semanticRows_cons 1 25 sem25Physical sem25Physical_length (fun _ => sem25Physical_canonical)]
  rw [semanticParse26]
  rfl
theorem semanticParse24 : semanticRows 3 24 (slice proofBytes 4248 2783) = some [sem24Logical,sem25Logical,sem26Logical] := by
  rw [slice_join proofBytes 4248 453 2330, slice_join proofBytes 4248 5 448, sem24Header_read, sem24Physical_read]
  rw [semanticRows_cons 2 24 sem24Physical sem24Physical_length (fun _ => sem24Physical_canonical)]
  rw [semanticParse25]
  rfl
theorem semanticParse23 : semanticRows 4 23 (slice proofBytes 3795 3236) = some [sem23Logical,sem24Logical,sem25Logical,sem26Logical] := by
  rw [slice_join proofBytes 3795 453 2783, slice_join proofBytes 3795 5 448, sem23Header_read, sem23Physical_read]
  rw [semanticRows_cons 3 23 sem23Physical sem23Physical_length (fun _ => sem23Physical_canonical)]
  rw [semanticParse24]
  rfl
theorem semanticParse22 : semanticRows 5 22 (slice proofBytes 3342 3689) = some [sem22Logical,sem23Logical,sem24Logical,sem25Logical,sem26Logical] := by
  rw [slice_join proofBytes 3342 453 3236, slice_join proofBytes 3342 5 448, sem22Header_read, sem22Physical_read]
  rw [semanticRows_cons 4 22 sem22Physical sem22Physical_length (fun _ => sem22Physical_canonical)]
  rw [semanticParse23]
  rfl
theorem semanticParse21 : semanticRows 6 21 (slice proofBytes 2889 4142) = some [sem21Logical,sem22Logical,sem23Logical,sem24Logical,sem25Logical,sem26Logical] := by
  rw [slice_join proofBytes 2889 453 3689, slice_join proofBytes 2889 5 448, sem21Header_read, sem21Physical_read]
  rw [semanticRows_cons 5 21 sem21Physical sem21Physical_length (fun _ => sem21Physical_canonical)]
  rw [semanticParse22]
  rfl
theorem semanticParse20 : semanticRows 7 20 (slice proofBytes 2436 4595) = some [sem20Logical,sem21Logical,sem22Logical,sem23Logical,sem24Logical,sem25Logical,sem26Logical] := by
  rw [slice_join proofBytes 2436 453 4142, slice_join proofBytes 2436 5 448, sem20Header_read, sem20Physical_read]
  rw [semanticRows_cons 6 20 sem20Physical sem20Physical_length (fun _ => sem20Physical_canonical)]
  rw [semanticParse21]
  rfl
theorem semanticParse19 : semanticRows 8 19 (slice proofBytes 1983 5048) = some [sem19Logical,sem20Logical,sem21Logical,sem22Logical,sem23Logical,sem24Logical,sem25Logical,sem26Logical] := by
  rw [slice_join proofBytes 1983 453 4595, slice_join proofBytes 1983 5 448, sem19Header_read, sem19Physical_read]
  rw [semanticRows_cons 7 19 sem19Physical sem19Physical_length (fun _ => sem19Physical_canonical)]
  rw [semanticParse20]
  rfl
theorem semanticParse18 : semanticRows 9 18 (slice proofBytes 1530 5501) = some [sem18Logical,sem19Logical,sem20Logical,sem21Logical,sem22Logical,sem23Logical,sem24Logical,sem25Logical,sem26Logical] := by
  rw [slice_join proofBytes 1530 453 5048, slice_join proofBytes 1530 5 448, sem18Header_read, sem18Physical_read]
  rw [semanticRows_cons 8 18 sem18Physical sem18Physical_length (fun _ => sem18Physical_canonical)]
  rw [semanticParse19]
  rfl
theorem semanticParse17 : semanticRows 10 17 (slice proofBytes 1077 5954) = some [sem17Logical,sem18Logical,sem19Logical,sem20Logical,sem21Logical,sem22Logical,sem23Logical,sem24Logical,sem25Logical,sem26Logical] := by
  rw [slice_join proofBytes 1077 453 5501, slice_join proofBytes 1077 5 448, sem17Header_read, sem17Physical_read]
  rw [semanticRows_cons 9 17 sem17Physical sem17Physical_length (fun _ => sem17Physical_canonical)]
  rw [semanticParse18]
  rfl
theorem semanticParse16 : semanticRows 11 16 (slice proofBytes 624 6407) = some [sem16Logical,sem17Logical,sem18Logical,sem19Logical,sem20Logical,sem21Logical,sem22Logical,sem23Logical,sem24Logical,sem25Logical,sem26Logical] := by
  rw [slice_join proofBytes 624 453 5954, slice_join proofBytes 624 5 448, sem16Header_read, sem16Physical_read]
  rw [semanticRows_cons 10 16 sem16Physical sem16Physical_length (fun _ => sem16Physical_canonical)]
  rw [semanticParse17]
  rfl
theorem semanticParse15 : semanticRows 12 15 (slice proofBytes 171 6860) = some [sem15Logical,sem16Logical,sem17Logical,sem18Logical,sem19Logical,sem20Logical,sem21Logical,sem22Logical,sem23Logical,sem24Logical,sem25Logical,sem26Logical] := by
  rw [slice_join proofBytes 171 453 6407, slice_join proofBytes 171 5 448, sem15Header_read, sem15Physical_read]
  rw [semanticRows_cons 11 15 sem15Physical sem15Physical_length (fun _ => sem15Physical_canonical)]
  rw [semanticParse16]
  rfl
theorem semanticParse14 : semanticRows 13 14 (slice proofBytes 150 6881) = some [sem14Logical,sem15Logical,sem16Logical,sem17Logical,sem18Logical,sem19Logical,sem20Logical,sem21Logical,sem22Logical,sem23Logical,sem24Logical,sem25Logical,sem26Logical] := by
  rw [slice_join proofBytes 150 21 6860, slice_join proofBytes 150 5 16, sem14Header_read, sem14Physical_read]
  rw [semanticRows_cons 12 14 sem14Physical sem14Physical_length (fun _ => sem14Physical_canonical)]
  rw [semanticParse15]
  rfl
theorem semanticParse13 : semanticRows 14 13 (slice proofBytes 145 6886) = some [sem13Logical,sem14Logical,sem15Logical,sem16Logical,sem17Logical,sem18Logical,sem19Logical,sem20Logical,sem21Logical,sem22Logical,sem23Logical,sem24Logical,sem25Logical,sem26Logical] := by
  rw [slice_join proofBytes 145 5 6881, slice_join proofBytes 145 5 0, sem13Header_read, sem13Physical_read]
  rw [semanticRows_cons 13 13 sem13Physical sem13Physical_length (by omega)]
  rw [semanticParse14]
  rfl
theorem semanticParse12 : semanticRows 15 12 (slice proofBytes 140 6891) = some [sem12Logical,sem13Logical,sem14Logical,sem15Logical,sem16Logical,sem17Logical,sem18Logical,sem19Logical,sem20Logical,sem21Logical,sem22Logical,sem23Logical,sem24Logical,sem25Logical,sem26Logical] := by
  rw [slice_join proofBytes 140 5 6886, slice_join proofBytes 140 5 0, sem12Header_read, sem12Physical_read]
  rw [semanticRows_cons 14 12 sem12Physical sem12Physical_length (by omega)]
  rw [semanticParse13]
  rfl
theorem semanticParse11 : semanticRows 16 11 (slice proofBytes 135 6896) = some [sem11Logical,sem12Logical,sem13Logical,sem14Logical,sem15Logical,sem16Logical,sem17Logical,sem18Logical,sem19Logical,sem20Logical,sem21Logical,sem22Logical,sem23Logical,sem24Logical,sem25Logical,sem26Logical] := by
  rw [slice_join proofBytes 135 5 6891, slice_join proofBytes 135 5 0, sem11Header_read, sem11Physical_read]
  rw [semanticRows_cons 15 11 sem11Physical sem11Physical_length (by omega)]
  rw [semanticParse12]
  rfl
theorem semanticParse10 : semanticRows 17 10 (slice proofBytes 130 6901) = some [sem10Logical,sem11Logical,sem12Logical,sem13Logical,sem14Logical,sem15Logical,sem16Logical,sem17Logical,sem18Logical,sem19Logical,sem20Logical,sem21Logical,sem22Logical,sem23Logical,sem24Logical,sem25Logical,sem26Logical] := by
  rw [slice_join proofBytes 130 5 6896, slice_join proofBytes 130 5 0, sem10Header_read, sem10Physical_read]
  rw [semanticRows_cons 16 10 sem10Physical sem10Physical_length (by omega)]
  rw [semanticParse11]
  rfl
theorem semanticParse09 : semanticRows 18 9 (slice proofBytes 125 6906) = some [sem09Logical,sem10Logical,sem11Logical,sem12Logical,sem13Logical,sem14Logical,sem15Logical,sem16Logical,sem17Logical,sem18Logical,sem19Logical,sem20Logical,sem21Logical,sem22Logical,sem23Logical,sem24Logical,sem25Logical,sem26Logical] := by
  rw [slice_join proofBytes 125 5 6901, slice_join proofBytes 125 5 0, sem09Header_read, sem09Physical_read]
  rw [semanticRows_cons 17 9 sem09Physical sem09Physical_length (by omega)]
  rw [semanticParse10]
  rfl
theorem semanticParse08 : semanticRows 19 8 (slice proofBytes 120 6911) = some [sem08Logical,sem09Logical,sem10Logical,sem11Logical,sem12Logical,sem13Logical,sem14Logical,sem15Logical,sem16Logical,sem17Logical,sem18Logical,sem19Logical,sem20Logical,sem21Logical,sem22Logical,sem23Logical,sem24Logical,sem25Logical,sem26Logical] := by
  rw [slice_join proofBytes 120 5 6906, slice_join proofBytes 120 5 0, sem08Header_read, sem08Physical_read]
  rw [semanticRows_cons 18 8 sem08Physical sem08Physical_length (by omega)]
  rw [semanticParse09]
  rfl
theorem semanticParse07 : semanticRows 20 7 (slice proofBytes 115 6916) = some [sem07Logical,sem08Logical,sem09Logical,sem10Logical,sem11Logical,sem12Logical,sem13Logical,sem14Logical,sem15Logical,sem16Logical,sem17Logical,sem18Logical,sem19Logical,sem20Logical,sem21Logical,sem22Logical,sem23Logical,sem24Logical,sem25Logical,sem26Logical] := by
  rw [slice_join proofBytes 115 5 6911, slice_join proofBytes 115 5 0, sem07Header_read, sem07Physical_read]
  rw [semanticRows_cons 19 7 sem07Physical sem07Physical_length (by omega)]
  rw [semanticParse08]
  rfl
theorem semanticParse06 : semanticRows 21 6 (slice proofBytes 110 6921) = some [sem06Logical,sem07Logical,sem08Logical,sem09Logical,sem10Logical,sem11Logical,sem12Logical,sem13Logical,sem14Logical,sem15Logical,sem16Logical,sem17Logical,sem18Logical,sem19Logical,sem20Logical,sem21Logical,sem22Logical,sem23Logical,sem24Logical,sem25Logical,sem26Logical] := by
  rw [slice_join proofBytes 110 5 6916, slice_join proofBytes 110 5 0, sem06Header_read, sem06Physical_read]
  rw [semanticRows_cons 20 6 sem06Physical sem06Physical_length (by omega)]
  rw [semanticParse07]
  rfl
theorem semanticParse05 : semanticRows 22 5 (slice proofBytes 105 6926) = some [sem05Logical,sem06Logical,sem07Logical,sem08Logical,sem09Logical,sem10Logical,sem11Logical,sem12Logical,sem13Logical,sem14Logical,sem15Logical,sem16Logical,sem17Logical,sem18Logical,sem19Logical,sem20Logical,sem21Logical,sem22Logical,sem23Logical,sem24Logical,sem25Logical,sem26Logical] := by
  rw [slice_join proofBytes 105 5 6921, slice_join proofBytes 105 5 0, sem05Header_read, sem05Physical_read]
  rw [semanticRows_cons 21 5 sem05Physical sem05Physical_length (by omega)]
  rw [semanticParse06]
  rfl
theorem semanticParse04 : semanticRows 23 4 (slice proofBytes 100 6931) = some [sem04Logical,sem05Logical,sem06Logical,sem07Logical,sem08Logical,sem09Logical,sem10Logical,sem11Logical,sem12Logical,sem13Logical,sem14Logical,sem15Logical,sem16Logical,sem17Logical,sem18Logical,sem19Logical,sem20Logical,sem21Logical,sem22Logical,sem23Logical,sem24Logical,sem25Logical,sem26Logical] := by
  rw [slice_join proofBytes 100 5 6926, slice_join proofBytes 100 5 0, sem04Header_read, sem04Physical_read]
  rw [semanticRows_cons 22 4 sem04Physical sem04Physical_length (by omega)]
  rw [semanticParse05]
  rfl
theorem semanticParse03 : semanticRows 24 3 (slice proofBytes 95 6936) = some [sem03Logical,sem04Logical,sem05Logical,sem06Logical,sem07Logical,sem08Logical,sem09Logical,sem10Logical,sem11Logical,sem12Logical,sem13Logical,sem14Logical,sem15Logical,sem16Logical,sem17Logical,sem18Logical,sem19Logical,sem20Logical,sem21Logical,sem22Logical,sem23Logical,sem24Logical,sem25Logical,sem26Logical] := by
  rw [slice_join proofBytes 95 5 6931, slice_join proofBytes 95 5 0, sem03Header_read, sem03Physical_read]
  rw [semanticRows_cons 23 3 sem03Physical sem03Physical_length (by omega)]
  rw [semanticParse04]
  rfl
theorem semanticParse02 : semanticRows 25 2 (slice proofBytes 58 6973) = some [sem02Logical,sem03Logical,sem04Logical,sem05Logical,sem06Logical,sem07Logical,sem08Logical,sem09Logical,sem10Logical,sem11Logical,sem12Logical,sem13Logical,sem14Logical,sem15Logical,sem16Logical,sem17Logical,sem18Logical,sem19Logical,sem20Logical,sem21Logical,sem22Logical,sem23Logical,sem24Logical,sem25Logical,sem26Logical] := by
  rw [slice_join proofBytes 58 37 6936, slice_join proofBytes 58 5 32, sem02Header_read, sem02Physical_read]
  rw [semanticRows_cons 24 2 sem02Physical sem02Physical_length (by omega)]
  rw [semanticParse03]
  rfl
theorem semanticParse01 : semanticRows 26 1 (slice proofBytes 53 6978) = some [sem01Logical,sem02Logical,sem03Logical,sem04Logical,sem05Logical,sem06Logical,sem07Logical,sem08Logical,sem09Logical,sem10Logical,sem11Logical,sem12Logical,sem13Logical,sem14Logical,sem15Logical,sem16Logical,sem17Logical,sem18Logical,sem19Logical,sem20Logical,sem21Logical,sem22Logical,sem23Logical,sem24Logical,sem25Logical,sem26Logical] := by
  rw [slice_join proofBytes 53 5 6973, slice_join proofBytes 53 5 0, sem01Header_read, sem01Physical_read]
  rw [semanticRows_cons 25 1 sem01Physical sem01Physical_length (by omega)]
  rw [semanticParse02]
  rfl
theorem semanticParse00 : semanticRows 27 0 (slice proofBytes 48 6983) = some [sem00Logical,sem01Logical,sem02Logical,sem03Logical,sem04Logical,sem05Logical,sem06Logical,sem07Logical,sem08Logical,sem09Logical,sem10Logical,sem11Logical,sem12Logical,sem13Logical,sem14Logical,sem15Logical,sem16Logical,sem17Logical,sem18Logical,sem19Logical,sem20Logical,sem21Logical,sem22Logical,sem23Logical,sem24Logical,sem25Logical,sem26Logical] := by
  rw [slice_join proofBytes 48 5 6978, slice_join proofBytes 48 5 0, sem00Header_read, sem00Physical_read]
  rw [semanticRows_cons 26 0 sem00Physical sem00Physical_length (by omega)]
  rw [semanticParse01]
  rfl
attribute [local irreducible] semanticRows
theorem pinned_semantic_rows : pinnedParsed.semantic = pinnedSemanticRows := by
  change (semanticRows 27 0 (slice proofBytes 48 6983)).getD [] = _
  rw [semanticParse00]
  rfl
#print axioms semanticParse00
#print axioms pinned_semantic_rows
end AspisRefine.Pinned
