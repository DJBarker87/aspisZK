import AspisPinnedClaimRead00
import AspisPinnedClaimRead01
import AspisPinnedClaimRead02
import AspisPinnedClaimRead03
import AspisPinnedClaimRead04
import AspisPinnedClaimRead05
import AspisPinnedCircleCertificates
import AspisPinnedSemanticParse
import AspisPinnedClaimedValue

/-! Stored circle payloads preserve all point and extra claims. These exact
model codec reads do not assume semantic equations or acceptance. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 OraclePortCompactDraft
open AspisRefine.Pinned AspisRefine.PinnedCertificates

def PinnedCircle0 : CircleRecordCodec.Payload 0 :=
  Fin.append GammaSum0Low (Fin.append GammaSum1Low (Fin.append GammaSum2Low GammaSum3Low))
def PinnedCircle1 : CircleRecordCodec.Payload 1 := GammaSum4Low


theorem PinnedCircle0Physical : sem25Physical = HonestCompactValues.compactValues PinnedCircle0 := by
  rw [← sem25Physical_read]
  rw [slice_join proofBytes 4706 464 1392,slice_join proofBytes 5170 464 928,
    slice_join proofBytes 5634 464 464]
  rw [GammaSum0CompactRead,GammaSum1CompactRead,GammaSum2CompactRead,GammaSum3CompactRead]
  change _ = HonestCompactValues.compactValues
    (Fin.append GammaSum0Low (Fin.append GammaSum1Low (Fin.append GammaSum2Low GammaSum3Low)))
  rw [compact_values_append,compact_values_append,compact_values_append]

theorem PinnedCircle1Physical : sem26Physical = HonestCompactValues.compactValues PinnedCircle1 :=
  sem26Physical_read.symm.trans GammaSum4CompactRead

theorem PinnedCircle0Logical : sem25Logical = CircleRecordCodec.encode PinnedCircle0 := by
  have hx := HonestCompactValues.compactValues_expand PinnedCircle0
  change expand 116 (HonestCompactValues.compactValues PinnedCircle0) = _ at hx
  rw [sem25Logical,PinnedCircle0Physical,hx]
  change HonestCompactRows.header 25 ++ SelectedFieldSequenceCodec.encodeLow PinnedCircle0 =
    RecordFrameCodec.frame 4 (SelectedFieldSequenceCodec.encodeLow PinnedCircle0)
  rw [RecordFrameCodec.frame,SelectedFieldSequenceCodec.encodeLow_length]
  rfl

theorem PinnedCircle1Logical : sem26Logical = CircleRecordCodec.encode PinnedCircle1 := by
  have hx := HonestCompactValues.compactValues_expand PinnedCircle1
  change expand 29 (HonestCompactValues.compactValues PinnedCircle1) = _ at hx
  rw [sem26Logical,PinnedCircle1Physical,hx]
  change HonestCompactRows.header 26 ++ SelectedFieldSequenceCodec.encodeLow PinnedCircle1 =
    RecordFrameCodec.frame 5 (SelectedFieldSequenceCodec.encodeLow PinnedCircle1)
  rw [RecordFrameCodec.frame,SelectedFieldSequenceCodec.encodeLow_length]
  rfl

theorem PinnedCircle0Decode : CircleRecordCodec.decode 0 (rowBytes pinnedParsed 25) = some PinnedCircle0 := by
  rw [rowBytes,ite_eq_left (by omega : (25:Nat)<27),pinned_semantic_rows]
  change CircleRecordCodec.decode 0 sem25Logical = _
  rw [PinnedCircle0Logical,CircleRecordCodec.decode_encode]

theorem PinnedCircle1Decode : CircleRecordCodec.decode 1 (rowBytes pinnedParsed 26) = some PinnedCircle1 := by
  rw [rowBytes,ite_eq_left (by omega : (26:Nat)<27),pinned_semantic_rows]
  change CircleRecordCodec.decode 1 sem26Logical = _
  rw [PinnedCircle1Logical,CircleRecordCodec.decode_encode]

theorem PinnedGammaDecode : OpeningRecordCodec.decode .gamma (rowBytes pinnedParsed 27) =
    some GammaSum5Low := by
  have he : rowBytes pinnedParsed 27 = OpeningRecordCodec.encode (row := .gamma) GammaSum5Low := by
    change framed (expand 29 (slice proofBytes 7031 464)) = _
    rw [GammaSum5CompactRead,HonestCompactValues.compactValues_expand]
    exact gamma_framed GammaSum5Low
  rw [he]
  exact OpeningRecordCodec.decode_encode (row := .gamma) GammaSum5Low


/-- All six vectors retain the codec's selected order, including extra and before-Z1. -/
theorem PinnedYFromPayloads : SelectedOpeningClaims.Y PinnedCircle0 PinnedCircle1 GammaSum5Low =
    PinnedY := by
  have h := circle_y_append GammaSum0Low GammaSum1Low GammaSum2Low GammaSum3Low GammaSum4Low GammaSum5Low
  change SelectedOpeningClaims.Y PinnedCircle0 PinnedCircle1 GammaSum5Low = _ at h
  rw [h]
  funext j l
  fin_cases j <;> rfl

#print axioms PinnedGammaDecode
#print axioms PinnedYFromPayloads
#print axioms PinnedCircle0Physical
#print axioms PinnedCircle1Physical
#print axioms PinnedCircle0Logical
#print axioms PinnedCircle1Logical
#print axioms PinnedCircle0Decode
#print axioms PinnedCircle1Decode
end AspisRefine.PinnedArithmetic
