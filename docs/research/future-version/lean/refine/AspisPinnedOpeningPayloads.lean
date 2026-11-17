import AspisPinnedOpening0WideRead
import AspisPinnedOpening1WideRead
import AspisPinnedFinalMessageWideRead
import AspisPinnedCircleRead
import AspisPinnedOpeningMessage28
import AspisPinnedCommittedRoots

/-! Exact decoded payloads for every row consumed by the matching reader. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 OraclePortCompactDraft
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisRefine.Pinned AspisRefine.PinnedCertificates

def PinnedOpeningPayloads : SelectedOpeningData.Payloads where
  row25 := PinnedCircle0
  row26 := PinnedCircle1
  row27 := GammaSum5Low
  row28 := PinnedC0
  row29 := Opening0Coefficients
  row30 := (reply1080,Opening1Coefficients)
  row31 := FinalMessageValues

attribute [local irreducible] proofBytes

theorem PinnedKappaPayloadDecode : OpeningRecordCodec.decode .kappa (rowBytes pinnedParsed 28) =
    some PinnedC0 := by
  have he : rowBytes pinnedParsed 28 = OpeningRecordCodec.encode (row := .kappa) PinnedC0 := by
    change framed (slice proofBytes 7495 32) = _
    rw [row28Physical_read]
    rfl
  rw [he,OpeningRecordCodec.decode_encode]

theorem PinnedOpening0Decode : OpeningRecordCodec.decode .first (rowBytes pinnedParsed 29) =
    some Opening0Coefficients := by
  have he : rowBytes pinnedParsed 29 = OpeningRecordCodec.encode (row := .first) Opening0Coefficients := by
    change framed (slice proofBytes 7527 224) = _
    rw [Opening0WideSequenceEncode]
    rfl
  rw [he,OpeningRecordCodec.decode_encode]

theorem PinnedOpening1Decode : OpeningRecordCodec.decode .second (rowBytes pinnedParsed 30) =
    some (reply1080,Opening1Coefficients) := by
  have hb : slice proofBytes 7751 32 = bytes reply1080 := by
    rw [committed2_read]
    rfl
  have he : rowBytes pinnedParsed 30 = OpeningRecordCodec.encode
      (row := .second) (reply1080,Opening1Coefficients) := by
    change framed (slice proofBytes 7751 256) = _
    rw [slice_join proofBytes 7751 32 224,hb,Opening1WideSequenceEncode]
    rfl
  rw [he,OpeningRecordCodec.decode_encode]

theorem PinnedFinalMessageDecode : OpeningRecordCodec.decode .final (rowBytes pinnedParsed 31) =
    some FinalMessageValues := by
  have he : rowBytes pinnedParsed 31 = OpeningRecordCodec.encode (row := .final) FinalMessageValues := by
    change framed (slice proofBytes 8007 2048) = _
    rw [FinalMessageWideSequenceEncode]
    rfl
  rw [he,OpeningRecordCodec.decode_encode]

#print axioms PinnedKappaPayloadDecode
#print axioms PinnedOpening0Decode
#print axioms PinnedOpening1Decode
#print axioms PinnedFinalMessageDecode
end AspisRefine.PinnedArithmetic
