import AspisLib_QueryAccounting
import BinDecoderInitialStarts

set_option autoImplicit false
noncomputable section
namespace AspisR1.BinHonestStartFramesCoreS5
open FS FS2 FS2.Duplex R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open CanonicalAddressEmbedding

/-- Pure decoder fact. No concrete selected parameter structure is reduced in this proof. -/
theorem row0_decode_none {M Cv : Type} {L : Nat} (p : Params M Cv L)
    (hD5 : 5 ≤ p.D) (hlabel : p.lbl 0 = 160)
    (pub : UnifiedSampler.Public L) (s : State) (T : Table (Addr L) State) :
    UnifiedDecoder.decode p hD5 pub (PublicInitFrame.row0 p hD5 s) T = none := by
  have he0 : PublicInitFrame.emptyRecord.length ≤ p.D := by
    simpa only [PublicInitFrame.emptyRecord, List.length_cons, List.length_nil] using hD5
  have hl : p.lbl 0 = UnifiedLabels.label 0 := hlabel.trans UnifiedLabels.label_zero.symm
  have h := UnifiedDecoder.decode_of_absorb p hD5 pub T s 0
    PublicInitFrame.emptyRecord he0 (by decide) hl
  unfold PublicInitFrame.row0
  rw [← hlabel]
  rw [h, UnifiedDecoder.component_initial]
  simp [DecoderStateList.lift, UnifiedInitialDecoder.decode, InitialDecoder.decode,
    PublicInitAbsorbSeparation.parse_init_absorb_none]

/-- Lift the pure rejection through canonical raw decoding before specialization. -/
theorem row0_raw_none {M Cv : Type} {L : Nat} (p : Params M Cv L)
    (hD5 : 5 ≤ p.D) (hlabel : p.lbl 0 = 160)
    (pub : UnifiedSampler.Public L) (s : State) (T : Table Bytes State) :
    RawUnifiedDecoder.decode p hD5 pub (PublicInitFrame.row0 p hD5 s).toBytes T = none := by
  have hc : CanonicalByteAddress.Canonical (PublicInitFrame.row0 p hD5 s) := by
    unfold PublicInitFrame.row0
    exact CanonicalByteAddress.canonical_ofBytes _ _
  let a : AddrC L := ⟨PublicInitFrame.row0 p hD5 s, hc⟩
  change RawUnifiedDecoder.decode p hD5 pub (toBytes a) T = none
  exact (RawUnifiedDecoder.decode_of_canonical p hD5 pub a T).trans
    (RawUnifiedDecoder.atCanonical_none p hD5 pub a T
      (row0_decode_none p hD5 hlabel pub s (RawBoundedTrace.table L T)))

/-- The outer adaptive-selection/map logic is proved with abstract choices.
This avoids expanding the concrete selected word-choice function in the caller. -/
theorem adaptive_none_of_raw_none (pubChoice : RawAdaptiveLiteralDecoder.PublicChoice)
    (words : RawLiteralDecoderDensity.WordChoice)
    (hD : 5 ≤ SelectedTranscriptParams.params.D)
    (a : Bytes) (T : Table Bytes State)
    (h : ∀ pub, RawUnifiedDecoder.decode SelectedTranscriptParams.params hD pub a T = none) :
    RawAdaptiveLiteralDecoder.decode pubChoice words a T = none := by
  unfold RawAdaptiveLiteralDecoder.decode
  cases hs : pubChoice a T with
  | none => rfl
  | some pub =>
    simp only [Option.bind_some]
    simpa only [RawLiteralDecoderDensity.decode, h pub, Option.map_none]

#print axioms adaptive_none_of_raw_none
#print axioms row0_raw_none
#print axioms UnifiedLabels.label_zero
#print axioms row0_decode_none
end AspisR1.BinHonestStartFramesCoreS5
end
