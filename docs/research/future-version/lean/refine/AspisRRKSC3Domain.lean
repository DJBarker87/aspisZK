import AspisRRKS95Decoder
import AspisRRKS15Pass

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKSC3
open FS FS2 FS2.Duplex R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisR1 DecodedFirstReadUnionBound
open AspisPerStep.WeightedFirstRead

/-- The chooser is fixed before the current challenge, with no other restriction. -/
def finOf (choose : RawLiteralDecoderDensity.WordChoice) (n : Nat) : AspisRows40.Starts.BDec := fun a T =>
  (RawPublicSelectionLift.select AspisRows40.FinalByte.L (AspisRows40.FinalByte.select n) a T).bind fun pub =>
    ((CanonicalRawTrace.decode AspisRows40.FinalByte.L a).bind fun ac =>
      AspisRows40.FinalByte.atCanonical pub n ac T).map fun r =>
        (r.1, r.2.1, fun x xs => RawLiteralDecoderDensity.restore (choose a T) (r.2.2 x xs))

def decoderOf (choose : RawLiteralDecoderDensity.WordChoice) : AspisRows40.Starts.BDec := fun a T =>
  match RawAdaptiveLiteralDecoder.decode RawFullPublicSelection.select choose a T with
  | some r => some r
  | none => match AspisRows40.Starts.finalRow a with
            | some n => finOf choose n a T
            | none => none

/-- Weight accounting uses only the success domain, not restored words. -/
def SameDomain (dec : AspisRows40.Starts.BDec) : Prop :=
  ∀ a T, dec a T = none ↔ AspisRows40.FinalStarts.decFinal a T = none

theorem r1_none (choose : RawLiteralDecoderDensity.WordChoice) (a : Bytes) (T : Table Bytes State) :
    RawAdaptiveLiteralDecoder.decode RawFullPublicSelection.select choose a T = none ↔
      RecordedBinaryExperimentBin.dec a T = none := by
  simp only [RawAdaptiveLiteralDecoder.decode, RecordedBinaryExperimentBin.dec]
  cases hp : RawFullPublicSelection.select a T with
  | none => simp
  | some pub => simp [RawLiteralDecoderDensity.decode]

theorem fin_none (choose : RawLiteralDecoderDensity.WordChoice) (n : Nat)
    (a : Bytes) (T : Table Bytes State) :
    finOf choose n a T = none ↔ AspisRows40.FinalByte.fin n a T = none := by
  simp [finOf, AspisRows40.FinalByte.fin]

theorem decoder_domain (choose : RawLiteralDecoderDensity.WordChoice) : SameDomain (decoderOf choose) := by
  intro a T
  unfold decoderOf AspisRows40.FinalStarts.decFinal AspisRows40.Starts.decAspis
  cases h : RawAdaptiveLiteralDecoder.decode RawFullPublicSelection.select choose a T with
  | none =>
    rw [(r1_none choose a T).mp h]
    cases hf : AspisRows40.Starts.finalRow a with
    | none => rfl
    | some n => exact fin_none choose n a T
  | some r =>
    have hn : RecordedBinaryExperimentBin.dec a T ≠ none := by
      intro hn
      have := (r1_none choose a T).mpr hn
      rw [h] at this
      cases this
    cases ho : RecordedBinaryExperimentBin.dec a T with
    | none => exact (hn ho).elim
    | some s => simp

theorem decoder_old : decoderOf LiteralTableWordChoiceBin.choose = AspisRows40.FinalStarts.decFinal := rfl

theorem weight_domain (dec : AspisRows40.Starts.BDec) (domain : SameDomain dec)
    (wt : Bytes → Table Bytes State → ℚ) (T : Table Bytes State) (tr : List (Bytes × State)) :
    decoderFirstWeight dec wt T tr =
      decoderFirstWeight AspisRows40.FinalStarts.decFinal wt T tr := by
  induction tr generalizing T with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨a,v⟩
    simp only [decoderFirstWeight, ne_eq, domain a T, ih]

#print axioms r1_none
#print axioms fin_none
#print axioms decoder_domain
#print axioms decoder_old
#print axioms weight_domain
end AspisRR.RoundKSC3
end
