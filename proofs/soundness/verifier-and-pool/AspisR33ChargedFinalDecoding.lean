import AspisR33ChargeHitMass
import AspisR33FinalDecoding

/-! R33 final decoding on the charged prefix itself. Model only: deployed packed
`verify_hooked`, two-fold schedule; external-certificate and one-fold variants
excluded. The complete actual prover trace is retained, without freshness. -/
set_option autoImplicit false
noncomputable section
namespace AspisR33.ChargedFinalDecoding
open FS FS2 FS2.Duplex R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 CanonicalCutEnrichedTranscript
open OraclePortStoredExperimentC4 OraclePortStoredAdmissionC4

/-- The charged compiler's builder and the full compiler's builder agree.
This compares data views only; no oracle-dependent prover is constructed. -/
theorem base_words (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) :
    BinCompiledRunWordStability.wordsFromRun D (eval H (ChargePrefix.base D P)) =
      BinCompiledRunWordStability.wordsFromRun D
        (view (eval H (HitMass.original D dV_aspisR33 (canon P)))) := by
  rw [WordStability.original_words]
  apply builder_congr
  rw [ChargePrefix.base_eval]
  refine ⟨rfl, rfl, ?_, rfl⟩
  intro j hj
  exact (effectiveProof_off33 D _ H _ _ j hj).symm

/-- Late-row decoding at the earliest read in the actual charged prefix.
Exactly the five OLD premises interpreted in NEW; submitted slot 33 is free. -/
theorem final_decodes (D : LiteralByteProtocol.Decoder) (P : Prover)
    (Q : Nat) (H : Bytes → State)
    (hQ : firstReads emptyTable (eval H (ChargePrefix.base D P)).1 ≤ Q)
    (hout : ¬ hitsBad (AllAddressCollision.bad SelectedTranscriptParams.params.iv
      BinRawByteCollisionTargets.pred Q) emptyTable (eval H (ChargePrefix.base D P)).1)
    (format : RWireCheckedFormat.Format (eval H (ChargePrefix.base D P)).2.1.2)
    (tag : (eval H (ChargePrefix.base D P)).2.1.1.tag = 2)
    (late : FinalShape.LatePayload (eval H (ChargePrefix.base D P)).2.1.2) :
    FinalDecoding.FinalDecodes D (eval H (canon P)).2.stored H
      (eval H (ChargePrefix.charged D P)) := by
  rw [ChargePrefix.base_eval] at hQ hout format tag late
  let C := canon P
  let i := (eval H C).2
  let W := BinCompiledRunWordStability.wordsFromRun D
    (view (eval H (HitMass.original D dV_aspisR33 C)))
  have hlit : FinalLiteral.LateLiteral i.proof := by
    dsimp only [i, C]
    rw [canon_eval] at late ⊢
    exact FinalLiteral.lateLiteral_of_canon _ late
  have hv : FinalLegacy.Valid40 i.proof := ⟨format.1, hlit⟩
  have out : (eval H (ChargePrefix.charged D P)).2.1 =
      (i.statement, RawCutTranscriptRun.proof W i.proof) := by
    rw [ChargePrefix.charged_eval, base_words, ChargePrefix.base_eval]
  intro n a hlo hhi hfirst
  rw [out, FinalDecoding.chain_enriched] at hfirst
  obtain ⟨own, pend, g, hd, hf⟩ := WordStability.prover_decodes_and_follows40
    D C H format hlit tag Q hQ hout n hlo hhi a hfirst
  have hrow : AspisRows40.Starts.finalRow a = some n := by
    have hc := FinalLegacy.chain_firstCell_eq40 D i.stored H i.statement i.proof hv n hhi
    rw [AspisRec40.FinalLegacy.legacy_firstCell _ _ _ n (by omega) (by omega) (by omega),
      hfirst] at hc
    rw [Option.some.inj hc]
    unfold UnifiedSteps.address
    rw [AspisRows40.Starts.finalRow_absorb _ n hhi, if_pos hlo]
  have tr : (eval H (ChargePrefix.charged D P)).1 = FinalRun.proverPrefix D C H := by
    rw [ChargePrefix.charged_eval, ChargePrefix.base_eval]
  refine ⟨own, pend, g, ?_, ?_⟩
  · rw [tr]
    unfold AspisRows40.FinalStarts.decFinal
    rw [AspisRows40.Starts.decAspis_final _ _ _ n hrow]
    exact hd
  · rw [tr, out, transcript_enrich, FinalDecoding.message_enriched,
      FinalDecoding.chain_enriched]
    exact hf

#print axioms base_words
#print axioms final_decodes
end AspisR33.ChargedFinalDecoding
end
