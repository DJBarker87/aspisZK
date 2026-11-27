import AspisR33WordStability
import AspisRows40FinalStarts
import R1FollowAppend

/-! Complete-experiment final-row decoding for NEW. Model only: deployed packed
`verify_hooked`, two-fold schedule; `verify_with_certificate` and one-fold
variants excluded. No weighting or probability statement is changed. -/
set_option autoImplicit false
noncomputable section
namespace AspisR33.FinalDecoding
open FS FS2 FS2.Duplex R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 CanonicalCutEnrichedTranscript

theorem message_enriched (D : LiteralByteProtocol.Decoder) (s : Bytes) (W : Words)
    (H : Bytes → State) (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof) (n : Nat) :
    effectiveMessage D s H pub (RawCutTranscriptRun.proof W pf) n =
      enrichMessage W (effectiveMessage D s H pub pf n) := by
  unfold effectiveMessage
  rw [transcript_enrich, message_enrich]

theorem chain_enriched (D : LiteralByteProtocol.Decoder) (s : Bytes) (W : Words)
    (H : Bytes → State) (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof) (n : Nat) :
    chainR33 (pr D) s H pub (RawCutTranscriptRun.proof W pf) n =
      chainR33 (pr D) s H pub pf n := by
  change LiteralByteSampler.samp n (transcriptR33 (pr D) s H pub (RawCutTranscriptRun.proof W pf) n)
    (effectiveMessage D s H pub (RawCutTranscriptRun.proof W pf) n) = _
  rw [transcript_enrich, message_enriched, RawCutTranscriptRun.byte_sampler_eq]
  rfl

/-- The actual recorded experiment returns the enriched canonical submitted
proof; the internally chosen row 33 remains the effective message. -/
theorem exp_output (D : LiteralByteProtocol.Decoder) (P : OraclePortStoredExperimentC4.Prover)
    (H : Bytes → State) :
    let C := OraclePortStoredAdmissionC4.canon P
    let i := (eval H C).2
    let W := BinCompiledRunWordStability.wordsFromRun D
      (OraclePortStoredExperimentC4.view (eval H (HitMass.original D dV_aspisR33 C)))
    (eval H (exp D P)).2.1 = (i.statement, RawCutTranscriptRun.proof W i.proof) := by
  dsimp only
  unfold exp HitMass.projected HitMass.annotated
  rw [eval_bind, HitMass.recorded_eval]
  simp only [eval]
  rw [HitMass.original_eval]
  rfl

/-- Exact OLD FinalDecodes conclusion interpreted in NEW, now on the entire
recorded experiment trace. The decoder is evaluated BEFORE the first read. -/
def FinalDecodes (D : LiteralByteProtocol.Decoder) (s : Bytes) (H : Bytes → State)
    (v : RawCutProverCompiler.RunView) : Prop :=
  ∀ n a, 33 ≤ n → n < 40 →
    firstCell (chainR33 (pr D) s H v.2.1.1 v.2.1.2 n) = some a →
    ∃ own pend g, AspisRows40.FinalStarts.decFinal a (tableBefore emptyTable v.1 a) =
      some (own, pend, g) ∧
      bfollow g (traceFrom v.1 a) own pend (tableBefore emptyTable v.1 a) =
        some (transcriptR33 (pr D) s H v.2.1.1 v.2.1.2 n,
          effectiveMessage D s H v.2.1.1 v.2.1.2 n,
          (eval H (chainR33 (pr D) s H v.2.1.1 v.2.1.2 n).toProgram).2)

/-- Every D, P and Q; exactly the old five premises, on the causal base prefix:
first-read budget, raw collision exclusion, first-33 format, tag, and submitted
late payload shape (34--39). No acceptance, hq, decoder correctness, stored-proof
correctness, or restriction on prover queries is assumed. -/
theorem final_decodes (D : LiteralByteProtocol.Decoder) (P : OraclePortStoredExperimentC4.Prover)
    (Q : Nat) (H : Bytes → State)
    (hQ : firstReads emptyTable
      (FinalRun.proverPrefix D (OraclePortStoredAdmissionC4.canon P) H) ≤ Q)
    (hout : ¬ hitsBad (AllAddressCollision.bad SelectedTranscriptParams.params.iv
      BinRawByteCollisionTargets.pred Q) emptyTable
      (FinalRun.proverPrefix D (OraclePortStoredAdmissionC4.canon P) H))
    (format : RWireCheckedFormat.Format (eval H (OraclePortStoredAdmissionC4.canon P)).2.proof)
    (tag : (eval H (OraclePortStoredAdmissionC4.canon P)).2.statement.tag = 2)
    (late : FinalShape.LatePayload (eval H (OraclePortStoredAdmissionC4.canon P)).2.proof) :
    FinalDecodes D (eval H (OraclePortStoredAdmissionC4.canon P)).2.stored H (eval H (exp D P)) := by
  let C := OraclePortStoredAdmissionC4.canon P
  let i := (eval H C).2
  let W := BinCompiledRunWordStability.wordsFromRun D
    (OraclePortStoredExperimentC4.view (eval H (HitMass.original D dV_aspisR33 C)))
  have hlit : FinalLiteral.LateLiteral i.proof := by
    dsimp only [i, C]
    rw [OraclePortStoredAdmissionC4.canon_eval] at late ⊢
    exact FinalLiteral.lateLiteral_of_canon _ late
  have hv : FinalLegacy.Valid40 i.proof := ⟨format.1, hlit⟩
  have out := exp_output D P H
  change (eval H (exp D P)).2.1 = (i.statement, RawCutTranscriptRun.proof W i.proof) at out
  intro n a hlo hhi hfirst
  rw [out, chain_enriched] at hfirst
  have hb := WordStability.prover_decodes_and_follows40 D C H format hlit tag Q hQ hout
    n hlo hhi a hfirst
  obtain ⟨own, pend, g, hd, hf⟩ := hb
  have hrow : AspisRows40.Starts.finalRow a = some n := by
    have hc := FinalLegacy.chain_firstCell_eq40 D i.stored H i.statement i.proof hv n hhi
    rw [AspisRec40.FinalLegacy.legacy_firstCell _ _ _ n (by omega) (by omega) (by omega),
      hfirst] at hc
    have hae := Option.some.inj hc
    rw [hae]
    unfold UnifiedSteps.address
    rw [AspisRows40.Starts.finalRow_absorb _ n hhi, if_pos hlo]
  have hread : Read (FinalRun.proverPrefix D C H) a := by
    have hr := WordRun.frame_read40 D C H n hhi
    rw [AspisRec40.Frames.frame_eq] at hr
    dsimp only [WordRun.Run40] at hr
    rw [← chain_effective, hfirst, Option.getD_some] at hr
    exact hr
  obtain ⟨tail, ht⟩ := FinalRun.exp_prefix D P H
  have ht' : (eval H (exp D P)).1 = FinalRun.proverPrefix D C H ++ tail := ht
  have htab : tableBefore emptyTable (eval H (exp D P)).1 a =
      tableBefore emptyTable (FinalRun.proverPrefix D C H) a := by
    rw [ht']; exact TraceAppend.tableBefore_append _ _ _ _ hread
  refine ⟨own, pend, g, ?_, ?_⟩
  · rw [htab]
    unfold AspisRows40.FinalStarts.decFinal
    rw [AspisRows40.Starts.decAspis_final _ _ _ n hrow]
    exact hd
  · rw [htab, ht', TraceAppend.traceFrom_append _ _ _ hread]
    have followed := FollowAppend.bfollow_append_of_some g _ tail own pend _ _ hf
    rw [out, transcript_enrich, message_enriched, chain_enriched]
    exact followed

#print axioms message_enriched
#print axioms chain_enriched
#print axioms exp_output
#print axioms FinalDecodes
#print axioms final_decodes
end AspisR33.FinalDecoding
end
