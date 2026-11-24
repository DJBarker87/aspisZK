import AspisRRKS89Prefix

/-! An enriched transcript hit has a charged row-start read. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS90
open FS FS2 FS2.Duplex
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 OraclePortStoredExperimentC4 OraclePortStoredAdmissionC4
open AspisR33
open CanonicalCutEnrichedTranscript (Words)
attribute [local irreducible] GenericNoHit.hitFrom AspisAcceptance.bad
  transcriptR33 LiteralByteProtocol.protocol

theorem enriched_hit_has_read (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (w : Words)
    (hit : GenericNoHit.hitFrom (AspisAcceptance.bad AspisOneTx.decodePairS)
      (eval H (canon P)).2.statement []
      (transcriptR33 (pr D) (eval H (canon P)).2.stored H
        (eval H (canon P)).2.statement
        (RawCutTranscriptRun.proof w (eval H (canon P)).2.proof) 40).rounds) :
    let rs := (transcriptR33 (pr D) (eval H (canon P)).2.stored H
      (eval H (canon P)).2.statement
      (RawCutTranscriptRun.proof w (eval H (canon P)).2.proof) 40).rounds
    ∃ n, ∃ hn : n < rs.length,
      AspisAcceptance.bad AspisOneTx.decodePairS
        ⟨(eval H (canon P)).2.statement, rs.take n⟩ (rs[n]'hn).1 (rs[n]'hn).2 ∧
      n < 40 ∧ ∃ a,
      firstCell (chainR33 (pr D) (eval H (canon P)).2.stored H
        (eval H (canon P)).2.statement
        (RawCutTranscriptRun.proof w (eval H (canon P)).2.proof) n) = some a ∧
      a ∈ (eval H (ChargePrefix.charged D P)).1.map Prod.fst := by
  dsimp only
  obtain ⟨n, hn, hbad⟩ := AspisAcceptance.hit_exists_index
    (AspisAcceptance.bad AspisOneTx.decodePairS) (eval H (canon P)).2.statement
    (transcriptR33 (pr D) (eval H (canon P)).2.stored H
      (eval H (canon P)).2.statement
      (RawCutTranscriptRun.proof w (eval H (canon P)).2.proof) 40).rounds [] hit
  have hn40 : n < 40 := by simpa only [transcript_length] using hn
  have hne := AspisRec40.CleanRun.chains_read D n
    (transcriptR33 (pr D) (eval H (canon P)).2.stored H
      (eval H (canon P)).2.statement
      (RawCutTranscriptRun.proof w (eval H (canon P)).2.proof) n)
    (effectiveMessage D (eval H (canon P)).2.stored H
      (eval H (canon P)).2.statement
      (RawCutTranscriptRun.proof w (eval H (canon P)).2.proof) n)
    (by simpa only [AspisRows40.Protocol.protocol_r] using hn40)
  change firstCell (chainR33 (pr D) (eval H (canon P)).2.stored H
    (eval H (canon P)).2.statement
    (RawCutTranscriptRun.proof w (eval H (canon P)).2.proof) n) ≠ none at hne
  cases hf : firstCell (chainR33 (pr D) (eval H (canon P)).2.stored H
      (eval H (canon P)).2.statement
      (RawCutTranscriptRun.proof w (eval H (canon P)).2.proof) n) with
  | none => exact False.elim (hne hf)
  | some a =>
    refine ⟨n, hn, ?_, hn40, a, hf, AspisRR.RoundKS89.enriched_first_read D P H w n a hn40 hf⟩
    simpa only [List.nil_append] using hbad

#print axioms enriched_hit_has_read
end AspisRR.RoundKS90
end
