import AspisRRKS90HitRead

/-! Enrichment preserves the entire sampled chain at a hit row. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS91
open FS FS2 FS2.Duplex
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 OraclePortStoredExperimentC4 OraclePortStoredAdmissionC4
open AspisR33
open CanonicalCutEnrichedTranscript (Words)
attribute [local irreducible] GenericNoHit.hitFrom AspisAcceptance.bad transcriptR33

theorem enriched_hit_chain (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (w : Words)
    (hit : GenericNoHit.hitFrom (AspisAcceptance.bad AspisOneTx.decodePairS)
      (eval H (canon P)).2.statement []
      (transcriptR33 (pr D) (eval H (canon P)).2.stored H
        (eval H (canon P)).2.statement
        (RawCutTranscriptRun.proof w (eval H (canon P)).2.proof) 40).rounds) :
    let i := (eval H (canon P)).2
    let rs := (transcriptR33 (pr D) i.stored H i.statement
      (RawCutTranscriptRun.proof w i.proof) 40).rounds
    ∃ n, ∃ hn : n < rs.length,
      AspisAcceptance.bad AspisOneTx.decodePairS
        ⟨i.statement, rs.take n⟩ (rs[n]'hn).1 (rs[n]'hn).2 ∧
      n < 40 ∧ ∃ a,
      firstCell (chainR33 (pr D) i.stored H i.statement i.proof n) = some a ∧
      a ∈ (eval H (ChargePrefix.charged D P)).1.map Prod.fst ∧
      chainR33 (pr D) i.stored H i.statement (RawCutTranscriptRun.proof w i.proof) n =
        chainR33 (pr D) i.stored H i.statement i.proof n := by
  dsimp only
  obtain ⟨n, hn, hb, hn40, a, hf, hr⟩ := AspisRR.RoundKS90.enriched_hit_has_read D P H w hit
  refine ⟨n, hn, hb, hn40, a, ?_, hr, ?_⟩
  · rw [FinalDecoding.chain_enriched] at hf
    exact hf
  · exact FinalDecoding.chain_enriched D _ w H _ _ n

#print axioms enriched_hit_chain
end AspisRR.RoundKS91
end
