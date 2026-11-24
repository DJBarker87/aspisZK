import AspisRRKS88Events
import AspisR33CleanRun

/-! First-cell reads for arbitrary enrichment of the canonical transcript. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS89
open FS FS2 FS2.Duplex
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 OraclePortStoredExperimentC4 OraclePortStoredAdmissionC4
open AspisR33
open CanonicalCutEnrichedTranscript (Words)

theorem enriched_first_read (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (w : Words) (n : Nat) (a : Bytes) (hn : n < 40)
    (hf : firstCell (chainR33 (pr D) (eval H (canon P)).2.stored H
      (eval H (canon P)).2.statement (RawCutTranscriptRun.proof w (eval H (canon P)).2.proof) n) = some a) :
    a ∈ (eval H (ChargePrefix.charged D P)).1.map Prod.fst := by
  apply CleanRun.charged_reads D P H n a hn
  rw [ChargePrefix.charged_eval, ChargePrefix.base_eval]
  dsimp only
  rw [FinalDecoding.chain_enriched] at hf ⊢
  exact hf

#print axioms enriched_first_read
end AspisRR.RoundKS89
end
