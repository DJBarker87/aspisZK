import AspisRRKS79Terminal
import AspisRRKS21Rows

/-! Canonical transcript reconstruction for arbitrary recovered words. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
noncomputable section
namespace AspisRR.RoundKS86
open FS FS2 FS2.Duplex
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 AspisR1.OraclePortStoredExperimentC4 AspisR1.OraclePortStoredAdmissionC4
open AspisR1.OraclePortStoredDecisionDraftC4 AspisR1.OraclePortReaderPlumbingC6
open AspisR1.OraclePortCompactDraft
open AspisOneTx AspisR33 AspisR33.Checks AspisR33.Run AspisR33.Checked
open AspisRR.RoundKS14
open CanonicalCutEnrichedTranscript (Words)
attribute [local irreducible] LiteralByteProtocol.protocol LiteralByteSampler.samp FS2.Protocol.transcript transcriptR33
  AspisRR.RoundKS14.decision

theorem canonical_rows (node : Node) (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State)
    (accepted : (eval H (HitMass.original D (decision node) (canon P))).2.2 = true)
    (p : Parsed) (q : Fin 22 → Fin 262144) (w : Words) :
    reword w (typedRows p q (reached40 D (canon P) H)) =
      (transcriptR33 (pr D) (input (canon P) H).stored H
        (input (canon P) H).statement (enrich w (input (canon P) H)).proof 40).rounds := by
  have late : ∀ n, 34 ≤ n → ∃ m, (input (canon P) H).proof n = R16CanonReduction.message n m :=
    fun n _ => ⟨(input P H).proof n, by simp only [AspisR33.Run.input, canon_eval, canonInput]; rfl⟩
  have restored := rows_gen p q w _
    (ok_gen D (input (canon P) H).stored H (input (canon P) H).statement
      (input (canon P) H).proof w (AspisRR.RoundKS20.canonical_valid node D P H accepted) late)
  rw [restored]
  dsimp only [OraclePortStoredExperimentC4.enrich]
  rw [transcript_enrich]
  rfl

#print axioms canonical_rows
end AspisRR.RoundKS86
end
