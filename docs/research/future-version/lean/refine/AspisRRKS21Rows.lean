import AspisRRKS20Clean

/-! Canonical row reconstruction for the parameterised decision. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
noncomputable section
namespace AspisRR.RoundKS21
open FS FS2 FS2.Duplex
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 AspisR1.OraclePortStoredExperimentC4 AspisR1.OraclePortStoredAdmissionC4
open AspisR1.OraclePortStoredDecisionDraftC4 AspisR1.OraclePortReaderPlumbingC6
open AspisR1.OraclePortCompactDraft
open AspisOneTx AspisR33 AspisR33.Checks AspisR33.Run AspisR33.Checked
open AspisRR.RoundKS14
open CanonicalCutEnrichedTranscript (Words enrichMessage enrichRounds)
attribute [local irreducible] LiteralByteProtocol.protocol LiteralByteSampler.samp FS2.Protocol.transcript transcriptR33
  AspisRR.RoundKS14.decision

theorem rows_eq (node : Node) (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State)
    (accepted : (eval H (HitMass.original D (decision node) (canon P))).2.2 = true)
    (p : Parsed) (q : Fin 22 → Fin 262144) :
    reword (BinCompiledRunWordStability.wordsFromRun D
      (view (eval H (HitMass.original D (decision node) (canon P)))))
      (typedRows p q (reached40 D (canon P) H)) =
        rows40 D (decision node) (canon P) H := by
  let w := BinCompiledRunWordStability.wordsFromRun D
    (view (eval H (HitMass.original D (decision node) (canon P))))
  have hrun : (eval H (HitMass.original D (decision node) (canon P))).2.1 = input (canon P) H := by
    rw [HitMass.original_eval]
  have hout : output40 D (decision node) (canon P) H = enrich w (AspisR33.Run.input (canon P) H) := by
    unfold output40
    rw [HitMass.annotated, recorded_eval40]
    dsimp only
    rw [hrun]
  have late : ∀ n, 34 ≤ n → ∃ m, (AspisR33.Run.input (canon P) H).proof n = R16CanonReduction.message n m :=
    fun n _ => ⟨(AspisR33.Run.input P H).proof n, by simp only [AspisR33.Run.input, canon_eval, canonInput]; rfl⟩
  have restored := rows_gen p q w _
    (ok_gen D (AspisR33.Run.input (canon P) H).stored H (AspisR33.Run.input (canon P) H).statement
      (AspisR33.Run.input (canon P) H).proof w (RoundKS20.canonical_valid node D P H accepted) late)
  change reword w (typedRows p q (reached40 D (canon P) H)) = _
  rw [restored]
  unfold rows40
  rw [hout]
  dsimp only [OraclePortStoredExperimentC4.enrich]
  rw [transcript_enrich]
  rfl

#print axioms rows_eq
end AspisRR.RoundKS21
end
