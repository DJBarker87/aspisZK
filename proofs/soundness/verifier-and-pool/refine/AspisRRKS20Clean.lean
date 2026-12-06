import AspisRRKS19Canon
import AspisR33CheckedAcceptance

/-! Acceptance and canonical row validity for the parameterised decision. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS20
open FS FS2 FS2.Duplex
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 AspisR1.OraclePortStoredExperimentC4 AspisR1.OraclePortStoredAdmissionC4
open AspisR1.OraclePortStoredDecisionDraftC4 AspisR1.OraclePortCompactDraft
open AspisOneTx AspisR33 AspisR33.Run AspisRR.RoundKS14
attribute [local instance] Classical.propDecidable

theorem accepted_decision (D : LiteralByteProtocol.Decoder) (d : Decision)
    (P : Prover) (H : Bytes → State)
    (ha : (eval H (HitMass.original D d P)).2.2 = true) :
    (eval H (d (input P H).stored (reached40 D P H) (terminal40 P H))).2 = true := by
  rw [HitMass.original_eval] at ha
  change (eval H (AspisR33.Decision.verifier D (input P H).stored (d (input P H).stored)
    (input P H).statement (input P H).proof)).2 = true at ha
  rw [AspisR33.Decision.verifier_eval] at ha
  exact ha

theorem accepted_guard (node : Node) (D : LiteralByteProtocol.Decoder)
    (P : Prover) (H : Bytes → State)
    (ha : (eval H (HitMass.original D (decision node) P)).2.2 = true) :
    OraclePortAdmission.Guard (take33 (reached40 D P H)) := by
  have h := accepted_decision D (decision node) P H ha
  unfold AspisRR.RoundKS14.decision at h
  split at h
  · rename_i guard
    exact guard.1
  · simp [eval] at h

theorem canonical_valid (node : Node) (D : LiteralByteProtocol.Decoder)
    (P : Prover) (H : Bytes → State)
    (ha : (eval H (HitMass.original D (decision node) (canon P))).2.2 = true) :
    ∀ row, row < 33 → LiteralTranscript.valid row ((input (canon P) H).proof row) := by
  have guard := accepted_guard node D (canon P) H ha
  rw [reached_take33] at guard
  have shape := D0ScheduleAdmission.shape_of_schedule D H (input (canon P) H).statement
    (input (canon P) H).proof guard.2.1
  intro row bound
  have v := R16CanonReduction.valid_of_shape _ shape row bound
  have idem : R16CanonReduction.proof (input (canon P) H).proof = (input (canon P) H).proof := by
    simp only [AspisR33.Run.input, canon_eval, canonInput]
    funext i
    exact AspisR33.Checked.message_idem i _
  rw [idem] at v
  exact v

#print axioms accepted_decision
#print axioms accepted_guard
#print axioms canonical_valid
end AspisRR.RoundKS20
end
