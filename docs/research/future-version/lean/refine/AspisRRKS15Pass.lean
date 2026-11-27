import AspisRRKS15DecisionWeight
import AspisRRKS7Campaign

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS15
open FS FS2 R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisR1 AspisR1.OraclePortStoredExperimentC4 AspisR1.DecodedFirstReadUnionBound
open AspisPerStep.WeightedFirstRead AspisR33 AspisRR.RoundKS14
attribute [local instance] Classical.propDecidable

theorem pass_weight (node : Node) (hsep : Separated node) (D : LiteralByteProtocol.Decoder)
    (input : Input) (H : Bytes → State) (T : Table Bytes State) :
    decoderFirstWeight AspisRows40.FinalStarts.decFinal AspisCharge40.charge40 T
      (eval H (AspisR33.HitMass.verifier D (AspisRR.RoundKS14.decision node) input)).1 ≤
      AspisRowStarts40.verifierCharge40 := by
  let row := eval H (AspisR33.rowsR33 (AspisR33.pr D) input.stored input.proof 40 0
    ⟨input.statement,[]⟩)
  let tail := (eval H (AspisRR.RoundKS14.decision node input.stored
    (LiteralTranscript.erasePrefix row.2) (LiteralTranscript.erase (input.proof 40)))).1
  have rows : decoderFirstWeight AspisRows40.FinalStarts.decFinal AspisCharge40.charge40 T
      row.1 ≤ AspisRowStarts40.verifierCharge40 := by
    simpa only [AspisR33.Starts.verifier, eval_bind, eval, List.append_nil] using
      AspisR33.RowStarts40.verifier_weight40 D input.stored (fun _ _ => true) H
        input.statement input.proof T
  have tailW := decision_weight_zero node hsep input.stored (LiteralTranscript.erasePrefix row.2)
    (LiteralTranscript.erase (input.proof 40)) H (applyTrace T row.1)
  rw [AspisR33.HitMass.verifier, AspisR33.Decision.verifier, eval_bind]
  change decoderFirstWeight _ _ T (row.1 ++ tail) ≤ _
  rw [decoderFirstWeight_append]
  linarith

theorem nodeC_pass_weight (D : LiteralByteProtocol.Decoder) (input : Input)
    (H : Bytes → State) (T : Table Bytes State) :
    decoderFirstWeight AspisRows40.FinalStarts.decFinal AspisCharge40.charge40 T
      (eval H (AspisR33.HitMass.verifier D (AspisRR.RoundKS14.decision separatedNode) input)).1 ≤
      AspisRowStarts40.verifierCharge40 :=
  pass_weight separatedNode separated_nodeC D input H T

#print axioms pass_weight
#print axioms nodeC_pass_weight
end AspisRR.RoundKS15
end
