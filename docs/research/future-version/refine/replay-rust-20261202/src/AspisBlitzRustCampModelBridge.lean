import AspisRRKSC5Final
import AspisDigTransport
import BinGrammar

/-! The historical `oldNode` name does not imply an old grammar at this pin.
This closes the model-decision identification only, not Rust campaign transport. -/
set_option autoImplicit false
noncomputable section
namespace AspisBlitzRustCamp
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
open AspisR1 OraclePortStoredExperimentC4
open AspisRR.RoundKS14

theorem separatedNode_eq_oldNode : separatedNode = oldNode := by
  funext c
  simp only [oldNode, separatedNode, BinGrammar.nodeInput_slices,
    AspisRR.RoundKS9.nodeC, bytes, List.singleton_append, List.cons_append,
    List.nil_append, List.append_assoc]

theorem separatedDecision_eq_transportDecision :
    decision separatedNode = AspisR33.dV_aspisR33 := by
  rw [separatedNode_eq_oldNode, decision_old]

theorem model_acceptance_is_campaign_verdict
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (input : Input) :
    AspisRefine.Transport.ModelAccepts D H input ↔
      (eval H (AspisR33.HitMass.verifier D (decision separatedNode) input)).2 = true := by
  rw [separatedDecision_eq_transportDecision]
  rfl

#check separatedNode_eq_oldNode
#print axioms separatedNode_eq_oldNode
#check separatedDecision_eq_transportDecision
#print axioms separatedDecision_eq_transportDecision
#check model_acceptance_is_campaign_verdict
#print axioms model_acceptance_is_campaign_verdict
end AspisBlitzRustCamp
