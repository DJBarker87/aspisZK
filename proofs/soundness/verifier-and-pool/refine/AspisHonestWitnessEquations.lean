import AspisHonestAcceptedWitnessData
import AspisHonestDecisionAssembly

/-! All terminal arithmetic equations on the fixed stored witness. These
are derived from placed data and selected-map readback, with no check premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.HonestWitnessEquations
open AspisR1 AspisV8R19.SourceDuplexStep
open OraclePortStoredDecisionDraftC4
open HonestAcceptedWitnessData HonestRestoredFunctionals
attribute [local instance] Classical.propDecidable
attribute [local irreducible] HonestFrozenRoots.roots

variable (d : HonestSpend.Data)
    (n0 n1 : Fin (32*296) → Fin 256) (n2 : Fin (32*254) → Fin 256)

theorem boundaries : AspisOneTx.Boundaries (data d n0 n1 n2) := by
  unfold data
  rw [opening_eq]
  exact HonestRestoredBoundaries.restored d zeroCS (roots d 2) (roots d 0) (semantic d)
    (c1 d) (c2 d) (folded d) salts n0 n1 n2 (HonestFinalPairs.pairs d) HonestMergedOrder.queries

theorem first_batch (rho : AspisV8R15.ExactTowerBase.QM31Exact) :
    AspisAcceptance.FirstBatch LiteralOpeningView.eK rho (data d n0 n1 n2) HonestMergedOrder.queries := by
  unfold data
  rw [opening_eq]
  exact HonestRestoredFoldChecks.first_batch d zeroCS (roots d 2) (roots d 0) (semantic d)
    salts n0 n1 n2 (HonestFinalPairs.pairs d) rho

theorem final_check : AspisAcceptance.FinalCheck LiteralOpeningView.eK (HonestFinalPairs.rounds d)
    ((data d n0 n1 n2).p1.eval (data d n0 n1 n2).alpha1)
    (AspisFuture.StageD.rhs2Of LiteralOpeningView.eK 0
      (QueryResidualBridge.values (data d n0 n1 n2) HonestMergedOrder.queries))
    0 0 (data d n0 n1 n2) HonestMergedOrder.queries := by
  unfold data
  rw [opening_eq]
  have h := HonestRestoredFinalChecks.final_check d (roots d 2) (roots d 0) (semantic d)
    salts n0 n1 n2 (HonestFinalPairs.pairs d) 0 0 (fun _ => 0)
  rw [HonestFinalPairs.rounds_agree] at h
  exact h

theorem semantic (D : LiteralByteProtocol.Decoder) (decoded : R0P.Public SemanticPublicWire.M31) :
    R3SemanticRemainingJoins.EquationEndpoint decoded
      ((typedRows (stored d n0 n1 n2) HonestMergedOrder.queries
        (LiteralTranscript.erasePrefix (run D d n0 n1 n2))).take 33) (data d n0 n1 n2) := by
  rw [HonestDecisionAssembly.typed_take]
  change R3SemanticRemainingJoins.EquationEndpoint decoded
    (HonestRestoredMatching.rows D (AspisRows40.Protocol.protocol D).extract (roots d 0)
      (HonestPublic.protocolPublic d) (HonestAcceptedWitnessData.semantic d) (opening d)
      (c1 d) (c2 d) (folded d) salts n0 n1 n2 (HonestFinalPairs.pairs d) HonestMergedOrder.queries
      (HonestRestoredFoldChecks.w1 d) (HonestRestoredFoldChecks.w2 d) (HonestRestoredFoldChecks.wV d)) _
  unfold data
  rw [semantic_eq,opening_eq]
  exact HonestSemanticEquations.restored D (AspisRows40.Protocol.protocol D).extract d
    (roots d 2) (roots d 1) (roots d 0) (HonestPublic.protocolPublic d)
    (c1 d) (c2 d) (folded d) salts n0 n1 n2 (HonestFinalPairs.pairs d) HonestMergedOrder.queries
    (HonestRestoredFoldChecks.w1 d) (HonestRestoredFoldChecks.w2 d) (HonestRestoredFoldChecks.wV d) decoded

#print axioms boundaries
#print axioms first_batch
#print axioms final_check
#print axioms semantic
end AspisRefine.HonestWitnessEquations
