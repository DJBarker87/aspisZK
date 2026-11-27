import AspisHonestSemanticEquations
import AspisHonestFrozenRoots

/-! Replacing computed commitment bytes preserves the constructed arithmetic
payloads. Proofs inspect symbolic constructors, never field recurrences. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestWitnessPayloads
open AspisR1 AspisWideTower AspisV8R19.SourceDuplexStep
open HonestPolynomialCodec
attribute [local instance] Classical.propDecidable

theorem set_serialized (G : (Fin 10 → WideExact) → WideExact)
    (hd : R0P.Sumcheck.IndDeg 27 10 G)
    (closed : ∀ v, (∀ i, v i ∈ lowField) → G v ∈ lowField)
    (alpha : Fin 10 → WideExact) (ha : ∀ i, alpha i ∈ lowField) (root root' : State) :
    HonestStoredRoots.setRoot (HonestSemanticSerialization.payloads G hd closed alpha ha root) root' =
      HonestSemanticSerialization.payloads G hd closed alpha ha root' := by
  funext i
  by_cases h : i.val = 2
  · simp only [HonestStoredRoots.setRoot,HonestSemanticSerialization.payloads,dif_pos h]
  · simp only [HonestStoredRoots.setRoot,HonestSemanticSerialization.payloads,dif_neg h]

theorem semantic_root (d : HonestSpend.Data) (root root' : State) :
    HonestStoredRoots.setRoot (HonestSemanticTerminal.payloads d root) root' =
      HonestSemanticTerminal.payloads d root' :=
  set_serialized ..

theorem folded_root (m : HonestOpeningClaims.Coeffs) (r : HonestOpeningClaims.Rows)
    (g k a0 a1 : WideExact) (root root' : State) :
    HonestStoredRoots.setFoldedRoot (HonestOpeningFolds.payloads m r g k a0 a1 root) root' =
      HonestOpeningFolds.payloads m r g k a0 a1 root' := rfl

#print axioms set_serialized
#print axioms semantic_root
#print axioms folded_root
end AspisRefine.HonestWitnessPayloads
