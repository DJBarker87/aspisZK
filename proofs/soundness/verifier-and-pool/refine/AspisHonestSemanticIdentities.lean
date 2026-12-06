import AspisHonestCommittedWords
import AspisHonestSumcheckChecks

/-! Milestone seven's local construction join. Production families are proved
on the M31 trace; semantic sumcheck checks and the exact committed-word encoding
use its existing Wide embedding. Authentication, stored-proof and transcript
realization are not conclusions of this construction. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestSemanticIdentities
open R0P AspisR1 AspisWideTower AspisWide.InitialEncoder
open SemanticCoefficientCodec
attribute [local instance] Classical.propDecidable

theorem honest_semantic_identities (d : HonestSpend.Data) (pi : Fin 1024 ≃ Fin 1024)
    (lam : WideExact) (zc : Fin 10 → WideExact) (alpha : Fin 10 → LowWide)
    (root : AspisV8R19.SourceDuplexStep.State) :
    ProductionHolds (HonestSpend.statement d) 0 0 (HonestDigestPlacement.trace d) ∧
    CopyLinkBalance (HonestSpend.statement d) (HonestDigestPlacement.trace d) ∧
    ((∑ b : Fin 1024, HonestDigestPlacement.trace d 26 b) = 0 ∧
      (∑ b ∈ copyInactiveRows, HonestDigestPlacement.trace d 26 b) = 0) ∧
    (HonestCommittedWords.word d pi = fun c => exactInitialEncoder
      (fun r => ExactBaseProjection.embed (HonestCommittedWords.coeffs d pi c r))) ∧
    Mask.sumcheckChecksZ (Mask.maskClaimsR0 HonestSelectedSerialized.B)
      (HonestPlacedSerialization.pub d) HonestSelectedSerialized.B
      (HonestSelectedSemantic.pre lam 0 zc) 0
      (Mask.maskTotal (Mask.maskClaimsR0 HonestSelectedSerialized.B) pi
        (HonestSelectedSerialized.trace (HonestPlacedSerialization.cells d)))
      (fun i => (alpha i).val)
      (fun i => polynomial (SemanticPayloadView.coeffAt
        (HonestPlacedSerialization.payloads d pi lam 0 zc alpha root) i))
      (SemSource.honestClaims (HonestSelectedSerialized.trace (HonestPlacedSerialization.cells d))
        (fun i => (alpha i).val))
      (Mask.honestExtra pi (HonestSelectedSerialized.trace (HonestPlacedSerialization.cells d))
        (fun i => (alpha i).val)) :=
  ⟨HonestPlacedClosure.production d 0, HonestPlacedRegistry.balance d,
    HonestPlacedClosure.helper_sums d, HonestCommittedWords.word_encoded d pi,
    HonestSumcheckChecks.placed_checks d pi lam 0 zc alpha root⟩

/-- Intended transcript answers only. A total oracle at the actual addresses
is still required; these challenge data are not an oracle consistency proof. -/
theorem selected_values (lam : WideExact) (zc : Fin 10 → WideExact) (alpha : Fin 10 → LowWide) :
    HonestSelectedSerialized.challenges lam 0 zc alpha 1 = 0 ∧
    HonestSelectedSerialized.challenges lam 0 zc alpha 2 = 0 ∧
    HonestSelectedSerialized.challenges lam 0 zc alpha 13 = 0 ∧
    HonestSelectedSerialized.challenges lam 0 zc alpha 14 = 0 := by
  simp [HonestSelectedSerialized.challenges]

#print axioms honest_semantic_identities
#print axioms selected_values
end AspisRefine.HonestSemanticIdentities
