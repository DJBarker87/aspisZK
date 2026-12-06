import AspisHonestRestoredFoldChecks
import AspisHonestRestoredFunctionals
import AspisHonestRestoredBoundaries

/-! Pairing and final sumcheck equations for the actual byte-selected matching
data. Functional agreement is proved from the reached zero semantic values. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.HonestRestoredFinalChecks
open AspisR1 AspisWideTower AspisV8R19.SourceDuplexStep
open AspisPool.AlgorithmicCircleDecoderV7
open HonestOpeningClaims HonestOpeningFolds HonestRestoredFoldChecks
open HonestRestoredFunctionals
attribute [local instance] Classical.propDecidable

/-- Symbolic payload-level theorem: words do not occur in the pairing
predicate. Both functional identities are local observations, not checks. -/
theorem pairing_of_functionals (coeffs : Coeffs) (rows : Rows)
    (g k a0 a1 : WideExact) (rt : State)
    (W : Fin 29 → InitialWord WideExact) (V' : FinalWord WideExact)
    (F' : Fin 6 → ConcreteBinding.Functional WideExact) (F0' : ConcreteBinding.Functional WideExact)
    (hF : F' = F rows) (hF0 : F0' = F0 rows) :
    MatchingSupport.AcceptedPairing (SelectedOpeningData.data (payloads coeffs rows g k a0 a1 rt)
      W V' F' F0' g k a0 a1) := by
  subst F'
  subst F0'
  exact (SelectedOpeningPairing.acceptedPairing_iff_coefficientChecks _ W V' _ _ _ _ _ _).2
    (coefficient_checks coeffs rows g k a0 a1 rt)

variable (d : HonestSpend.Data) (root r0 : State) (p : SemanticPrefixCodec.Full)
    (s : Nat → Nat → State) (n0 n1 : Fin (32*296) → Fin 256) (n2 : Fin (32*254) → Fin 256)
    (pairs : Fin 6 → HonestCertificate.Pair)

abbrev actual := data d zeroCS root r0 p s n0 n1 n2 pairs

theorem pairing : MatchingSupport.AcceptedPairing (actual d root r0 p s n0 n1 n2 pairs) := by
  apply pairing_of_functionals (m d) (HonestOpeningRows.rows zeroCS 0 0) gamma 0 0 0 root
  · exact (view_functionals (selected d zeroCS root r0 p s n0 n1 n2 pairs) p).1
  · exact (view_functionals (selected d zeroCS root r0 p s n0 n1 n2 pairs) p).2

theorem final_check (rho lam : AspisV8R15.ExactTowerBase.QM31Exact)
    (ch : Fin 6 → AspisV8R15.ExactTowerBase.QM31Exact) :
    AspisAcceptance.FinalCheck LiteralOpeningView.eK
      (HonestOpeningFinalChecks.rounds6 LiteralOpeningView.eK ch
        (actual d root r0 p s n0 n1 n2 pairs) HonestMergedOrder.queries rho lam)
      ((actual d root r0 p s n0 n1 n2 pairs).p1.eval (actual d root r0 p s n0 n1 n2 pairs).alpha1)
      (AspisFuture.StageD.rhs2Of LiteralOpeningView.eK rho
        (QueryResidualBridge.values (actual d root r0 p s n0 n1 n2 pairs) HonestMergedOrder.queries))
      lam rho (actual d root r0 p s n0 n1 n2 pairs) HonestMergedOrder.queries :=
  HonestOpeningFinalChecks.actual_claims_final _ _ _ _ _ _
    (pairing d root r0 p s n0 n1 n2 pairs)
    (match_second d zeroCS root r0 p s n0 n1 n2 pairs)

#print axioms pairing_of_functionals
#print axioms pairing
#print axioms final_check
end AspisRefine.HonestRestoredFinalChecks
