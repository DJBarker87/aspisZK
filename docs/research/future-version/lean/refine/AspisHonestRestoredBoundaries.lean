import AspisHonestRestoredMatching
import AspisHonestOpeningConstruction
import AspisHonestBoundaryAssembly

/-! The two terminal boundary equations for restored matching data. Word and
functional agreement is unnecessary for these scalar equations and remains
necessary for the other terminal conjuncts. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.HonestRestoredBoundaries
open AspisR1 AspisWideTower AspisPool.AlgorithmicCircleDecoderV7
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open HonestOpeningClaims HonestOpeningFolds
attribute [local instance] Classical.propDecidable

/-- Scalar boundaries hold for the constructed coefficients under arbitrary
attached words and functionals; no boundary equation is a premise. -/
theorem boundaries (m : Coeffs) (r : Rows) (gamma kappa alpha0 alpha1 : WideExact)
    (root : State) (W : Fin 29 → InitialWord WideExact) (V : FinalWord WideExact)
    (F : Fin 6 → ConcreteBinding.Functional WideExact) (F0 : ConcreteBinding.Functional WideExact) :
    AspisOneTx.Boundaries (SelectedOpeningData.data
      (payloads m r gamma kappa alpha0 alpha1 root) W V F F0 gamma kappa alpha0 alpha1) := by
  have h := HonestBoundaryAssembly.of_pairing _
    (HonestOpeningMatches.pairing m r gamma kappa alpha0 alpha1 root)
  rw [HonestBoundaryAssembly.same_payload (payloads m r gamma kappa alpha0 alpha1 root)
    W (HonestOpeningMatches.W m) V (HonestOpeningFolds.V m gamma alpha0)
    F (HonestOpeningClaims.F r) F0 (HonestOpeningClaims.F0 r)]
  exact h

/-- Actual byte-restored matching data has both boundaries after the typed
opening values are instantiated jointly to the honest coefficient construction. -/
theorem restored (d : HonestSpend.Data) (cs : List SemanticCoefficientCodec.LowWide)
    (root r0 : State) (p : SemanticPrefixCodec.Full)
    (c1 : Nat → MixedLeafEncoding.C1) (c2 : Nat → MixedLeafEncoding.C2)
    (v : Nat → FoldedLeafCodec.Folded) (s : Nat → Nat → State)
    (n0 n1 : Fin (32*296) → Fin 256) (n2 : Fin (32*254) → Fin 256)
    (pairs : Fin 6 → HonestCertificate.Pair) (q : Fin 22 → Fin 262144) :
    AspisOneTx.Boundaries (HonestRestoredMatching.data r0 p
      (HonestOpeningConstruction.data d cs 0 0 (R0C.ModuloField.gamma 0) 0 0 0 root)
      c1 c2 v s n0 n1 n2 pairs q) := by
  exact boundaries (HonestOpeningConstruction.coeffs d) (HonestOpeningRows.rows cs 0 0)
    (R0C.ModuloField.gamma 0) 0 0 0 root _ _ _ _

#print axioms boundaries
#print axioms restored
end AspisRefine.HonestRestoredBoundaries
