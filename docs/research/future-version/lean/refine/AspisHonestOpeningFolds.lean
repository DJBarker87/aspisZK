import AspisHonestOpeningClaims
import R1SelectedOpeningPairing
import Wide.EncoderLinearity
import R1LiteralTranscript
import R1FirstFold
import R1FoldCoefficientBridge

/-! Honest ordered OCA coefficient folds and opening polynomial payloads.
All equations follow from symbolic round algebra; no check is an input. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestOpeningFolds
open AspisR1 AspisWideTower Polynomial
open AspisPool.AlgorithmicCircleDecoderV7 AspisWide.InitialEncoder AspisWide.FinalEncoder
open HonestOpeningClaims
open scoped BigOperators
attribute [local instance] Classical.propDecidable
attribute [local irreducible] RoundPairing.roundPolynomial RoundPairing.quarter
  RoundPairing.dot RoundPairing.primalFold RoundPairing.dualFold

def coefficients (p : WideExact[X]) : Fin 7 → WideExact := fun i => p.coeff i.val

theorem coefficients_boundary (p : WideExact[X]) :
    coefficients p 0 + coefficients p 4 = p.coeff 0 + p.coeff 4 := rfl

theorem polynomial_read (p : WideExact[X]) (hp : p.natDegree ≤ 6) :
    OpeningPolynomialView.polynomial (coefficients p) = p := by
  unfold OpeningPolynomialView.polynomial coefficients
  rw [Fin.sum_univ_eq_sum_range (fun j : Nat => C (p.coeff j) * X ^ j)]
  exact (p.as_sum_range_C_mul_X_pow' (by omega : p.natDegree < 7)).symm

def weights (r : Rows) (kappa : WideExact) : Fin 1024 → WideExact := FunctionalWeights.weights (F r) (F0 r) kappa

def first (m : Coeffs) (r : Rows) (gamma kappa : WideExact) : OpeningRecordCodec.Payload .first :=
  coefficients (RoundPairing.roundPolynomial (n := 256) (batch m gamma) (weights r kappa))

def q1 (m : Coeffs) (gamma alpha0 : WideExact) : Fin 256 → WideExact :=
  RoundPairing.primalFold (n := 256) alpha0 (batch m gamma)

def w1 (r : Rows) (kappa alpha0 : WideExact) : Fin 256 → WideExact :=
  RoundPairing.dualFold (n := 256) alpha0 (weights r kappa)

def second (m : Coeffs) (r : Rows) (gamma kappa alpha0 : WideExact)
    (root : AspisV8R19.SourceDuplexStep.State) : OpeningRecordCodec.Payload .second :=
  (root, coefficients (RoundPairing.roundPolynomial (n := 64) (q1 m gamma alpha0) (w1 r kappa alpha0)))

def final (m : Coeffs) (gamma alpha0 alpha1 : WideExact) : OpeningRecordCodec.Payload .final :=
  RoundPairing.primalFold (n := 64) alpha1 (q1 m gamma alpha0)

def V (m : Coeffs) (gamma alpha0 : WideExact) : LiteralTranscript.VWord :=
  exactFinalEncoder (q1 m gamma alpha0)

def payloads (m : Coeffs) (r : Rows) (gamma kappa alpha0 alpha1 : WideExact)
    (root : AspisV8R19.SourceDuplexStep.State) : SelectedOpeningData.Payloads :=
  ⟨row25 m r, row26 m r, row27 m r, row28 m r gamma,
    first m r gamma kappa, second m r gamma kappa alpha0 root, final m gamma alpha0 alpha1⟩

theorem first_read (m : Coeffs) (r : Rows) (gamma kappa : WideExact) :
    OpeningPolynomialView.firstPolynomial (first m r gamma kappa) =
      RoundPairing.roundPolynomial (n := 256) (batch m gamma) (weights r kappa) :=
  polynomial_read _ (RoundPairing.round_degree (n := 256) _ _)

theorem second_read (m : Coeffs) (r : Rows) (gamma kappa alpha0 : WideExact)
    (root : AspisV8R19.SourceDuplexStep.State) :
    OpeningPolynomialView.secondPolynomial (second m r gamma kappa alpha0 root) =
      RoundPairing.roundPolynomial (n := 64) (q1 m gamma alpha0) (w1 r kappa alpha0) :=
  polynomial_read _ (RoundPairing.round_degree (n := 64) _ _)

theorem two_round_identities {K : Type} [Field K]
    (q w : Fin 1024 → K) (alpha0 alpha1 : K) :
    (RoundPairing.roundPolynomial (n := 64) (RoundPairing.primalFold (n := 256) alpha0 q)
      (RoundPairing.dualFold (n := 256) alpha0 w)).eval alpha1 =
      RoundPairing.dot (RoundPairing.primalFold (n := 64) alpha1 (RoundPairing.primalFold (n := 256) alpha0 q))
        (RoundPairing.dualFold (n := 64) alpha1 (RoundPairing.dualFold (n := 256) alpha0 w)) ∧
    ((RoundPairing.roundPolynomial (n := 64) (RoundPairing.primalFold (n := 256) alpha0 q)
      (RoundPairing.dualFold (n := 256) alpha0 w)).coeff 0 +
      (RoundPairing.roundPolynomial (n := 64) (RoundPairing.primalFold (n := 256) alpha0 q)
      (RoundPairing.dualFold (n := 256) alpha0 w)).coeff 4 =
      RoundPairing.quarter * (RoundPairing.roundPolynomial (n := 256) q w).eval alpha0) ∧
    ((RoundPairing.roundPolynomial (n := 256) q w).coeff 0 + (RoundPairing.roundPolynomial (n := 256) q w).coeff 4 =
      RoundPairing.quarter * RoundPairing.dot q w) :=
  ⟨RoundPairing.round_eval (n := 64) _ _ _,
    (RoundPairing.round_boundary (n := 64) _ _).trans
      (congrArg (fun x : K => RoundPairing.quarter * x) (RoundPairing.round_eval (n := 256) alpha0 q w).symm),
    RoundPairing.round_boundary (n := 256) q w⟩

theorem coefficient_checks (m : Coeffs) (r : Rows) (gamma kappa alpha0 alpha1 : WideExact)
    (root : AspisV8R19.SourceDuplexStep.State) :
    SelectedOpeningPairing.coefficientChecks (payloads m r gamma kappa alpha0 alpha1 root)
      (F r) (F0 r) gamma kappa alpha0 alpha1 := by
  have h0 := first_read m r gamma kappa
  have h1 := second_read m r gamma kappa alpha0 root
  have he0 := (OpeningPolynomialView.polynomial_eval (n := 7)
    (first m r gamma kappa) alpha0).symm.trans
    (congrArg (fun p : WideExact[X] => p.eval alpha0) h0)
  have he1 := (OpeningPolynomialView.polynomial_eval (n := 7)
    (second m r gamma kappa alpha0 root).2 alpha1).symm.trans
    (congrArg (fun p : WideExact[X] => p.eval alpha1) h1)
  have ht := two_round_identities (batch m gamma) (weights r kappa) alpha0 alpha1
  unfold SelectedOpeningPairing.coefficientChecks
  dsimp only [payloads] at *
  dsimp only [q1, w1, weights] at he0 he1 ht
  refine ⟨he1.trans ht.1, ?_, ?_⟩
  · exact (coefficients_boundary
      (RoundPairing.roundPolynomial (n := 64) (q1 m gamma alpha0) (w1 r kappa alpha0))).trans
      (ht.2.1.trans (congrArg (fun x : WideExact => RoundPairing.quarter * x) he0.symm))
  · have hc := (SelectedOpeningClaims.parts_weighted_sum (row25 m r) (row26 m r)
      (row27 m r) (row28 m r gamma) gamma kappa).trans (claimed_dot m r gamma kappa)
    exact (coefficients_boundary
      (RoundPairing.roundPolynomial (n := 256) (batch m gamma) (weights r kappa))).trans
      (ht.2.2.trans (congrArg (fun x : WideExact => RoundPairing.quarter * x) hc.symm))

theorem first_fold (m : Coeffs) (gamma alpha0 : WideExact) :
    FirstFold.foldWord alpha0 (exactInitialEncoder (batch m gamma)) = V m gamma alpha0 := by
  exact (FirstFold.fold_encoded alpha0 (batch m gamma)).trans
    (congrArg exactFinalEncoder
      (FoldCoefficientBridge.coefficientFoldLayer_eq_primalFold (n := 256) alpha0 (batch m gamma)))

#print axioms coefficients_boundary
#print axioms polynomial_read
#print axioms first_read
#print axioms second_read
#print axioms two_round_identities
#print axioms coefficient_checks
#print axioms first_fold
end AspisRefine.HonestOpeningFolds
