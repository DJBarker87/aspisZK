import AspisHonestOpeningFolds
import AspisHonestSecondFold
import Wide.EncoderLinearity

/-! Both ordered encoder-fold joins for the constructed opening data, at every
index. No matching set, bad-set exclusion, check or acceptance is assumed. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestOpeningMatches
open AspisR1 AspisPool.AlgorithmicCircleDecoderV7 AspisWide.InitialEncoder
open AspisWide.FinalEncoder AspisWide.Agreement
open AspisWideTower HonestOpeningClaims HonestOpeningFolds
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
  [Algebra (ZMod AspisCircleGroupOrder.P) K]

theorem batched_encoded (q : Fin 29 → InitialMessage K) (gamma : K) :
    TwoFoldExtraction.batchedWord (fun c => exactInitialEncoder (q c)) gamma =
      exactInitialEncoder (JointFunctionalBinding.batch gamma q) :=
  (exactInitialEncoder_messageCurve q gamma).symm

theorem second_matching (q : Fin 256 → K) (alpha : K) (i : Fin 65536) :
    AspisV5FriDegreeThreeCorrelatedAgreement.curveValue
      (SecondFoldRestoration.channels (exactFinalEncoder q)) alpha i =
      ConcreteProjection.secondEncoder (RoundPairing.primalFold (n := 64) alpha q) i :=
  (FoldCoefficientBridge.curveValue_eq_coefficientFoldValue
    (SecondFoldRestoration.channels (exactFinalEncoder q)) alpha i).trans
    (congrFun (HonestSecondFold.fold_encoded q alpha) i)

def W (m : Coeffs) : Fin 29 → InitialWord WideExact := fun c => exactInitialEncoder (tuple m c)

def matching (m : Coeffs) (r : Rows) (gamma kappa alpha0 alpha1 : WideExact)
    (root : AspisV8R19.SourceDuplexStep.State) : MatchingSupport.Data WideExact :=
  SelectedOpeningData.data (payloads m r gamma kappa alpha0 alpha1 root)
    (W m) (V m gamma alpha0) (F r) (F0 r) gamma kappa alpha0 alpha1

theorem match_first (m : Coeffs) (r : Rows) (gamma kappa alpha0 alpha1 : WideExact)
    (root : AspisV8R19.SourceDuplexStep.State) (i : Fin 262144) :
    MatchingSupport.match0 (matching m r gamma kappa alpha0 alpha1 root) i := by
  change FirstFold.foldWord alpha0 (TwoFoldExtraction.batchedWord (W m) gamma) i = V m gamma alpha0 i
  rw [show TwoFoldExtraction.batchedWord (W m) gamma = exactInitialEncoder (batch m gamma) from
    batched_encoded (tuple m) gamma]
  exact congrFun (first_fold m gamma alpha0) i

theorem match_second (m : Coeffs) (r : Rows) (gamma kappa alpha0 alpha1 : WideExact)
    (root : AspisV8R19.SourceDuplexStep.State) (i : Fin 262144) :
    MatchingSupport.match1 (matching m r gamma kappa alpha0 alpha1 root) i :=
  second_matching (q1 m gamma alpha0) alpha1 (AspisR1.parentIndex i)

theorem pairing (m : Coeffs) (r : Rows) (gamma kappa alpha0 alpha1 : WideExact)
    (root : AspisV8R19.SourceDuplexStep.State) :
    MatchingSupport.AcceptedPairing (matching m r gamma kappa alpha0 alpha1 root) :=
  (SelectedOpeningPairing.acceptedPairing_iff_coefficientChecks
    (payloads m r gamma kappa alpha0 alpha1 root) (W m) (V m gamma alpha0)
    (F r) (F0 r) gamma kappa alpha0 alpha1).2
      (coefficient_checks m r gamma kappa alpha0 alpha1 root)

#print axioms batched_encoded
#print axioms second_matching
#print axioms match_first
#print axioms match_second
#print axioms pairing
end AspisRefine.HonestOpeningMatches
