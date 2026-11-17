import AspisHonestOpeningMatches
import AspisHonestFinalSumcheck
import AspisAcceptanceAlgebra

/-! Forward first-batch and six-round final equations for the constructed
opening values. Generic transport helpers expose their algebraic premises;
the final constructor discharges them using the honest folds and pairing.
No check, acceptance, noncollision, runtime or sampling premise is supplied. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestOpeningFinalChecks
open AspisR1 AspisAcceptance AspisFuture.StageD
open AspisCircleGroupOrder
open scoped BigOperators
variable {K E : Type} [Field K] [Fintype K] [Field E] [Fintype E]
  [DecidableEq E] [Algebra (ZMod P) E]
attribute [local instance] Classical.propDecidable

omit [Fintype K] in
theorem first_batch_of_matching (iota : K →+* E) (rho : K)
    (d : MatchingSupport.Data E) (q : Fin 22 → Fin 262144)
    (hm : ∀ i, MatchingSupport.match0 d (q i)) : FirstBatch iota rho d q := by
  unfold FirstBatch
  apply Finset.sum_eq_zero
  intro i _
  rw [(AspisPairResidual.firstResidual_eq_zero_iff d q i).mpr (hm i), mul_zero]

variable [Algebra (ZMod P) K]

theorem query_claim_of_matching (iota : K →+* E) (rho : K)
    (d : MatchingSupport.Data E) (q : Fin 22 → Fin 262144)
    (hm : ∀ i, MatchingSupport.match1 d (q i)) :
    Swg iota d q rho = rhs2Of iota rho (QueryResidualBridge.values d q) := by
  have hr (i : Fin 22) : QueryResidualBridge.residuals d q i = 0 := sub_eq_zero.mpr (hm i)
  have h := query_identity iota rho 64 (natVec d.f) (basisE iota q) (QueryResidualBridge.values d q)
  rw [secondResidual_eq_neg iota d q 64 rfl] at h
  simp only [hr, neg_zero, mul_zero, Finset.sum_const_zero] at h
  exact sub_eq_zero.mp h

omit [Fintype K] in
theorem initial_sum (iota : K →+* E) (d : MatchingSupport.Data E)
    (q : Fin 22 → Fin 262144) (rho lam : K) :
    (∑ j ∈ Finset.range 64, natVec d.f j * uvecg iota d q rho lam j) =
      claim0 iota (SWg d) (Swg iota d q rho) lam := by
  unfold uvecg SWg Swg claim0
  simp only [mul_add, Finset.sum_add_distrib]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

def rounds6 (iota : K →+* E) (ch : Fin 6 → K) (d : MatchingSupport.Data E)
    (q : Fin 22 → Fin 262144) (rho lam : K) : List (K × E × E) :=
  HonestFinalSumcheck.rounds iota (List.ofFn ch) (natVec d.f) (uvecg iota d q rho lam)

omit [Fintype K] in
theorem rounds6_length (iota : K →+* E) (ch : Fin 6 → K) (d : MatchingSupport.Data E)
    (q : Fin 22 → Fin 262144) (rho lam : K) :
    (rounds6 iota ch d q rho lam).length = 6 := by
  rw [rounds6, HonestFinalSumcheck.rounds_length, List.length_ofFn]

theorem true_sums_final (iota : K →+* E) (ch : Fin 6 → K) (d : MatchingSupport.Data E)
    (q : Fin 22 → Fin 262144) (rho lam : K) :
    FinalCheck iota (rounds6 iota ch d q rho lam) (SWg d) (Swg iota d q rho) lam rho d q := by
  have h := HonestFinalSumcheck.honest_final iota (List.ofFn ch) (natVec d.f) (uvecg iota d q rho lam)
  rw [List.length_ofFn, show 2^6 = 64 from rfl, initial_sum] at h
  unfold FinalCheck rounds6
  rw [HonestFinalSumcheck.challenges_read]
  exact h.trans (congrArg (fun x => foldAll iota (List.ofFn ch) (natVec d.f) 0 * x)
    (foldAll_add_mul iota (List.ofFn ch) (natVec (relW d))
      (qweight iota rho (basisE iota q)) (iota lam) 0))

theorem actual_claims_final (iota : K →+* E) (ch : Fin 6 → K) (d : MatchingSupport.Data E)
    (q : Fin 22 → Fin 262144) (rho lam : K)
    (hp : MatchingSupport.AcceptedPairing d) (hm : ∀ i, MatchingSupport.match1 d (q i)) :
    FinalCheck iota (rounds6 iota ch d q rho lam) (d.p1.eval d.alpha1)
      (rhs2Of iota rho (QueryResidualBridge.values d q)) lam rho d q := by
  have hrel : SWg d = d.p1.eval d.alpha1 := (relation_sum 64 rfl d).trans hp.1.symm
  have h := true_sums_final iota ch d q rho lam
  rw [hrel, query_claim_of_matching iota rho d q hm] at h
  exact h

open AspisWideTower AspisV8R15.ExactTowerBase HonestOpeningClaims HonestOpeningFolds

theorem constructed_checks (m : Coeffs) (r : Rows) (gamma kappa alpha0 alpha1 : WideExact)
    (root : AspisV8R19.SourceDuplexStep.State) (q : Fin 22 → Fin 262144)
    (rho lam : QM31Exact) (ch : Fin 6 → QM31Exact) :
    let d := HonestOpeningMatches.matching m r gamma kappa alpha0 alpha1 root
    FirstBatch (algebraMap QM31Exact WideExact) rho d q ∧
    (rounds6 (algebraMap QM31Exact WideExact) ch d q rho lam).length = 6 ∧
    FinalCheck (algebraMap QM31Exact WideExact)
      (rounds6 (algebraMap QM31Exact WideExact) ch d q rho lam)
      (d.p1.eval d.alpha1)
      (rhs2Of (algebraMap QM31Exact WideExact) rho (QueryResidualBridge.values d q)) lam rho d q :=
  ⟨first_batch_of_matching _ _ _ _ (fun i => HonestOpeningMatches.match_first m r gamma kappa alpha0 alpha1 root (q i)),
    rounds6_length _ _ _ _ _ _,
    actual_claims_final _ _ _ _ _ _ (HonestOpeningMatches.pairing m r gamma kappa alpha0 alpha1 root)
      (fun i => HonestOpeningMatches.match_second m r gamma kappa alpha0 alpha1 root (q i))⟩

#print axioms first_batch_of_matching
#print axioms query_claim_of_matching
#print axioms initial_sum
#print axioms rounds6_length
#print axioms true_sums_final
#print axioms actual_claims_final
#print axioms constructed_checks
end AspisRefine.HonestOpeningFinalChecks
