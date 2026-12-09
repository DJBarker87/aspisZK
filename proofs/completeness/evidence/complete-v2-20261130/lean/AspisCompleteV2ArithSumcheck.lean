import AspisAcceptanceAlgebra
import R1FunctionalWeights

/-! COMPLETENESS row 12, part 1 (30 November 2026): generic honest-side lemmas for the
arithmetic checks of the verifier decision `arithmeticSR33`. Status: target not yet established.

Kind of result: MATHEMATICAL MODEL THEOREMS over R1's `MatchingSupport.Data` and the
final-sumcheck model `AspisFuture.StageD`, generic in the fields `K`, `E` (no concrete tower is
normalised). They are the converses (completeness directions) of the soundness lemmas the
campaign uses:

* `finalClaim_honest`: the verifier's running claim after honest sumcheck rounds equals the
  product of the folded vectors, for EVERY challenge list, when the initial claim is the true
  sum. Converse of `AspisFuture.StageD.sumcheck_sound`; no bad-event premise.
* `finalCheck_complete`: `AspisAcceptance.FinalCheck` from honest rounds, the pairing claim and
  zero second-fold residuals, for every `rho` and `lam`.
* `firstBatch_complete`: `AspisAcceptance.FirstBatch` for every `rho` from zero first-fold
  residuals at the queried positions.
* `pairing_complete`: `MatchingSupport.AcceptedPairing` (final pairing value and both
  boundaries) when `p0`, `p1`, `f` are the honest round polynomials and folds of one vector
  `q0`, and the functional claims are true evaluations of `q0`.

Nothing here identifies the Rust prover, the compiler or the emitted client with these
constructions; those are the attachments listed in `AspisCompleteV2ArithCompose`. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace AspisRefine.CompleteV2.Arith
open scoped BigOperators
open AspisCircleGroupOrder
open AspisR1 AspisR1.MatchingSupport
open AspisFuture.StageD
open AspisAcceptance
open Finset Polynomial

variable {K E : Type} [Field K] [Fintype K]
  [Field E] [Fintype E] [DecidableEq E] [Algebra (ZMod P) E]

/-! ### Final sumcheck: completeness -/

/-- The rounds are the honest prover's: round `b` sends the constant and quadratic coefficient
of the true round polynomial of the vectors folded at the earlier challenges. The challenge in
each round is unconstrained. -/
def HonestRounds (iota : K →+* E) : List (K × E × E) → (ℕ → E) → (ℕ → E) → Prop
  | [], _, _ => True
  | x :: xs, f, u =>
      x.2.1 = (roundPoly (2 ^ xs.length) f u).eval 0 ∧
      x.2.2 = (roundPoly (2 ^ xs.length) f u).coeff 2 ∧
      HonestRounds iota xs (fold (iota x.1) f) (fold (iota x.1) u)

theorem eval_of_natDegree_le_two (g : E[X]) (hg : g.natDegree ≤ 2) (x : E) :
    g.eval x = g.coeff 0 + g.coeff 1 * x + g.coeff 2 * x ^ 2 := by
  rw [Polynomial.eval_eq_sum_range' (n := 3) (by omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  ring

/-- With the honest coefficients and a true running claim, the verifier's reconstructed
polynomial is the true round polynomial at every point. -/
theorem proverPoly_honest (g : E[X]) (hg : g.natDegree ≤ 2) (cl : E)
    (hcl : cl = g.eval 0 + g.eval 1) (x : E) :
    (proverPoly cl (g.eval 0) (g.coeff 2)).eval x = g.eval x := by
  rw [proverPoly_eval, eval_of_natDegree_le_two g hg x, hcl,
    eval_of_natDegree_le_two g hg 0, eval_of_natDegree_le_two g hg 1]
  ring

/-- Sumcheck completeness as the verifier runs it, for every challenge list. -/
theorem finalClaim_honest (iota : K →+* E) :
    ∀ (rounds : List (K × E × E)) (f u : ℕ → E) (cl : E),
      HonestRounds iota rounds f u →
      cl = ∑ j ∈ range (2 ^ rounds.length), f j * u j →
      finalClaim iota rounds cl =
        foldAll iota (rounds.map Prod.fst) f 0 * foldAll iota (rounds.map Prod.fst) u 0
  | [], f, u, cl, _, hcl => by
    simp [finalClaim, foldAll, hcl]
  | x :: xs, f, u, cl, hh, hcl => by
    obtain ⟨h0, h2, hr⟩ := hh
    have hsum : cl = (roundPoly (2 ^ xs.length) f u).eval 0 +
        (roundPoly (2 ^ xs.length) f u).eval 1 := by
      rw [roundPoly_sum, hcl, List.length_cons, pow_succ']
    simp only [finalClaim, List.map_cons, foldAll]
    apply finalClaim_honest iota xs _ _ _ hr
    rw [nextClaim, h0, h2, proverPoly_honest _ (roundPoly_natDegree_le _ f u) cl hsum,
      roundPoly_eval]

variable [Algebra (ZMod P) K]

/-- The relation-side initial claim `S_W = <f, W>` and the query side `S_w = rhs2`. -/
theorem query_sum_of_residuals (iota : K →+* E) (d : Data E) (q : Fin 22 → Fin 262144) (rho : K)
    (hres : ∀ k, QueryResidualBridge.residuals d q k = 0) :
    ∑ j ∈ range 64, natVec d.f j * qweight iota rho (basisE iota q) j =
      rhs2Of iota rho (QueryResidualBridge.values d q) := by
  have h := query_identity iota rho 64 (natVec d.f) (basisE iota q) (QueryResidualBridge.values d q)
  rw [secondResidual_eq_neg iota d q 64 rfl] at h
  simp only [hres, neg_zero, mul_zero, Finset.sum_const_zero] at h
  exact sub_eq_zero.mp h

/-- `FinalCheck` holds for every `rho` and `lam` once the rounds are honest, row 33 carries the
pairing value `p1(alpha1)` and `rhs2Of`, the pairing value is the relation sum, and every
second-fold residual vanishes. -/
theorem finalCheck_complete (iota : K →+* E) (d : Data E) (q : Fin 22 → Fin 262144)
    (rho lam : K) (rounds : List (K × E × E)) (h6 : rounds.length = 6)
    (hpair : d.p1.eval d.alpha1 = RoundPairing.dot d.f (relW d))
    (hres : ∀ k, QueryResidualBridge.residuals d q k = 0)
    (hrounds : HonestRounds iota rounds (natVec d.f) (uvecg iota d q rho lam)) :
    FinalCheck iota rounds (d.p1.eval d.alpha1)
      (rhs2Of iota rho (QueryResidualBridge.values d q)) lam rho d q := by
  unfold FinalCheck
  rw [finalClaim_honest iota rounds _ _ _ hrounds]
  · unfold uvecg
    rw [foldAll_add_mul]
  · rw [h6, claim0, ← query_sum_of_residuals iota d q rho hres, hpair,
      ← relation_sum 64 rfl d]
    unfold uvecg
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr (by norm_num)
    intro j _
    ring

/-- `FirstBatch` for every batching challenge from the first-fold equation at the queries. -/
theorem firstBatch_complete (iota : K →+* E) (rho : K) (d : Data E) (q : Fin 22 → Fin 262144)
    (hm : ∀ k, match0 d (q k)) : FirstBatch iota rho d q := by
  unfold FirstBatch
  apply Finset.sum_eq_zero
  intro k _
  have hz : AspisPairResidual.firstResiduals d q k = 0 := sub_eq_zero.mpr (hm k)
  rw [hz, mul_zero]

/-- Zero second-fold residuals from the second-fold equation at the queries. -/
theorem residuals_zero (d : Data E) (q : Fin 22 → Fin 262144) (hm : ∀ k, match1 d (q k)) :
    ∀ k, QueryResidualBridge.residuals d q k = 0 := fun k => sub_eq_zero.mpr (hm k)

/-! ### Two-round pairing: completeness -/

/-- The honest pairing data: `p0`, `p1` are the round polynomials of one vector `q0` against
the functional weights, `f` is its double fold, and the claims are true evaluations of `q0`.
Then the pairing value and both boundaries hold, for every `alpha0`, `alpha1`. -/
theorem pairing_complete (d : Data E) (q0 : Fin 1024 → E)
    (hp0 : d.p0 = RoundPairing.roundPolynomial (n := 256) q0
      (FunctionalWeights.weights d.F d.F0 d.kappa))
    (hp1 : d.p1 = RoundPairing.roundPolynomial (n := 64)
      (RoundPairing.primalFold (n := 256) d.alpha0 q0)
      (RoundPairing.dualFold (n := 256) d.alpha0 (FunctionalWeights.weights d.F d.F0 d.kappa)))
    (hf : d.f = RoundPairing.primalFold (n := 64) d.alpha1
      (RoundPairing.primalFold (n := 256) d.alpha0 q0))
    (hc0 : d.c0 = d.F0 q0)
    (hY : ∀ j : Fin 6, ∑ l : Fin 29, d.gamma ^ l.val * d.Y j l = d.F j q0) :
    AcceptedPairing d := by
  refine ⟨?_, ?_, ?_⟩
  · rw [hp1, RoundPairing.round_eval, hf]
  · rw [TwoRoundComparison.boundary, hp1, RoundPairing.round_boundary, hp0,
      RoundPairing.round_eval]
  · rw [TwoRoundComparison.boundary, hp0, RoundPairing.round_boundary,
      FunctionalWeights.dot_weights, JointFunctionalBinding.claimedValue, hc0]
    simp only [hY]

/-- Same with the two claim hypotheses replaced by their combination: the claimed value is the
true weighted pairing of `q0` (implied by `hc0` and `hY`, `FunctionalWeights.dot_weights`). -/
theorem pairing_complete_claim (d : Data E) (q0 : Fin 1024 → E)
    (hp0 : d.p0 = RoundPairing.roundPolynomial (n := 256) q0
      (FunctionalWeights.weights d.F d.F0 d.kappa))
    (hp1 : d.p1 = RoundPairing.roundPolynomial (n := 64)
      (RoundPairing.primalFold (n := 256) d.alpha0 q0)
      (RoundPairing.dualFold (n := 256) d.alpha0 (FunctionalWeights.weights d.F d.F0 d.kappa)))
    (hf : d.f = RoundPairing.primalFold (n := 64) d.alpha1
      (RoundPairing.primalFold (n := 256) d.alpha0 q0))
    (hclaim : JointFunctionalBinding.claimedValue d.Y d.c0 d.gamma d.kappa =
      RoundPairing.dot q0 (FunctionalWeights.weights d.F d.F0 d.kappa)) :
    AcceptedPairing d := by
  refine ⟨?_, ?_, ?_⟩
  · rw [hp1, RoundPairing.round_eval, hf]
  · rw [TwoRoundComparison.boundary, hp1, RoundPairing.round_boundary, hp0,
      RoundPairing.round_eval]
  · rw [TwoRoundComparison.boundary, hp0, RoundPairing.round_boundary, hclaim]

#print axioms pairing_complete_claim
#print axioms finalClaim_honest
#print axioms query_sum_of_residuals
#print axioms finalCheck_complete
#print axioms firstBatch_complete
#print axioms residuals_zero
#print axioms pairing_complete
end AspisRefine.CompleteV2.Arith
end
