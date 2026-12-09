import AspisCompleteV2ArithNonVacuous
import AspisCompleteV2ArithHelper

/-! COMPLETENESS row 12, part 7 (30 November 2026): non-vacuity at NONZERO challenges, payload
level. Status: target not yet established.

The constructed run of `AspisCompleteV2ArithNonVacuous` is fixed at the explicit constant oracle
`HonestCausalSchedule.H = oracle HonestQueryWords.block`, whose challenge rows are 0 (except
gamma = `R0C.ModuloField.gamma 0` and the query row; `HonestCausalSchedule.challenge`), and its
readback, alignment and row-33..39 lemmas are proved for that oracle only. So the transcript-level
attachments (`A_fields`, `A_read`, the rows of `A_final`, `A_semantic`) cannot be re-instantiated at
other challenges from the existing family without re-proving the causal run for another oracle.

The algebraic attachments, however, are generic in the challenges in the opening construction
(`HonestOpeningMatches.matching m r gamma kappa alpha0 alpha1 root`). `matching_any_challenges`
proves, for EVERY gamma, kappa, alpha0, alpha1, rho, lam, every six round challenges and every
query vector: the pairing, the `Q0Facts` (A_p0, A_p1, A_f, A_claim), A_match0, A_match1, honest
rounds, and hence FirstBatch and FinalCheck. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.CompleteV2.Arith
open AspisR1 AspisWideTower AspisV8R19.SourceDuplexStep
open AspisPool.AlgorithmicCircleDecoderV7
open HonestOpeningClaims HonestOpeningFolds
open AspisAcceptance (EW KQ natVec uvecg)

theorem matching_any_challenges (m : Coeffs) (r : Rows) (g k a0 a1 : WideExact) (root : State)
    (D : MatchingSupport.Data EW) (hD : D = HonestOpeningMatches.matching m r g k a0 a1 root)
    (q : Fin 22 → Fin 262144) (rho lam : KQ) (ch : Fin 6 → KQ) :
    MatchingSupport.AcceptedPairing D ∧ Q0Facts D (batch m g) ∧
    (∀ i, MatchingSupport.match0 D (q i)) ∧ (∀ i, MatchingSupport.match1 D (q i)) ∧
    HonestRounds LiteralOpeningView.eK
      (HonestOpeningFinalChecks.rounds6 LiteralOpeningView.eK ch D q rho lam)
      (natVec D.f) (uvecg LiteralOpeningView.eK D q rho lam) ∧
    AspisAcceptance.FirstBatch LiteralOpeningView.eK rho D q ∧
    AspisAcceptance.FinalCheck LiteralOpeningView.eK
      (HonestOpeningFinalChecks.rounds6 LiteralOpeningView.eK ch D q rho lam)
      (D.p1.eval D.alpha1)
      (AspisFuture.StageD.rhs2Of LiteralOpeningView.eK rho (QueryResidualBridge.values D q))
      lam rho D q := by
  subst hD
  have hpair := HonestOpeningMatches.pairing m r g k a0 a1 root
  have hm0 : ∀ i, MatchingSupport.match0 (HonestOpeningMatches.matching m r g k a0 a1 root) (q i) :=
    fun i => HonestOpeningMatches.match_first m r g k a0 a1 root (q i)
  have hm1 : ∀ i, MatchingSupport.match1 (HonestOpeningMatches.matching m r g k a0 a1 root) (q i) :=
    fun i => HonestOpeningMatches.match_second m r g k a0 a1 root (q i)
  have hr := rounds_honest LiteralOpeningView.eK (List.ofFn ch)
    (natVec (HonestOpeningMatches.matching m r g k a0 a1 root).f)
    (uvecg LiteralOpeningView.eK (HonestOpeningMatches.matching m r g k a0 a1 root) q rho lam)
  exact ⟨hpair,
    q0_payload _ m r g k a0 a1 root _ _ _ _ rfl rfl rfl,
    hm0, hm1, hr,
    firstBatch_complete LiteralOpeningView.eK rho _ q hm0,
    finalCheck_complete LiteralOpeningView.eK _ q rho lam _
      (HonestOpeningFinalChecks.rounds6_length ..) hpair.1 (residuals_zero _ q hm1) hr⟩

#print axioms matching_any_challenges

/-- The `hzero` premise of `inactive_H1_zero`: source row 0 is copy-inactive (one table bit;
`rowOf` of the zero vector is row 0). -/
theorem zero_row_inactive : ¬ R0P.CopyActiveRow (R0P.rowOf zeroRow) := by
  decide

#print axioms zero_row_inactive
end AspisRefine.CompleteV2.Arith
end
