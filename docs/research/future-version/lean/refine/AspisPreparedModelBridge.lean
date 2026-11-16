import AspisPreparedModelData
import AspisRelationRound

namespace AspisRefine.Relation
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisWideTower
noncomputable section

/-- Two actual relation calls refine the existing Boundaries conjunction and the
polynomial-evaluation conjunct used in FinalPart. This does not assert the rest
of FinalPart, or acceptance of the verifier. Rho is separate: Data has no rho. -/
theorem matching_data_relation_rounds (base : ModelData)
    {H : Type} (D : aspis_core.digest.Digest32 H) (sem : r1_semantic.Verified H)
    (hsem : CanonSem sem) (v : verifier.View) (ys : Fin 29 → WideExact)
    (hlen : 928 ≤ v.y1.val.length)
    (hbytes : ∀ l : Fin 29, AspisR1.FoldedLeafCodec.decodeWide
      (codecModelBytes (fieldChunk v.y1 l.val)) = some (ys l))
    (hinactive : CanonE v.inactive) (s : PreparedSamples)
    (SamplerFact_gamma : CanonE s.gamma) (SamplerFact_kappa : CanonE s.kappa)
    (SamplerFact_alpha0 : CanonE s.alpha0) (SamplerFact_alpha1 : CanonE s.alpha1)
    (c0 c1 : Fin 7 → WideExact)
    (hb0 : Coefficients v.round0 c0) (hb1 : Coefficients v.round1 c1) :
    ∃ g claim v0 v1,
      weights.powers 29#usize s.gamma = .ok g ∧
      verifier.prepared_claim D sem v.y1 v.inactive g s.kappa = .ok (.Ok claim) ∧
      CanonE claim ∧ CanonE v0 ∧ CanonE v1 ∧
      absE v1 = @Polynomial.eval WideExact wideFieldSemiring
        (matchingData base sem v ys s c0 c1).alpha1
        (matchingData base sem v ys s c0 c1).p1 ∧
      ((verifier.finish_relation_round v.round0 s.alpha0 claim 0#usize = .ok (.Ok v0) ∧
        verifier.finish_relation_round v.round1 s.alpha1 v0 1#usize = .ok (.Ok v1)) ↔
          AspisOneTx.Boundaries (matchingData base sem v ys s c0 c1)) := by
  obtain ⟨g,hg,eg⟩ := powers_refines 29#usize (by scalar_tac) s.gamma SamplerFact_gamma
  obtain ⟨claim,hclaim,cclaim,eclaim⟩ := prepared_claim_refines D sem hsem v.y1 ys hlen hbytes
    v.inactive s.kappa hinactive SamplerFact_kappa g (fun l => (eg l).1)
    (absE s.gamma) (fun l => (eg l).2)
  obtain ⟨v0,v1,cv0,cv1,ev0,ev1,hr⟩ := two_relation_rounds_boundaries v.round0 v.round1 c0 c1 hb0 hb1
    s.alpha0 s.alpha1 claim SamplerFact_alpha0 SamplerFact_alpha1 cclaim
  have ev0field := ev0.trans
    (polynomial_eval_field_agrees (AspisR1.OpeningPolynomialView.polynomial c0) (absE s.alpha0)).symm
  have ev1field := ev1.trans
    (polynomial_eval_field_agrees (AspisR1.OpeningPolynomialView.polynomial c1) (absE s.alpha1)).symm
  refine ⟨g,claim,v0,v1,hg,hclaim,cclaim,cv0,cv1,ev1field,?_⟩
  let B0 := AspisR1.TwoRoundComparison.boundary (AspisR1.OpeningPolynomialView.polynomial c0)
  let B1 := AspisR1.TwoRoundComparison.boundary (AspisR1.OpeningPolynomialView.polynomial c1)
  have hevalPred := congrArg (fun x : WideExact => RelationBoundaries B0 B1 x (absE claim)) ev0field
  have hclaimPred := congrArg (RelationBoundaries B0 B1
    (@Polynomial.eval WideExact wideFieldSemiring (absE s.alpha0) (AspisR1.OpeningPolynomialView.polynomial c0))) eclaim
  exact hr.trans ((Iff.of_eq (hevalPred.trans hclaimPred)).trans
    (matching_data_poly_boundaries base sem v ys s
      (AspisR1.OpeningPolynomialView.polynomial c0) (AspisR1.OpeningPolynomialView.polynomial c1)).symm)

#print axioms matching_data_relation_rounds
end
end AspisRefine.Relation
