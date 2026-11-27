import AspisWeightsEndpointInputs

set_option autoImplicit false
namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisV8R15.ExactTowerBase AspisWideTower AspisRefine.Relation AspisFuture.StageD
noncomputable section

/-- Exact shared endpoint, conditional on the listed caller obligations.
TableInputs records only the canonical table representations consumed here;
it does not contain the desired relation-weight equality. The constructor and
mle_at computations are discharged by weights_constructed_mle_refines. -/
theorem weights_endpoint_refines
    (p : verifier.Prepared) (d : Relation.ModelData)
    (rs : List (AspisR1.LiteralTranscript.Message × AspisR1.LiteralTranscript.Challenge))
    (v : AspisR1.LiteralOpeningView.View)
    (hread : AspisR1.LiteralMatchingData.read rs = some d)
    (hview : AspisR1.LiteralOpeningView.read rs = some v)
    (hvariant : p.variant = transport.Variant.S2)
    (hsemantic : ∀ j, CanonQM31 (arrayAt p.semantic_alpha j))
    (hzcanon : ∀ k, CanonQM31 (arrayAt p.z k).x ∧ CanonQM31 (arrayAt p.z k).y)
    (halpha : ∀ j, CanonE (arrayAt p.alpha j)) (hkappa : CanonE p.kappa)
    (esemantic : ∀ j, algebraMap QM31Exact WideExact (absQM31 (arrayAt p.semantic_alpha j)) =
      AspisR1.SelectedOpeningFunctionals.alpha (v.semantic.map Prod.snd) j)
    (ez : ∀ k, algebraMap QM31Exact WideExact (absQM31 (arrayAt p.z k).x) = (v.circlePoints k).val.1 ∧
      algebraMap QM31Exact WideExact (absQM31 (arrayAt p.z k).y) = (v.circlePoints k).val.2)
    (ea0 : absE (arrayAt p.alpha ⟨0,by scalar_tac⟩) = d.alpha0)
    (ea1 : absE (arrayAt p.alpha ⟨1,by scalar_tac⟩) = d.alpha1)
    (ekappa : absE p.kappa = d.kappa)
    (htables : ∀ (r : Array aspis_core.field.QM31 6#usize) eq digits,
      (∀ x ∈ r.val, CanonQM31 x) →
      verifier.candidate.one_tx.equality_tables r = .ok (eq,digits) → WeightsTableInputs r eq digits) :
    Join.WeightsEndpoint p d := by
  intro r eq digits w al value hr htablesRun hnew hal hmle
  obtain ⟨ce,cd,ee,ed⟩ := htables r eq digits hr htablesRun
  obtain ⟨w1,value1,hnew1,hmle1,cvalue1,evalue1⟩ := weights_constructed_mle_refines
    p.semantic_alpha hsemantic p.z hzcanon (v.semantic.map Prod.snd) v.circlePoints esemantic ez
    (arrayAt p.alpha ⟨0,by scalar_tac⟩) (arrayAt p.alpha ⟨1,by scalar_tac⟩) p.kappa
    (halpha _) (halpha _) hkappa
    (weightsR r 0) (weightsR r 1) (weightsR r 2) (weightsR r 3) (weightsR r 4) (weightsR r 5)
    eq ce digits cd ee ed
  rw [hvariant,hnew1] at hnew
  have hw1 : w1 = w := by simpa using hnew
  subst w1
  rw [weights_alpha_prefix] at hal
  have hal' : al = Array.to_slice p.alpha := by simpa using hal.symm
  rw [hal',weights_array_two_eta p.alpha,hmle1] at hmle
  have hvalue1 : value1 = value := by simpa using hmle
  subst value1
  refine ⟨cvalue1,?_⟩
  obtain ⟨v1,hv1,hfold⟩ := AspisWeightsModel.literal_read_relW_eq_optimized
    AspisR1.LiteralOpeningView.eK rs d hread
    (absQM31 (arrayAt r ⟨0,by scalar_tac⟩)) (absQM31 (arrayAt r ⟨1,by scalar_tac⟩))
    (absQM31 (arrayAt r ⟨2,by scalar_tac⟩)) (absQM31 (arrayAt r ⟨3,by scalar_tac⟩))
    (absQM31 (arrayAt r ⟨4,by scalar_tac⟩)) (absQM31 (arrayAt r ⟨5,by scalar_tac⟩))
  have hv : v1 = v := by rw [hview] at hv1; exact Option.some.inj hv1.symm
  subst v1
  rw [weights_r_list]
  rw [hfold]
  have er0 := weights_r_index r (0 : Fin 6) ⟨0,by scalar_tac⟩ (by scalar_tac)
  have er1 := weights_r_index r (1 : Fin 6) ⟨1,by scalar_tac⟩ (by scalar_tac)
  have er2 := weights_r_index r (2 : Fin 6) ⟨2,by scalar_tac⟩ (by scalar_tac)
  have er3 := weights_r_index r (3 : Fin 6) ⟨3,by scalar_tac⟩ (by scalar_tac)
  have er4 := weights_r_index r (4 : Fin 6) ⟨4,by scalar_tac⟩ (by scalar_tac)
  have er5 := weights_r_index r (5 : Fin 6) ⟨5,by scalar_tac⟩ (by scalar_tac)
  rw [ea0,ea1,ekappa,er0,er1,er2,er3,er4,er5] at evalue1
  exact evalue1

#print axioms weights_endpoint_refines
end
end AspisRefine
