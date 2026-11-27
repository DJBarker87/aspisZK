import AspisWeightsEndpointInputs

set_option autoImplicit false
namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisV8R15.ExactTowerBase AspisWideTower AspisFuture.StageD AspisRefine.Relation
noncomputable section

/-- Pending merge fact, exactly final_equality_tables_refines at
6610991422d, with FinalChallenges/FinalEqTable/finalChallengeAt/finalEqAt
expanded. The lead can discharge this Prop with that theorem after merge.
This is not an axiom and does not assert a Weights output equality. -/
def GeomFact_equalityTables : Prop :=
  ∀ (r : Array aspis_core.field.QM31 6#usize),
    (∀ k : Fin 6, CanonQM31 (r.val.getD k.val aspis_core.field.QM31.ZERO)) →
    ∃ (eq : Array aspis_core.field.QM31 64#usize)
      (digits : Array (Array aspis_core.field.QM31 4#usize) 3#usize),
      verifier.candidate.one_tx.equality_tables r = Result.ok (eq,digits) ∧
      (∀ k : Fin 64, CanonQM31 (eq.val.getD k.val aspis_core.field.QM31.ZERO) ∧
        absQM31 (eq.val.getD k.val aspis_core.field.QM31.ZERO) =
          eqw (RingHom.id QM31Exact) (r.val.map absQM31) k.val) ∧
      ∀ (d : Fin 3) (k : Fin 4),
        CanonQM31 ((digits.val[d.val]'(by simp)).val[k.val]'(by simp)) ∧
        absQM31 ((digits.val[d.val]'(by simp)).val[k.val]'(by simp)) =
          eqw (RingHom.id QM31Exact)
            [absQM31 (r.val.getD (2*d.val) aspis_core.field.QM31.ZERO),
             absQM31 (r.val.getD (2*d.val+1) aspis_core.field.QM31.ZERO)] k.val

/-- Generic field-map transport; no concrete recurrence reduction. -/
theorem weights_eqw_map {K E : Type} [Field K] [Field E]
    (e : K →+* E) (rs : List K) (j : Nat) :
    e (eqw (RingHom.id K) rs j) = eqw (RingHom.id E) (rs.map e) j := by
  induction rs generalizing j with
  | nil => simp [eqw]
  | cons r rs ih =>
    simp only [eqw, List.map_cons, map_mul, ih, RingHom.id_apply]
    split_ifs <;> simp

/-- The pending GEOM result supplies all canonicality and value inputs of
WeightsEndpoint, including the lower-to-wide-field digit-table transport. -/
theorem weights_equality_table_inputs
    (geom : GeomFact_equalityTables)
    (r : Array aspis_core.field.QM31 6#usize)
    (eq : Array aspis_core.field.QM31 64#usize)
    (digits : Array (Array aspis_core.field.QM31 4#usize) 3#usize)
    (cr : ∀ x ∈ r.val, CanonQM31 x)
    (run : verifier.candidate.one_tx.equality_tables r = .ok (eq,digits)) :
    WeightsTableInputs r eq digits := by
  obtain ⟨eq',digits',he,ce,cd⟩ := geom r (fun k => by
    simpa [arrayAt, List.getD, k.isLt] using cr (arrayAt r k)
      (by simp [arrayAt]))
  have same : (eq',digits') = (eq,digits) := Result.ok_injective (he.symm.trans run)
  cases same
  refine ⟨?_,?_,?_,?_⟩
  · intro j
    simpa [arrayAt, List.getD, j.isLt] using (ce j).1
  · intro d m
    exact (cd d m).1
  · intro j
    have ee := congrArg (algebraMap QM31Exact WideExact) (ce j).2
    rw [weights_eqw_map] at ee
    simpa [weights_r_list, weightsR, arrayAt, List.getD, j.isLt] using ee
  · intro d m
    have ed := congrArg (algebraMap QM31Exact WideExact) (cd d m).2
    rw [weights_eqw_map] at ed
    fin_cases d <;>
      simpa [weightsDigitWeights, weightsR, arrayAt, List.getD] using ed

#print axioms weights_eqw_map
#print axioms weights_equality_table_inputs
end
end AspisRefine
