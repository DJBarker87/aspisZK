import I3InterpolateLoop
import I3BasisEvaluation
noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase Polynomial
set_option linter.unusedSimpArgs false

theorem interpolationStage_eval (values : Array aspis_core.field.QM31 28#usize) (k : Fin 28) :
    (interpolationStage values 28).eval (k.val : QM31Exact) = absQM31 values[k.val]! := by
  classical
  unfold interpolationStage
  rw [←Fin.sum_univ_eq_sum_range]
  rw [Polynomial.eval_finsetSum]
  simp_rw [interpolationTerm_eval]
  simp

theorem qpoly_degree (b : Array aspis_core.field.QM31 28#usize) :
    (qpoly b).degree < (28 : WithBot Nat) := by
  apply (Polynomial.degree_lt_iff_coeff_zero _ 28).mpr
  exact qpoly_coeff_ge b

/-- Native interpolation, including its denominator inversion and all writes,
returns the canonical 28-node Lagrange polynomial on canonical samples. -/
theorem interpolate_lagrange (platform : I1.PlatformWord64)
    (values out : Array aspis_core.field.QM31 28#usize)
    (hv : ∀ x ∈ values.val, CanonQM31 x)
    (success : host_sumcheck.interpolate values = ok out) :
    (∀ x ∈ out.val, CanonQM31 x) ∧ qpoly out =
      Lagrange.interpolate Finset.univ (fun i : Fin 28 => (i.val : QM31Exact))
        (fun i => absQM31 values[i.val]!) := by
  obtain ⟨hc,hp⟩ := interpolate_refines platform values out hv success
  refine ⟨hc,?_⟩
  apply Lagrange.eq_interpolate_of_eval_eq (s:=Finset.univ)
    (v:=fun i : Fin 28 => (i.val : QM31Exact))
    (r:=fun i => absQM31 values[i.val]!) qnodes_distinct.injOn
  · simpa using qpoly_degree out
  · intro i _
    rw [hp]
    exact interpolationStage_eval values i

theorem interpolate_exact (platform : I1.PlatformWord64)
    (values out : Array aspis_core.field.QM31 28#usize)
    (hv : ∀ x ∈ values.val, CanonQM31 x)
    (success : host_sumcheck.interpolate values = ok out)
    (p : Polynomial QM31Exact) (hp : p.natDegree<28)
    (hsample : ∀ i : Fin 28, absQM31 values[i.val]! = p.eval (i.val : QM31Exact)) :
    qpoly out=p := by
  have he := (interpolate_lagrange platform values out hv success).2
  rw [he]
  simp_rw [hsample]
  apply Eq.symm
  apply Lagrange.eq_interpolate qnodes_distinct.injOn
  have hd : p.degree < (28 : WithBot Nat) :=
    lt_of_le_of_lt Polynomial.degree_le_natDegree (by exact_mod_cast hp)
  simpa using hd

#print axioms interpolationStage_eval
#print axioms qpoly_degree
#print axioms interpolate_lagrange
#print axioms interpolate_exact
end I3
