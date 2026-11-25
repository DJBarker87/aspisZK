import I3ConstantColumnLoop
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

theorem constant_columns_polynomial (platform : I1.PlatformWord64)
    (weights : Array aspis_core.field.QM31 3#usize) (u v w : Array U32 16#usize)
    (out : Array aspis_core.field.QM31 16#usize)
    (hweights : ∀ q ∈ weights.val, CanonQM31 q)
    (hu : ∀ q ∈ u.val, CanonM31 q) (hv : ∀ q ∈ v.val, CanonM31 q) (hw : ∀ q ∈ w.val, CanonM31 q)
    (p : Fin 3 → Polynomial QM31Exact) (x : QM31Exact)
    (ep : ∀ i : Fin 3, (p i).eval x=absQM31 weights[i.val]!)
    (success : aspis_statement.state_only_poseidon.interpolate_three_constant_columns weights u v w=ok out) :
    (∀ q ∈ out.val, CanonQM31 q) ∧ ∀ j : Fin 16,
      absQM31 out[j.val]! =(threeConstantPolynomial (p 0) (p 1) (p 2)
        (absM31 u[j.val]!) (absM31 v[j.val]!) (absM31 w[j.val]!)).eval x := by
  obtain ⟨co,eo⟩ := constant_columns_readback platform weights u v w out hweights hu hv hw success
  refine ⟨co,?_⟩
  intro j
  rw [eo j]
  simp only [constantColumnValue,threeConstantPolynomial,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
    ep 0,ep 1,ep 2]
  rfl

#print axioms constant_columns_polynomial
end I3
