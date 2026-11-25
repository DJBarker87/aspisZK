import I3InternalMapCanonical
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

theorem selector_index_polynomial (input : SixteenQ) (ci : ∀ q ∈ input.val, CanonQM31 q)
    (p : Nat → Polynomial QM31Exact) (x : QM31Exact)
    (ep : ∀ i, i < 16 → (p i).eval x=absQM31 input[i]!) (idx : Usize) (hi : idx.val < 16)
    (out : aspis_core.field.QM31) (success : Array.index_usize input idx=ok out) :
    CanonQM31 out ∧ absQM31 out=(p idx.val).eval x := by
  exact ⟨I1.array_index_preserves _ input ci idx out success,
    (congrArg absQM31 (I2.index_read input idx out success)).trans (ep idx.val hi).symm⟩

theorem qm31_add_polynomial (a b out : aspis_core.field.QM31) (ca : CanonQM31 a) (cb : CanonQM31 b)
    (pa pb : Polynomial QM31Exact) (x : QM31Exact)
    (ea : absQM31 a=pa.eval x) (eb : absQM31 b=pb.eval x)
    (success : aspis_core.field.QM31.add a b=ok out) :
    CanonQM31 out ∧ absQM31 out=(pa+pb).eval x := by
  obtain ⟨co,eo⟩ := returned_total (qm31_add_refines a b ca cb) success
  exact ⟨co,by rw [eo,Polynomial.eval_add,ea,eb]⟩

#print axioms selector_index_polynomial
#print axioms qm31_add_polynomial
end I3
