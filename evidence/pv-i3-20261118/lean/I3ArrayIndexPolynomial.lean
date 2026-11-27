import I3MorePolynomialOperations
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase

theorem array_index_polynomial {n : Usize} (input : Array aspis_core.field.QM31 n)
    (ci : ∀ q ∈ input.val, CanonQM31 q) (p : Nat → Polynomial QM31Exact) (x : QM31Exact)
    (ep : ∀ j, j < n.val → (p j).eval x=absQM31 input[j]!) (idx : Usize) (hi : idx.val < n.val)
    (out : aspis_core.field.QM31) (success : Array.index_usize input idx=ok out) :
    CanonQM31 out ∧ absQM31 out=(p idx.val).eval x := by
  exact ⟨I1.array_index_preserves CanonQM31 input ci idx out success,
    (congrArg absQM31 (I2.index_read input idx out success)).trans (ep idx.val hi).symm⟩

#print axioms array_index_polynomial
end I3
