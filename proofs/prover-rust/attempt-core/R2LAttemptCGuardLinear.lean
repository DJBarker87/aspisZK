import R2LAttemptCGuardBasis
import R2LAttemptGuardLeadingFamily

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

abbrev GuardActive (basis : prover.GuardBasis) := {q : Fin 112 // basis.used[q.val]! = true}
def guardBasisVectors (n : Usize) (basis : prover.GuardBasis) : GuardActive basis → Fin n.val → M31Exact :=
  fun i => guardVector n basis.columns[i.val.val]!

/-- Pure index core: changing the bound of a used native pivot preserves its
natural coordinate, and is injective even when n differs from 112. -/
theorem guard_active_position_injective (n : Usize) (basis : prover.GuardBasis)
    (eb : GuardBasisEchelon n basis) :
    Function.Injective (fun i : GuardActive basis =>
      (⟨i.val.val,(eb i.val.val i.val.isLt i.property).1⟩ : Fin n.val)) := by
  intro i j eq
  have coordinates : i.val.val=j.val.val := congrArg (fun q : Fin n.val => q.val) eq
  apply Subtype.ext
  exact Fin.ext coordinates

/-- The generic sparse triangular lemma is applied to the actual 112-cell
used flags and their live native pivot positions. -/
theorem guard_basis_linear_independent (n : Usize) (basis : prover.GuardBasis)
    (eb : GuardBasisEchelon n basis) : LinearIndependent M31Exact (guardBasisVectors n basis) := by
  let position : GuardActive basis → Fin n.val := fun i => ⟨i.val.val,(eb i.val.val i.val.isLt i.property).1⟩
  have injective : Function.Injective position := guard_active_position_injective n basis eb
  apply guard_leading_family_independent position injective
  · intro i q hq
    exact (eb i.val.val i.val.isLt i.property).2.2 q.val hq
  · intro i
    change absM31 (basis.columns[i.val.val]!)[i.val.val]! = 1
    rw [(eb i.val.val i.val.isLt i.property).2.1,absM31_one]

theorem guard_basis_span_dimension (n : Usize) (basis : prover.GuardBasis)
    (eb : GuardBasisEchelon n basis) :
    Module.finrank M31Exact (guardBasisSpan n basis)=Fintype.card (GuardActive basis) :=
  finrank_span_eq_card (guard_basis_linear_independent n basis eb)

theorem guard_basis_count_eq_dimension (n : Usize) (basis : prover.GuardBasis)
    (eb : GuardBasisEchelon n basis) (counted : GuardBasisCounted basis) :
    basis.rank.val=Module.finrank M31Exact (guardBasisSpan n basis) := by
  rw [guard_basis_span_dimension n basis eb]
  change basis.rank.val=Fintype.card {q : Fin 112 // basis.used[q.val]! = true}
  simpa only [GuardBasisCounted,guardBasisActive,Fintype.card_subtype] using counted

/-- The native early stop at n cannot discard a missing live dimension. -/
theorem guard_basis_rank_le (n : Usize) (basis : prover.GuardBasis)
    (eb : GuardBasisEchelon n basis) (counted : GuardBasisCounted basis) :
    basis.rank.val ≤ n.val := by
  have bound := Submodule.finrank_le (guardBasisSpan n basis)
  rw [← guard_basis_count_eq_dimension n basis eb counted] at bound
  simpa only [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] using bound

theorem guard_basis_saturated_span (n : Usize) (basis : prover.GuardBasis)
    (eb : GuardBasisEchelon n basis) (counted : GuardBasisCounted basis)
    (full : n.val ≤ basis.rank.val) : guardBasisSpan n basis=⊤ := by
  have rankEq : basis.rank.val=n.val := Nat.le_antisymm
    (guard_basis_rank_le n basis eb counted) full
  apply Submodule.eq_top_of_finrank_eq
  rw [← guard_basis_count_eq_dimension n basis eb counted]
  simpa only [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] using rankEq

#print axioms guard_active_position_injective
#print axioms guard_basis_rank_le
#print axioms guard_basis_saturated_span
#print axioms guard_basis_linear_independent
#print axioms guard_basis_span_dimension
#print axioms guard_basis_count_eq_dimension
end PTOP.R2L.C
end
