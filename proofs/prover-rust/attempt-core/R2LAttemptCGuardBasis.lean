import R2LAttemptCGuardElementary

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

/-- Only used storage is interpreted. Unused slots are never assumed to be a
basis vector, and all 112 physical cells of a used column must be canonical. -/
def GuardBasisCanonical (basis : prover.GuardBasis) : Prop :=
  ∀ i,i < 112 → basis.used[i]! = true → GuardColumnCanonical basis.columns[i]!

def GuardBasisEchelon (n : Usize) (basis : prover.GuardBasis) : Prop :=
  ∀ i,i < 112 → basis.used[i]! = true →
    i < n.val ∧ (basis.columns[i]!)[i]! = aspis_core.field.M31.ONE ∧
    ∀ j,j < i → absM31 (basis.columns[i]!)[j]! = 0

def guardBasisActive (basis : prover.GuardBasis) : Finset (Fin 112) :=
  Finset.univ.filter (fun j => basis.used[j.val]! = true)

def GuardBasisCounted (basis : prover.GuardBasis) : Prop := basis.rank.val=(guardBasisActive basis).card

def guardBasisSpan (n : Usize) (basis : prover.GuardBasis) : Submodule M31Exact (Fin n.val → M31Exact) :=
  Submodule.span M31Exact (Set.range (fun i : {q : Fin 112 // basis.used[q.val]! = true} => guardVector n basis.columns[i.val.val]!))

theorem guard_basis_active_mem (basis : prover.GuardBasis) (i : Fin 112) :
    i∈guardBasisActive basis ↔ basis.used[i.val]! = true := by
  simp only [guardBasisActive,Finset.mem_filter,Finset.mem_univ,true_and]

theorem guard_initial_basis_unused (j : Nat) (hj : j < 112) : guardInitialBasis.used[j]! = false := by
  simp only [guardInitialBasis,Array.getElem!_Nat_eq,Array.repeat_val,
    show (112#usize).val=112 from rfl,List.getElem!_replicate,hj,ite_true]

theorem guard_initial_basis_invariants (n : Usize) :
    GuardBasisCanonical guardInitialBasis ∧ GuardBasisEchelon n guardInitialBasis ∧
    GuardBasisCounted guardInitialBasis ∧ guardBasisSpan n guardInitialBasis=⊥ := by
  have unused : ∀ j,j < 112 → guardInitialBasis.used[j]!≠true := by
    intro j hj
    rw [guard_initial_basis_unused j hj]
    exact Bool.false_ne_true
  have empty : guardBasisActive guardInitialBasis=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j hj
    exact unused j.val j.isLt ((guard_basis_active_mem _ _).mp hj)
  refine ⟨?_,?_,?_,?_⟩
  · intro j hj used
    exact False.elim (unused j hj used)
  · intro j hj used
    exact False.elim (unused j hj used)
  · simp only [GuardBasisCounted,empty,Finset.card_empty]
    rfl
  · apply le_antisymm _ bot_le
    apply Submodule.span_le.mpr
    rintro v ⟨i,rfl⟩
    exact False.elim (unused i.val.val i.val.isLt i.property)

/-- The literal initializer, not an abstract success hypothesis, supplies the
stored basis conditions for the first insertion at n=16 and any bounded n. -/
theorem guard_initial_rank_zero (n : Usize) :
    guardInitialBasis.rank.val=0 ∧ guardBasisSpan n guardInitialBasis=⊥ :=
  ⟨rfl,(guard_initial_basis_invariants n).2.2.2⟩

#print axioms guard_basis_active_mem
#print axioms guard_initial_basis_unused
#print axioms guard_initial_basis_invariants
#print axioms guard_initial_rank_zero
end PTOP.R2L.C
end
