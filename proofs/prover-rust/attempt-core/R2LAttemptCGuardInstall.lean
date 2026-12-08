import R2LAttemptCGuardBasis

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

def guardBasisInstall (basis : prover.GuardBasis) (p : Usize) (column : GuardColumn) : prover.GuardBasis :=
  {columns:=basis.columns.set p column,used:=basis.used.set p true,
   rank:=Usize.wrapping_add basis.rank 1#usize}

theorem guard_install_used (basis : prover.GuardBasis) (p : Usize) (column : GuardColumn)
    (hp : p.val < 112) (j : Nat) (hj : j < 112) :
    (guardBasisInstall basis p column).used[j]! = if j=p.val then true else basis.used[j]! := by
  by_cases same : j=p.val
  · subst j
    simp only [guardBasisInstall,ite_true]
    exact Array.getElem!_Nat_set_eq basis.used p p.val true ⟨rfl,by simpa only [Array.length,Array.property,show (112#usize).val=112 from rfl] using hp⟩
  · simp only [guardBasisInstall,same,ite_false]
    exact Array.getElem!_Nat_set_ne basis.used p j true (Ne.symm same)

theorem guard_install_column (basis : prover.GuardBasis) (p : Usize) (column : GuardColumn)
    (hp : p.val < 112) (j : Nat) (hj : j < 112) :
    (guardBasisInstall basis p column).columns[j]! = if j=p.val then column else basis.columns[j]! := by
  by_cases same : j=p.val
  · subst j
    simp only [guardBasisInstall,ite_true]
    exact Array.getElem!_Nat_set_eq basis.columns p p.val column ⟨rfl,by simpa only [Array.length,Array.property,show (112#usize).val=112 from rfl] using hp⟩
  · simp only [guardBasisInstall,same,ite_false]
    exact Array.getElem!_Nat_set_ne basis.columns p j column (Ne.symm same)

theorem guard_install_canonical (basis : prover.GuardBasis) (p : Usize) (column : GuardColumn)
    (hp : p.val < 112) (cb : GuardBasisCanonical basis) (cc : GuardColumnCanonical column) :
    GuardBasisCanonical (guardBasisInstall basis p column) := by
  intro j hj used
  rw [guard_install_used basis p column hp j hj] at used
  rw [guard_install_column basis p column hp j hj]
  by_cases same : j=p.val
  · simpa only [same,ite_true] using cc
  · simp only [same,ite_false] at used ⊢
    exact cb j hj used

theorem guard_install_invariants (basis : prover.GuardBasis) (p n : Usize) (column : GuardColumn)
    (hp : p.val < 112) (pn : p < n) (cb : GuardBasisCanonical basis) (eb : GuardBasisEchelon n basis)
    (cc : GuardColumnCanonical column) (one : column[p.val]! = aspis_core.field.M31.ONE)
    (prezero : ∀ j,j < p.val → absM31 column[j]! = 0) :
    GuardBasisCanonical (guardBasisInstall basis p column) ∧
    GuardBasisEchelon n (guardBasisInstall basis p column) := by
  constructor
  · intro j hj used
    rw [guard_install_used basis p column hp j hj] at used
    rw [guard_install_column basis p column hp j hj]
    by_cases same : j=p.val
    · simpa only [same,ite_true] using cc
    · simp only [same,ite_false] at used ⊢
      exact cb j hj used
  · intro j hj used
    rw [guard_install_used basis p column hp j hj] at used
    rw [guard_install_column basis p column hp j hj]
    by_cases same : j=p.val
    · subst j
      simpa only [ite_true] using (⟨pn,one,prezero⟩ : p.val < n.val ∧ _)
    · simp only [same,ite_false] at used ⊢
      exact eb j hj used

theorem guard_install_active (basis : prover.GuardBasis) (p : Usize) (column : GuardColumn) (hp : p.val < 112) :
    guardBasisActive (guardBasisInstall basis p column)=insert ⟨p.val,hp⟩ (guardBasisActive basis) := by
  ext j
  rw [guard_basis_active_mem,guard_install_used basis p column hp j.val j.isLt,Finset.mem_insert,guard_basis_active_mem]
  by_cases same : j.val=p.val
  · have eq : j=(⟨p.val,hp⟩ : Fin 112) := Fin.ext same
    simp only [same,eq,ite_true,true_or]
  · have ne : j≠(⟨p.val,hp⟩ : Fin 112) := fun h => same (congrArg Fin.val h)
    simp only [same,ne,ite_false,false_or]

theorem guard_install_counted (platform : I1.PlatformWord64) (basis : prover.GuardBasis)
    (p : Usize) (column : GuardColumn) (hp : p.val < 112)
    (unused : basis.used[p.val]! = false) (counted : GuardBasisCounted basis) :
    GuardBasisCounted (guardBasisInstall basis p column) ∧
      (guardBasisInstall basis p column).rank.val=basis.rank.val+1 := by
  have cardBound : (guardBasisActive basis).card ≤ 112 := by
    have := Finset.card_le_card (Finset.filter_subset (fun j : Fin 112 => basis.used[j.val]! = true) Finset.univ)
    simpa only [guardBasisActive,Finset.card_univ,Fintype.card_fin] using this
  have rankBound : basis.rank.val ≤ 112 := by rw [counted];exact cardBound
  have progress : (Usize.wrapping_add basis.rank 1#usize).val=basis.rank.val+1 := by
    simpa only [show (1#usize).val=1 from rfl] using I2.wrap_add_small platform basis.rank 1#usize (by change basis.rank.val+1 < 65536;omega)
  have notMem : (⟨p.val,hp⟩ : Fin 112)∉guardBasisActive basis := by
    rw [guard_basis_active_mem,unused]
    exact Bool.false_ne_true
  refine ⟨?_,progress⟩
  unfold GuardBasisCounted
  rw [guard_install_active basis p column hp,Finset.card_insert_of_notMem notMem]
  change (Usize.wrapping_add basis.rank 1#usize).val=_
  rw [progress,counted]

#print axioms guard_install_used
#print axioms guard_install_column
#print axioms guard_install_canonical
#print axioms guard_install_invariants
#print axioms guard_install_active
#print axioms guard_install_counted
end PTOP.R2L.C
end
