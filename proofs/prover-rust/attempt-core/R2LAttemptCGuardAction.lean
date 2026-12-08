import R2LAttemptCGuardInstallSpan
import R2LAttemptCGuardTotal
import R2LAttemptCGuardLinear

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

/-- Prefix invariant is a statement about the actual native column, including
all live coordinates before the scan cursor. -/
def GuardPrefix (column : GuardColumn) (p : Nat) : Prop :=
  ∀ j,j < p → absM31 column[j]! = 0

theorem guard_stored_mem (n : Usize) (basis : prover.GuardBasis) (p : Usize)
    (pb : p.val < 112) (used : basis.used[p.val]! = true) :
    guardVector n basis.columns[p.val]! ∈ guardBasisSpan n basis :=
  Submodule.subset_span (Set.mem_range_self
    (⟨⟨p.val,pb⟩,used⟩ : {q : Fin 112 // basis.used[q.val]! = true}))

/-- Each reached source action preserves the canonical echelon storage and
its exact count. The live augmented span is invariant; successful installation
stores that whole span and stops, while a reduction advances a zero prezero. -/
theorem guard_insert_action_invariants (platform : I1.PlatformWord64)
    (n p : Usize) (basis : prover.GuardBasis) (column : GuardColumn)
    (limit : n.val ≤ 112) (hp : p < n)
    (cb : GuardBasisCanonical basis) (eb : GuardBasisEchelon n basis)
    (counted : GuardBasisCounted basis) (cc : GuardColumnCanonical column)
    (prezero : GuardPrefix column p.val) :
    ∃ basis1 out added, guardInsertAction n basis column p=ok (basis1,out,added) ∧
      GuardBasisCanonical basis1 ∧ GuardBasisEchelon n basis1 ∧ GuardBasisCounted basis1 ∧
      GuardColumnCanonical out ∧
      guardBasisSpan n basis1 ⊔ Submodule.span M31Exact {guardVector n out} =
        guardBasisSpan n basis ⊔ Submodule.span M31Exact {guardVector n column} ∧
      (added=true → guardBasisSpan n basis1 =
        guardBasisSpan n basis ⊔ Submodule.span M31Exact {guardVector n column}) ∧
      (added=false → GuardPrefix out (p.val+1)) := by
  have pb : p.val < 112 := by change p.val < n.val at hp;omega
  by_cases zero : column[p.val]! = aspis_core.field.M31.ZERO
  · refine ⟨basis,column,false,?_,cb,eb,counted,cc,rfl,?_,?_⟩
    · simp only [guardInsertAction,pb,zero,ite_true]
    · intro impossible
      exact False.elim (Bool.false_ne_true impossible)
    · intro _ j hj
      by_cases before : j < p.val
      · exact prezero j before
      · have eq : j=p.val := by omega
        subst j
        rw [zero,absM31_zero]
  · cases used : basis.used[p.val]! with
    | true =>
      have pivot := eb p.val pb used
      obtain ⟨out,hout,co,outzero,eout⟩ := guard_reduce_elementary platform column
        basis.columns[p.val]! n p limit hp cc (cb p.val pb used) pivot.2.2 pivot.2.1
      have spanEq : guardBasisSpan n basis ⊔ Submodule.span M31Exact {guardVector n out} =
          guardBasisSpan n basis ⊔ Submodule.span M31Exact {guardVector n column} := by
        rw [eout]
        exact guard_augmented_sub_span _ _ _ _ (guard_stored_mem n basis p pb used)
      refine ⟨basis,out,false,?_,cb,eb,counted,co,spanEq,?_,?_⟩
      · simp only [guardInsertAction,pb,zero,used,Bool.false_eq_true,ite_true,ite_false,hout,bind_ok]
      · intro impossible
        exact False.elim (Bool.false_ne_true impossible)
      · intro _ j hj
        by_cases before : j < p.val
        · have eq := congrFun eout (⟨j,by change p.val < n.val at hp;omega⟩ : Fin n.val)
          change absM31 out[j]! = absM31 column[j]!-_ * absM31 (basis.columns[p.val]!)[j]! at eq
          simpa only [prezero j before,pivot.2.2 j before,mul_zero,sub_zero] using eq
        · have same : j=p.val := by omega
          subst j
          rw [outzero,absM31_zero]
    | false =>
      obtain ⟨inverse,out,hinv,hout,ci,co,one,eout⟩ :=
        guard_normalize_elementary platform column n p limit hp cc zero prezero
      have po : GuardPrefix out p.val := by
        intro j hj
        have eq := congrFun eout (⟨j,by change p.val < n.val at hp;omega⟩ : Fin n.val)
        change absM31 out[j]! = _ * absM31 column[j]! at eq
        simpa only [prezero j hj,mul_zero] using eq
      have invs := guard_install_invariants basis p n out pb hp cb eb co one po
      have count := guard_install_counted platform basis p out pb used counted
      have nz : absM31 column[p.val]!≠0 := by
        intro h
        exact zero (absM31_injective_on _ _ (cc _ pb) m31_zero_canon (h.trans absM31_zero.symm))
      have singleton : Submodule.span M31Exact {guardVector n out} =
          Submodule.span M31Exact {guardVector n column} := by
        rw [eout]
        exact guard_singleton_scale_span _ _ (inv_ne_zero nz)
      have spanEq : guardBasisSpan n (guardBasisInstall basis p out)=
          guardBasisSpan n basis ⊔ Submodule.span M31Exact {guardVector n column} := by
        rw [guard_install_span basis p n out pb used,singleton]
      refine ⟨guardBasisInstall basis p out,out,true,?_,invs.1,invs.2,count.1,co,?_,?_,?_⟩
      · simp only [guardInsertAction,pb,zero,used,Bool.false_eq_true,ite_true,ite_false,hinv,hout,bind_ok,guardBasisInstall]
      · rw [spanEq,singleton,sup_assoc,sup_idem]
      · intro _
        exact spanEq
      · intro impossible
        exact False.elim (Bool.false_ne_true impossible.symm)

#print axioms guard_stored_mem
#print axioms guard_insert_action_invariants
end PTOP.R2L.C
end
