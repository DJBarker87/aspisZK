import R2LAttemptCGuardInstall

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

/-- An unused native slot adds exactly the installed column to the stored
span. No premise identifies a source rank with linear rank. -/
theorem guard_install_span (basis : prover.GuardBasis) (p n : Usize) (column : GuardColumn)
    (hp : p.val < 112) (unused : basis.used[p.val]! = false) :
    guardBasisSpan n (guardBasisInstall basis p column)=
      guardBasisSpan n basis ⊔ Submodule.span M31Exact {guardVector n column} := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro v ⟨i,rfl⟩
    change guardVector n (guardBasisInstall basis p column).columns[i.val.val]!∈_
    rw [guard_install_column basis p column hp i.val.val i.val.isLt]
    by_cases same : i.val.val=p.val
    · rw [if_pos same]
      exact guard_sup_right _ _ (Submodule.subset_span (Set.mem_singleton _))
    · rw [if_neg same]
      have used := i.property
      rw [guard_install_used basis p column hp i.val.val i.val.isLt,if_neg same] at used
      exact guard_sup_left _ _ (Submodule.subset_span (Set.mem_range_self (⟨i.val,used⟩ : {q : Fin 112 // basis.used[q.val]! = true})))
  · apply sup_le
    · apply Submodule.span_le.mpr
      rintro v ⟨i,rfl⟩
      have different : i.val.val≠p.val := by
        intro same
        have used := i.property
        rw [same,unused] at used
        exact Bool.false_ne_true used
      have used : (guardBasisInstall basis p column).used[i.val.val]! = true := by
        rw [guard_install_used basis p column hp i.val.val i.val.isLt,if_neg different]
        exact i.property
      have member : guardVector n (guardBasisInstall basis p column).columns[i.val.val]! ∈
          guardBasisSpan n (guardBasisInstall basis p column) := Submodule.subset_span (Set.mem_range_self
        (⟨i.val,used⟩ : {q : Fin 112 // (guardBasisInstall basis p column).used[q.val]! = true}))
      change guardVector n (guardBasisInstall basis p column).columns[i.val.val]!∈_ at member
      rw [guard_install_column basis p column hp i.val.val i.val.isLt,if_neg different] at member
      exact member
    · apply Submodule.span_le.mpr
      intro v hv
      have same : v = guardVector n column := Set.mem_singleton_iff.mp hv
      subst v
      have used : (guardBasisInstall basis p column).used[p.val]! = true := by
        rw [guard_install_used basis p column hp p.val hp,if_pos rfl]
      have member : guardVector n (guardBasisInstall basis p column).columns[p.val]! ∈
          guardBasisSpan n (guardBasisInstall basis p column) := Submodule.subset_span (Set.mem_range_self
        (⟨⟨p.val,hp⟩,used⟩ : {q : Fin 112 // (guardBasisInstall basis p column).used[q.val]! = true}))
      change guardVector n (guardBasisInstall basis p column).columns[p.val]!∈_ at member
      rw [guard_install_column basis p column hp p.val hp,if_pos rfl] at member
      exact member

#print axioms guard_install_span
end PTOP.R2L.C
end
