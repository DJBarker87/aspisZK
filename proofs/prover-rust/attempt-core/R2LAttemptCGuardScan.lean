import R2LAttemptCGuardAction

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

theorem guard_insert_model_stopped (n : Usize) (fuel : Nat) (basis : prover.GuardBasis)
    (column : GuardColumn) (p : Usize) :
    guardInsertModel n fuel basis column p true=ok (basis,column) := by
  cases fuel with
  | zero => rfl
  | succ fuel => simp only [guardInsertModel,Bool.true_eq_false,and_false,ite_false]

theorem guard_prefix_complete (n p : Usize) (column : GuardColumn)
    (stop : n.val ≤ p.val) (prezero : GuardPrefix column p.val) : guardVector n column=0 := by
  funext j
  exact prezero j.val (by omega)

/-- The finite source scan preserves the exact span, not just successful
returningness. Fuel is justified by native progress; no truncation is assumed. -/
theorem guard_insert_model_span (platform : I1.PlatformWord64) (n : Usize)
    (limit : n.val ≤ 112) (fuel : Nat) (basis : prover.GuardBasis) (column : GuardColumn)
    (p : Usize) (budget : n.val ≤ p.val+fuel)
    (cb : GuardBasisCanonical basis) (eb : GuardBasisEchelon n basis)
    (counted : GuardBasisCounted basis) (cc : GuardColumnCanonical column)
    (prezero : GuardPrefix column p.val) :
    ∃ basis1 out, guardInsertModel n fuel basis column p false=ok (basis1,out) ∧
      GuardBasisCanonical basis1 ∧ GuardBasisEchelon n basis1 ∧ GuardBasisCounted basis1 ∧
      GuardColumnCanonical out ∧ guardBasisSpan n basis1 =
        guardBasisSpan n basis ⊔ Submodule.span M31Exact {guardVector n column} := by
  induction fuel generalizing basis column p with
  | zero =>
    refine ⟨basis,column,rfl,cb,eb,counted,cc,?_⟩
    rw [guard_prefix_complete n p column (by omega) prezero]
    simp only [Submodule.span_zero_singleton,sup_bot_eq]
  | succ fuel ih =>
    by_cases run : p < n
    · have successor := usize_successor_below p n run
      obtain ⟨basis1,column1,added,success,cb1,eb1,count1,cc1,aug,installed,advance⟩ :=
        guard_insert_action_invariants platform n p basis column limit run cb eb counted cc prezero
      rw [guardInsertModel,if_pos ⟨run,rfl⟩,success,bind_ok]
      dsimp! only
      cases added with
      | true =>
        rw [guard_insert_model_stopped]
        exact ⟨basis1,column1,rfl,cb1,eb1,count1,cc1,installed rfl⟩
      | false =>
        have nextPrefix : GuardPrefix column1 (Usize.wrapping_add p 1#usize).val := by
          rw [successor]
          exact advance rfl
        obtain ⟨basis2,column2,success2,cb2,eb2,count2,cc2,span2⟩ :=
          ih basis1 column1 (Usize.wrapping_add p 1#usize)
            (by rw [successor];omega) cb1 eb1 count1 cc1 nextPrefix
        exact ⟨basis2,column2,success2,cb2,eb2,count2,cc2,span2.trans aug⟩
    · rw [guardInsertModel,if_neg (fun h => run h.1)]
      refine ⟨basis,column,rfl,cb,eb,counted,cc,?_⟩
      rw [guard_prefix_complete n p column (by change ¬p.val < n.val at run;omega) prezero]
      simp only [Submodule.span_zero_singleton,sup_bot_eq]

/-- Native insertion, with every inverse discharged by the reached canonical
nonzero branch, installs exactly the old span plus the input column. -/
theorem guard_insert_column_span (platform : I1.PlatformWord64)
    (basis : prover.GuardBasis) (column : GuardColumn) (n : Usize)
    (limit : n.val ≤ 112) (cb : GuardBasisCanonical basis) (eb : GuardBasisEchelon n basis)
    (counted : GuardBasisCounted basis) (cc : GuardColumnCanonical column) :
    ∃ basis1 out, prover.guard_insert_column basis column n=ok (basis1,out) ∧
      GuardBasisCanonical basis1 ∧ GuardBasisEchelon n basis1 ∧ GuardBasisCounted basis1 ∧
      GuardColumnCanonical out ∧ guardBasisSpan n basis1 =
        guardBasisSpan n basis ⊔ Submodule.span M31Exact {guardVector n column} := by
  rw [guard_insert_column_spec]
  exact guard_insert_model_span platform n limit n.val basis column 0#usize (by simp only [show (0#usize).val=0 from rfl];omega)
    cb eb counted cc (by intro j hj;change j < 0 at hj;omega)

/-- Rank is the mathematical dimension of the new source span. No rank-result
identity is a hypothesis of this theorem. -/
theorem guard_insert_column_rank (platform : I1.PlatformWord64)
    (basis : prover.GuardBasis) (column : GuardColumn) (n : Usize)
    (limit : n.val ≤ 112) (cb : GuardBasisCanonical basis) (eb : GuardBasisEchelon n basis)
    (counted : GuardBasisCounted basis) (cc : GuardColumnCanonical column) :
    ∃ basis1 out, prover.guard_insert_column basis column n=ok (basis1,out) ∧
      GuardBasisCanonical basis1 ∧ GuardBasisEchelon n basis1 ∧ GuardBasisCounted basis1 ∧
      basis1.rank.val=Module.finrank M31Exact
        ↥(guardBasisSpan n basis ⊔ Submodule.span M31Exact {guardVector n column}) := by
  obtain ⟨basis1,out,h,cb1,eb1,count1,cc1,span1⟩ :=
    guard_insert_column_span platform basis column n limit cb eb counted cc
  refine ⟨basis1,out,h,cb1,eb1,count1,?_⟩
  rw [guard_basis_count_eq_dimension n basis1 eb1 count1,span1]

#print axioms guard_insert_model_stopped
#print axioms guard_prefix_complete
#print axioms guard_insert_model_span
#print axioms guard_insert_column_span
#print axioms guard_insert_column_rank
end PTOP.R2L.C
end
