import R2LAttemptCGuardInstall

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis PVQM31
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- Canonicality, not an assumed inverse result, supplies every reached
arithmetic success. No echelon/rank hypothesis is needed for this totality law. -/
theorem guard_insert_action_total (platform : I1.PlatformWord64)
    (basis : prover.GuardBasis) (column : GuardColumn) (n p : Usize)
    (limit : n.val ≤ 112) (hp : p < n) (cb : GuardBasisCanonical basis) (cc : GuardColumnCanonical column) :
    ∃ basis1 out added, guardInsertAction n basis column p=ok (basis1,out,added) ∧
      GuardBasisCanonical basis1 ∧ GuardColumnCanonical out := by
  have pb : p.val < 112 := by change p.val < n.val at hp;omega
  unfold guardInsertAction
  rw [if_pos pb]
  by_cases zero : column[p.val]! = aspis_core.field.M31.ZERO
  · rw [if_pos zero]
    exact ⟨basis,column,false,rfl,cb,cc⟩
  · rw [if_neg zero]
    cases used : basis.used[p.val]! with
    | true =>
      rw [if_pos rfl]
      obtain ⟨out,success,post⟩ := guard_reduce_column_field platform column basis.columns[p.val]!
        column[p.val]! p n limit cc (cb _ pb used) (cc _ pb)
      exact ⟨basis,out,false,by simp only [success,bind_ok],cb,fun j hj => (post j hj).1⟩
    | false =>
      rw [if_neg Bool.false_ne_true]
      obtain ⟨inverse,success,ci,_⟩ := guard_pivot_inverse_nonzero column p pb (cc _ pb) zero
      obtain ⟨out,normalized,post⟩ := guard_normalize_column_field platform column inverse p n limit cc ci
      have co : GuardColumnCanonical out := fun j hj => (post j hj).1
      refine ⟨guardBasisInstall basis p out,out,true,?_,guard_install_canonical basis p out pb cb co,co⟩
      simp only [success,normalized,bind_ok,guardBasisInstall]

theorem guard_insert_model_total (platform : I1.PlatformWord64) (n : Usize)
    (limit : n.val ≤ 112) (fuel : Nat) (basis : prover.GuardBasis) (column : GuardColumn)
    (p : Usize) (inserted : Bool) (cb : GuardBasisCanonical basis) (cc : GuardColumnCanonical column) :
    ∃ basis1 out, guardInsertModel n fuel basis column p inserted=ok (basis1,out) ∧
      GuardBasisCanonical basis1 ∧ GuardColumnCanonical out := by
  induction fuel generalizing basis column p inserted with
  | zero => exact ⟨basis,column,rfl,cb,cc⟩
  | succ fuel ih =>
    rw [guardInsertModel]
    by_cases run : p < n ∧ inserted=false
    · rw [if_pos run]
      obtain ⟨basis1,column1,added,success,cb1,cc1⟩ :=
        guard_insert_action_total platform basis column n p limit run.1 cb cc
      rw [success,bind_ok]
      exact ih basis1 column1 (Usize.wrapping_add p 1#usize) added cb1 cc1
    · rw [if_neg run]
      exact ⟨basis,column,rfl,cb,cc⟩

/-- Complete returningness for the actual native wrapper, under bounded live
width and canonical reached cells. Malformed words remain covered separately by
the raw all-result equation and are not silently identified with field elements. -/
theorem guard_insert_column_total (platform : I1.PlatformWord64)
    (basis : prover.GuardBasis) (column : GuardColumn) (n : Usize)
    (limit : n.val ≤ 112) (cb : GuardBasisCanonical basis) (cc : GuardColumnCanonical column) :
    ∃ basis1 out, prover.guard_insert_column basis column n=ok (basis1,out) ∧
      GuardBasisCanonical basis1 ∧ GuardColumnCanonical out := by
  rw [guard_insert_column_spec]
  exact guard_insert_model_total platform n limit n.val basis column 0#usize false cb cc

/-- Exact initialized source, including width sixteen, has no extra abstract
basis condition. Canonical incoming cells are still an actual caller obligation. -/
theorem guard_initial_insert_total (platform : I1.PlatformWord64) (column : GuardColumn) (n : Usize)
    (limit : n.val ≤ 112) (cc : GuardColumnCanonical column) :
    ∃ basis1 out, prover.guard_insert_column guardInitialBasis column n=ok (basis1,out) ∧
      GuardBasisCanonical basis1 ∧ GuardColumnCanonical out :=
  guard_insert_column_total platform guardInitialBasis column n limit (guard_initial_basis_invariants n).1 cc

#print axioms guard_insert_action_total
#print axioms guard_insert_model_total
#print axioms guard_insert_column_total
#print axioms guard_initial_insert_total
end PTOP.R2L.C
end
