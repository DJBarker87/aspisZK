import R2LAttemptCGuardMatrix
import R2LAttemptCColumnMap
import R2LAttemptGuardField

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis PVQM31
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem guard_read_model_map (matrix : GuardMatrix) (j n : Usize) (fuel : Nat)
    (c : WeightColumn) (i : Usize) (width : n.val≤112) (columnBound : j.val<258) :
    indexedModel n.val (fun k : Usize => k.val) (fun k => Usize.wrapping_add k 1#usize)
      (guardReadAction matrix j) fuel c i =
      ok (columnMapModel (fun k => (matrix[k]!)[j.val]!) n fuel c i) := by
  induction fuel generalizing c i with
  | zero => rfl
  | succ fuel ih =>
    by_cases run : i<n
    · have valid : i.val<112 := by have : i.val<n.val := run;omega
      simp only [indexedModel,columnMapModel,run,show i.val<n.val from run,ite_true,
        guardReadAction,valid,columnBound,ite_true,bind_ok,ih]
    · simp only [indexedModel,columnMapModel,run,show ¬i.val<n.val from run,ite_false]

/-- Native transpose read, all starting indices and untouched suffixes. -/
theorem guard_read_loop_readback (c : WeightColumn) (matrix : GuardMatrix) (j n i : Usize)
    (width : n.val≤112) (columnBound : j.val<258) :
    ∃ out, prover.guard_read_column_loop c matrix j n i = ok out ∧
      ∀ k,k<112 → out[k]! =
        if i.val≤k ∧ k<n.val then (matrix[k]!)[j.val]! else c[k]! := by
  refine ⟨columnMapModel (fun k => (matrix[k]!)[j.val]!) n (n.val-i.val) c i,?_,?_⟩
  · rw [guard_read_loop_spec]
    exact guard_read_model_map matrix j n _ c i width columnBound
  · exact column_map_readback _ n _ c i (by omega) width

theorem guard_read_column_readback (c : WeightColumn) (matrix : GuardMatrix) (j n : Usize)
    (width : n.val≤112) (columnBound : j.val<258) :
    ∃ out, prover.guard_read_column c matrix j n = ok out ∧
      ∀ k,k<112 → out[k]! = if k<n.val then (matrix[k]!)[j.val]! else c[k]! := by
  obtain ⟨out,success,post⟩ := guard_read_loop_readback c matrix j n 0#usize width columnBound
  refine ⟨out,success,?_⟩
  intro k hk
  simpa only [show (0#usize).val=0 from rfl,Nat.zero_le,true_and] using post k hk

/-- Every canonical incoming matrix column stays canonical when read at a valid
native position. The dimensions and source read are bound by the theorem. -/
theorem guard_read_column_canonical (c : WeightColumn) (matrix : GuardMatrix) (j n : Usize)
    (width : n.val≤112) (columnBound : j.val<258)
    (cc : ∀ k,k<112 → CanonM31 c[k]!)
    (cm : ∀ k,k<112 → CanonM31 (matrix[k]!)[j.val]!) :
    ∃ out, prover.guard_read_column c matrix j n = ok out ∧
      (∀ k,k<112 → CanonM31 out[k]!) ∧
      ∀ k,k<112 → absM31 out[k]! =
        if k<n.val then absM31 (matrix[k]!)[j.val]! else absM31 c[k]! := by
  obtain ⟨out,success,post⟩ := guard_read_column_readback c matrix j n width columnBound
  refine ⟨out,success,?_,?_⟩
  · intro k hk
    rw [post k hk]
    split
    · exact cm k hk
    · exact cc k hk
  · intro k hk
    rw [post k hk]
    split <;> rfl

#print axioms guard_read_model_map
#print axioms guard_read_loop_readback
#print axioms guard_read_column_readback
#print axioms guard_read_column_canonical
end PTOP.R2L.C
end
