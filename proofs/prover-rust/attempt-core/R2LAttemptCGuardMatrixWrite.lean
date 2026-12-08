import R2LAttemptCGuardReadback

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- Pure nested-array write, in the source's row-major storage. -/
def guardMatrixMap (column : WeightColumn) (atIndex n : Usize) :
    Nat → GuardMatrix → Usize → GuardMatrix
  | 0,m,_ => m
  | fuel+1,m,i => if i<n then
      guardMatrixMap column atIndex n fuel
        (m.set i (m[i.val]!.set atIndex column[i.val]!)) (Usize.wrapping_add i 1#usize)
    else m

theorem guard_matrix_map_result (column : WeightColumn) (atIndex n : Usize)
    (fuel : Nat) (m : GuardMatrix) (i : Usize) (width : n.val ≤ 112) (capacity : atIndex.val<258) :
    indexedModel n.val (fun k : Usize => k.val) (fun k => Usize.wrapping_add k 1#usize)
      (fun a k => guardMatrixWrite a column atIndex k) fuel m i =
        ok (guardMatrixMap column atIndex n fuel m i) := by
  induction fuel generalizing m i with
  | zero => rfl
  | succ fuel ih =>
    by_cases run : i<n
    · have valid : i.val<112 := by have : i.val<n.val := run;omega
      simp only [indexedModel,guardMatrixMap,run,show i.val<n.val from run,ite_true]
      conv_lhs => arg 1; unfold guardMatrixWrite; rw [if_pos valid,if_pos capacity]
      simp only [bind_ok,ih]
    · simp only [indexedModel,guardMatrixMap,run,show ¬i.val<n.val from run,ite_false]

theorem guard_matrix_set_readback (m : GuardMatrix) (column : WeightColumn)
    (atIndex i : Usize) (k j : Nat) (hk : k<112) (hj : j<258) :
    ((m.set i (m[i.val]!.set atIndex column[i.val]!))[k]!)[j]! =
      if k=i.val ∧ j=atIndex.val then column[k]! else (m[k]!)[j]! := by
  by_cases same : k=i.val
  · subst k
    rw [Array.getElem!_Nat_set_eq m i i.val _ ⟨rfl,by simpa only [Array.length,Array.property,
      show (112#usize).val=112 from rfl] using hk⟩]
    by_cases col : j=atIndex.val
    · rw [Array.getElem!_Nat_set_eq _ atIndex j _ ⟨col.symm,by simpa only [Array.length,
        Array.property,show (258#usize).val=258 from rfl] using hj⟩]
      simp only [col,and_self,ite_true]
    · rw [Array.getElem!_Nat_set_ne _ atIndex j _ (Ne.symm col)]
      simp only [col,and_false,ite_false]
  · rw [Array.getElem!_Nat_set_ne m i k _ (Ne.symm same)]
    simp only [same,false_and,ite_false]

theorem guard_matrix_map_readback (column : WeightColumn) (atIndex n : Usize)
    (fuel : Nat) (m : GuardMatrix) (i : Usize) (budget : n.val  ≤  i.val+fuel)
    (width : n.val ≤ 112) :
    ∀ k j,k<112 → j<258 →
      ((guardMatrixMap column atIndex n fuel m i)[k]!)[j]! =
        if i.val ≤ k ∧ k<n.val ∧ j=atIndex.val then column[k]! else (m[k]!)[j]! := by
  induction fuel generalizing m i with
  | zero =>
    intro k j hk hj
    have outside : ¬(i.val ≤ k ∧ k<n.val ∧ j=atIndex.val) := by omega
    simp only [guardMatrixMap,outside,ite_false]
  | succ fuel ih =>
    by_cases run : i<n
    · have next := usize_successor_below i n run
      intro k j hk hj
      have post := ih (m.set i (m[i.val]!.set atIndex column[i.val]!))
        (Usize.wrapping_add i 1#usize) (by rw [next];omega) k j hk hj
      simp only [guardMatrixMap,run,ite_true]
      rw [post,guard_matrix_set_readback _ _ _ _ k j hk hj]
      have runVal : i.val<n.val := run
      by_cases same : k=i.val
      · subst k
        simp only [next,show ¬i.val+1 ≤ i.val from by omega,false_and,ite_false,
          le_refl,runVal,true_and]
      · have interval : ((Usize.wrapping_add i 1#usize).val ≤ k ∧ k<n.val ∧ j=atIndex.val) ↔
            (i.val ≤ k ∧ k<n.val ∧ j=atIndex.val) := by rw [next];omega
        simp only [same,false_and,ite_false,interval]
    · intro k j hk hj
      have outside : ¬(i.val ≤ k ∧ k<n.val ∧ j=atIndex.val) := by
        change ¬i.val<n.val at run;omega
      simp only [guardMatrixMap,run,outside,ite_false]

/-- Native matrix-column writer returns, with an exact frame for every cell. -/
theorem guard_matrix_column_readback (m : GuardMatrix) (column : WeightColumn) (atIndex n : Usize)
    (width : n.val ≤ 112) (capacity : atIndex.val<258) :
    ∃ out, prover.guard_matrix_column m column atIndex n=ok out ∧
      ∀ k j,k<112 → j<258 →
        (out[k]!)[j]! = if k<n.val ∧ j=atIndex.val then column[k]! else (m[k]!)[j]! := by
  refine ⟨guardMatrixMap column atIndex n n.val m 0#usize,?_,?_⟩
  · rw [guard_matrix_column_spec]
    exact guard_matrix_map_result column atIndex n _ m _ width capacity
  · intro k j hk hj
    simpa only [show (0#usize).val=0 from rfl,Nat.zero_le,true_and] using
      guard_matrix_map_readback column atIndex n n.val m 0#usize (by omega) width k j hk hj

#print axioms guard_matrix_map_result
#print axioms guard_matrix_set_readback
#print axioms guard_matrix_map_readback
#print axioms guard_matrix_column_readback
end PTOP.R2L.C
end
