import AspisSemBTensorRange
set_option autoImplicit false
namespace AspisRefine.Semantic
open AspisV8R15.ExactTowerBase
open scoped BigOperators

/-- A bounded range sum as a sum over the fixed finite carrier. -/
theorem semB_range_fin (f : Nat → QM31Exact) (start stop n : Nat) (hn : stop≤n) :
    semBRange f start stop=∑ k : Fin n, if start≤k.val ∧ k.val<stop then f k.val else 0 := by
  have perm : (List.range' start (stop-start)).Perm
      ((List.range n).filter (fun k => start≤k ∧ k<stop)) := by
    apply (List.perm_ext_iff_of_nodup (List.nodup_range' _) (List.Nodup.filter _ List.nodup_range)).mpr
    intro k
    simp only [List.mem_range'_1,List.mem_filter,List.mem_range,decide_eq_true_eq]
    omega
  unfold semBRange
  rw [perm.map f |>.sum_eq]
  have fil (xs : List Nat) (p : Nat → Bool) :
      ((xs.filter p).map f).sum=(xs.map (fun k => if p k then f k else 0)).sum := by
    induction xs with
    | nil => rfl
    | cons k xs ih => cases h : p k <;> simp [List.filter_cons,h,ih]
  rw [fil]
  simp only [decide_eq_true_eq]
  have e : List.ofFn (fun k : Fin n => if start≤k.val ∧ k.val<stop then f k.val else 0)=
      (List.range n).map (fun k => if start≤k ∧ k<stop then f k else 0) := by
    apply List.ext_getElem
    · simp
    · intro i hi hj; simp
  rw [←e,List.sum_ofFn]

#check semB_range_fin
#print axioms semB_range_fin
end AspisRefine.Semantic
