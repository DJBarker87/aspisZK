import R2LAttemptCWeightCoordinates

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

def columnMapModel (f : Nat → aspis_core.field.M31) (limit : Usize) :
    Nat → WeightColumn → Usize → WeightColumn
  | 0,c,_ => c
  | fuel+1,c,i =>
    if i<limit then columnMapModel f limit fuel (c.set i (f i.val)) (Usize.wrapping_add i 1#usize)
    else c

theorem column_map_indexed (f : Nat → aspis_core.field.M31) (limit : Usize) (fuel : Nat)
    (c : WeightColumn) (i : Usize) :
    indexedModel limit.val (fun k : Usize => k.val) (fun k => Usize.wrapping_add k 1#usize)
      (fun a k => ok (a.set k (f k.val))) fuel c i = ok (columnMapModel f limit fuel c i) := by
  induction fuel generalizing c i with
  | zero => rfl
  | succ fuel ih =>
    by_cases entered : i<limit
    · simp only [indexedModel,columnMapModel,entered,show i.val<limit.val from entered,ite_true,bind_ok,ih]
    · simp only [indexedModel,columnMapModel,entered,show ¬i.val<limit.val from entered,ite_false]

/-- Symbolic coordinate map: every visited cell is written once, all others
retain their incoming word. No concrete interval is evaluated. -/
theorem column_map_readback (f : Nat → aspis_core.field.M31) (limit : Usize) (fuel : Nat)
    (c : WeightColumn) (i : Usize) (budget : limit.val ≤ i.val+fuel) (bound : limit.val ≤ 112) :
    ∀ j,j<112 → (columnMapModel f limit fuel c i)[j]! =
      if i.val ≤ j ∧ j<limit.val then f j else c[j]! := by
  induction fuel generalizing c i with
  | zero =>
    intro j hj
    have outside : ¬(i.val ≤ j ∧ j<limit.val) := by omega
    simp only [columnMapModel,outside,ite_false]
  | succ fuel ih =>
    by_cases entered : i<limit
    · have next := usize_successor_below i limit entered
      intro j hj
      have post := ih (c.set i (f i.val)) (Usize.wrapping_add i 1#usize)
        (by rw [next];omega) j hj
      simp only [columnMapModel,entered,ite_true]
      by_cases same : j=i.val
      · subst j
        have outside : ¬((Usize.wrapping_add i 1#usize).val ≤ i.val ∧ i.val<limit.val) := by rw [next];omega
        rw [if_neg outside,weight_set_readback _ _ _ _ hj,if_pos rfl] at post
        simpa only [le_refl,true_and,show i.val<limit.val from entered,ite_true] using post
      · have interval : (Usize.wrapping_add i 1#usize).val ≤ j ∧ j<limit.val ↔ i.val ≤ j ∧ j<limit.val := by rw [next];omega
        simpa only [weight_set_readback _ _ _ j hj,same,ite_false,interval] using post
    · intro j hj
      have outside : ¬(i.val ≤ j ∧ j<limit.val) := by change ¬i.val<limit.val at entered;omega
      simp only [columnMapModel,entered,outside,ite_false]

#print axioms column_map_indexed
#print axioms column_map_readback
end PTOP.R2L.C
end
