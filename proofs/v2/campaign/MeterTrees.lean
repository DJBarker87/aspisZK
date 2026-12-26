import MeterParents

namespace V2.Campaign.Meter
open Aeneas Aeneas.Std AspisV2 V2.Refine V2.Refine.Explicit
open AspisV2.aspis_r1_cost_probe f5w24_format
open ControlFlow
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

theorem leaf : ∀ s t b d, Cost (batch_leaf_into_f5 s t b d) 1 := by
  intros
  unfold Cost batch_leaf_into_f5 hostInto
  walk

theorem slotLength {i j : Usize} {b x : Slice U8}
    (h : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
      b { start := i, «end» := j } = Result.ok x) :
    x.val.length ≤ j.val - i.val := by
  simp [core.slice.index.SliceIndexRangeUsizeSlice.index,Slice.length,List.slice] at h
  split at h
  · rw [Result.ok.injEq] at h
    subst x
    simp
  · simp at h

theorem lastTree : ∀ b keys root s, Cost (merged_tree_f5 b keys root 2#usize s) 348 := by
  intro b keys root s
  have it : SharedArray.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter keys =
      Result.ok (keyIter keys 0) := rfl
  unfold Cost merged_tree_f5
  rw [it]
  walk
  unfold merged_tree_f5_loop
  apply iterate (fun (t,_,_,_,_) k => ∃ j ≤ 21, t = keyIter keys j ∧ 348 ≤ k+j)
    (by exact ⟨0,by decide,rfl,le_rfl⟩)
  rintro ⟨t,x,y,d,n⟩ k ⟨j,hj,rfl,hk⟩
  dsimp only [merged_tree_f5_loop_body]
  by_cases h : j < 21
  · rw [key_next keys ⟨j,h⟩]
    walk
    all_goals bill (leaf _ _ _ _)
    all_goals walk
    all_goals exact ⟨j+1,h,rfl,by omega⟩
  · have eq : j = 21 := by omega
    subst j
    rw [keys_done]
    apply V2.Campaign.Meter.seq
    apply ret
    dsimp only
    have succ : Usize.wrapping_add 2#usize 1#usize = 3#usize := by
      apply UScalar.val_eq_imp
      rw [addSmall _ _ (by simp)]
      simp
    rw [slot_addresses.2.2.1, succ]
    apply V2.Campaign.Meter.seq
    apply ret
    apply V2.Campaign.Meter.seq
    apply ret
    rw [slot_addresses.2.2.2]
    apply V2.Campaign.Meter.seq
    apply ret
    apply V2.Campaign.Meter.seq
    apply skip
    intro nodes hnodes
    have len := slotLength hnodes
    simp at len
    walk
    bill (singleParents _ _ _ _ _ _ len)
    walk

theorem firstTrees : ∀ b keys u v s, Cost (merged_tree_pair_f5 b keys u v s) 776 := by
  intro b keys u v s
  have it : SharedArray.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter keys =
      Result.ok (keyIter keys 0) := rfl
  unfold Cost merged_tree_pair_f5
  rw [it]
  walk
  unfold merged_tree_pair_f5_loop
  apply iterate (fun (t,_,_,_,_,_) k => ∃ j ≤ 21, t = keyIter keys j ∧ 776 ≤ k+2*j)
    (by exact ⟨0,by decide,rfl,le_rfl⟩)
  rintro ⟨t,x,y,z,d,n⟩ k ⟨j,hj,rfl,hk⟩
  dsimp only [merged_tree_pair_f5_loop_body]
  by_cases h : j < 21
  · rw [key_next keys ⟨j,h⟩]
    walk
    all_goals bill (leaf _ _ _ _)
    all_goals walk
    all_goals bill (leaf _ _ _ _)
    all_goals walk
    all_goals exact ⟨j+1,h,rfl,by omega⟩
  · have eq : j = 21 := by omega
    subst j
    rw [keys_done]
    apply V2.Campaign.Meter.seq
    apply ret
    dsimp only
    rw [slot_addresses.1, slot_addresses.2.1]
    apply V2.Campaign.Meter.seq
    apply ret
    apply V2.Campaign.Meter.seq
    apply ret
    apply V2.Campaign.Meter.seq
    apply skip
    intro nodes hnodes
    have len := slotLength hnodes
    simp at len
    walk
    bill (dualParents _ _ _ _ _ _ _ _ _ len)
    walk

theorem authentication : ∀ b p root s, Cost (merged_merkle_f5 b p root s) 1124 := by
  intros
  unfold Cost merged_merkle_f5
  walk
  bill (firstTrees _ _ _ _ _)
  walk
  bill (lastTree _ _ _ _)
  walk

#print axioms authentication

end
end V2.Campaign.Meter
