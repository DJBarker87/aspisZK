import AspisMerkleSlotOffsets

/-! The three valid source tree slots agree with the original model layout. -/
set_option autoImplicit false
namespace AspisRefine.Merkle
open Aeneas Aeneas.Std AspisX1
open aspis_r1_cost_probe.verifier.candidate.one_tx
open AspisRefine.Parser

 def layoutStart (tree : Usize) : Usize :=
  if tree.val = 0 then 28359#usize else if tree.val = 1 then 37831#usize else 47303#usize
 def layoutStop (tree : Usize) : Usize :=
  if tree.val = 0 then 37831#usize else if tree.val = 1 then 47303#usize else 55431#usize

theorem tree_cases (tree : Usize) (bound : tree.val ≤ 2) :
    tree = 0#usize ∨ tree = 1#usize ∨ tree = 2#usize := by
  rcases (show tree.val = 0 ∨ tree.val = 1 ∨ tree.val = 2 by omega) with h | h | h
  · exact Or.inl (UScalar.eq_of_val_eq h)
  · exact Or.inr (Or.inl (UScalar.eq_of_val_eq h))
  · exact Or.inr (Or.inr (UScalar.eq_of_val_eq h))

theorem source_slot_layout (tree : Usize) (bound : tree.val ≤ 2) :
    format.slot_offset tree = .ok (layoutStart tree) ∧
    format.slot_offset (Usize.wrapping_add tree 1#usize) = .ok (layoutStop tree) ∧
    (layoutStart tree).val = AspisOneTx.mergedStart tree.val ∧
    (layoutStop tree).val = (layoutStart tree).val + 32*AspisOneTx.mergedCapacity tree.val := by
  rcases source_slot_offsets with ⟨s0,s1,s2,s3⟩
  have a0 := usize_wrapping_add_eq 0#usize 1#usize 1#usize (by decide)
  have a1 := usize_wrapping_add_eq 1#usize 1#usize 2#usize (by decide)
  have a2 := usize_wrapping_add_eq 2#usize 1#usize 3#usize (by decide)
  rcases tree_cases tree bound with rfl | rfl | rfl <;>
    simp [layoutStart,layoutStop,a0,a1,a2,s0,s1,s2,s3,
      AspisOneTx.mergedStart_values.1,AspisOneTx.mergedStart_values.2.1,
      AspisOneTx.mergedStart_values.2.2,AspisOneTx.mergedCapacity]

#print axioms tree_cases
#print axioms source_slot_layout
end AspisRefine.Merkle
