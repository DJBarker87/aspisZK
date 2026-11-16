import AspisMerkleOpening
import AspisMerkleLeafPrefix

/-! Exact active-key branch of the pinned merged-tree body. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Merkle
open Aeneas Aeneas.Std AspisX1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep

theorem openingSlice_length (proof : Slice U8) (pos : Nat)
    (complete : 10055 + pos*832 + 832 ≤ proof.val.length) :
    (openingSlice proof pos).val.length = 832 := by
  simp [openingSlice]
  omega

/-- Whole source-domain read semantics at any active legal packed key. A short
opening aborts before hashing; a complete opening takes the exact insert step. -/
theorem merged_tree_body_key (H : Oracle) (proof : Slice U8) (root : DigestBytes)
    (tree : Usize) (iter : LeafIter) (idx : LeafIndices) (vals : LeafValues)
    (d : Usize) (index : U32) (pos : Usize) (position : pos.val < 22)
    (active : iter.i < iter.slice.val.length)
    (key : iter.slice.val[iter.i] = packKey index pos) :
    aspis_r1_cost_probe.verifier.candidate.one_tx.merged_tree_loop.body
      (dig H) proof root tree () iter idx vals d =
      if 10055 + pos.val*832 + 832 ≤ proof.val.length then
        leafInsertFlow { iter with i := iter.i+1 } idx vals d index
          (bytesOf (H (batchInput tree.val ((openingSlice proof pos.val).val.map byteOf))))
      else .fail .panic := by
  have hi : UScalar.cast .U32 (U64.wrapping_shr (packKey index pos) 8#u32) = index :=
    UScalar.eq_of_val_eq (key_index index pos position)
  have hp : UScalar.cast .Usize (packKey index pos &&& 255#u64) = pos :=
    UScalar.eq_of_val_eq (key_position index pos position)
  rw [merged_tree_body_factor]
  have act : iter.i < iter.slice.len := by simpa using active
  have key' : iter.slice[iter.i] = packKey index pos := key
  simp only [core.slice.iter.IteratorSliceIter.next, dif_pos act, bind_ok, key']
  change (do
    let high ← lift (U64.wrapping_shr (packKey index pos) 8#u32)
    let decoded ← lift (UScalar.cast .U32 high)
    let low ← lift (packKey index pos &&& 255#u64)
    let position' ← lift (UScalar.cast .Usize low)
    let opening ← aspis_r1_cost_probe.verifier.candidate.opening proof position'
    let leaf ← aspis_r1_cost_probe.verifier.candidate.batch_leaf (dig H) () tree opening
    leafInsertFlow { iter with i := iter.i+1 } idx vals d decoded leaf) = _
  simp only [lift, Bind.bind, bind_ok, hi, hp]
  rw [opening_refines proof pos position]
  split
  · simp only [bind_ok]
    rw [batch_leaf_refines]
    have hlen := openingSlice_length proof pos.val (by assumption)
    have hneed : openingNeed tree.val ≤ 832 := by
      unfold openingNeed
      split <;> (try split) <;> omega
    simp only [hlen, show openingNeed tree.val ≤ 832 from hneed, ↓reduceIte, bind_ok]
  · simp

#print axioms openingSlice_length
#print axioms merged_tree_body_key
end AspisRefine.Merkle
end
