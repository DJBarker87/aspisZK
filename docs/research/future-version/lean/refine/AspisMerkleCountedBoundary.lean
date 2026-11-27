import AspisMerkleRootFinish
import AspisMerkleValidation

/-! Literal validation/traversal/root factorisation of verify_counting_merged. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Merkle
open Aeneas Aeneas.Std AspisX1
open AspisV8R19.SourceDuplexStep

def indicesPrefix (idx : Indices) (n : Usize) : Slice U32 :=
  Slice.from (idx.val.take n.val) (by
    have h := List.length_take_le n.val idx.val
    scalar_tac)

theorem indices_prefix_read (idx : Indices) (n : Usize) (bound : n.val ≤ 22) :
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice U32)) idx {«end» := n} =
      .ok (indicesPrefix idx n) := by
  simp [core.array.Array.index, core.ops.index.IndexSlice,
    core.slice.index.Slice.index, core.slice.index.SliceIndexRangeToUsizeSlice.index,
    Array.to_slice, UScalar.le_equiv, idx.property, bound, indicesPrefix]

theorem livePrefix_indices (idx : Indices) (val : Digests) (n : Usize) (bound : n.val ≤ 22) :
    (livePrefix idx val n.val).map Prod.fst = (indicesPrefix idx n).val.map UScalar.val := by
  apply List.ext_getElem
  · simp [livePrefix, indicesPrefix, idx.property, val.property, Nat.min_eq_left bound]
  · intro j hj hk
    have jn : j < n.val := by
      simpa [livePrefix, idx.property, val.property, Nat.min_eq_left bound] using hj
    simp [livePrefix, indicesPrefix, List.getElem_zip, jn,
      idx.property, val.property, Nat.min_eq_left bound]

def scratchDigests : Digests := Array.repeat 22#usize (Array.repeat 32#usize 0#u8)

theorem verify_counting_factor (H : Oracle) (root : DigestBytes) (idx : Indices)
    (val : Digests) (n : Usize) (slot : Slice U8) :
    aspis_r1_cost_probe.multiproof.verify_counting_merged (dig H) () root idx val n slot = (do
      if n = 0#usize then
        .ok (aspis_r1_cost_probe.multiproof.Counted.Malformed,idx,val)
      else if n > aspis_r1_cost_probe.multiproof.MAX_MERGED then
        .ok (aspis_r1_cost_probe.multiproof.Counted.Malformed,idx,val)
      else
        let indices ← core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeToUsizeSlice U32)) idx {«end» := n}
        let good ← aspis_r1_cost_probe.multiproof.well_formed_merged indices
        if good then
          let (idx',val',n',used,short) ←
            aspis_r1_cost_probe.multiproof.verify_counting_merged_loop
              (dig H) () idx val n slot scratchDigests 0#usize false 0#i32
          if short then .ok (aspis_r1_cost_probe.multiproof.Counted.Short,idx',val')
          else rootFinish root idx' val' n' used
        else .ok (aspis_r1_cost_probe.multiproof.Counted.Malformed,idx,val)) := by
  unfold aspis_r1_cost_probe.multiproof.verify_counting_merged rootFinish scratchDigests
  rfl

#print axioms indices_prefix_read
#print axioms livePrefix_indices
#print axioms verify_counting_factor
end AspisRefine.Merkle
end
