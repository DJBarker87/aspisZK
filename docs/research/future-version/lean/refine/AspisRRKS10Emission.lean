import ProverAspis.Funs

/-! Constants in the item-29 node-tag extraction. -/
namespace AspisRR.RoundKS10
open Aeneas Aeneas.Std

theorem emitted_node_tag : ProverAspis.multiproof.BINARY_NODE_TAG = 18#u8 := by
  unfold ProverAspis.multiproof.BINARY_NODE_TAG
  rfl

theorem emitted_node_separator : ProverAspis.multiproof.BINARY_NODE_SEP = 255#u8 := by
  unfold ProverAspis.multiproof.BINARY_NODE_SEP
  rfl

def parts (left right : Aeneas.Std.Array Std.U8 32#usize) : Slice (Slice Std.U8) :=
  Array.to_slice (Array.make 4#usize [
    Array.to_slice (Array.make 1#usize [18#u8]),
    Array.to_slice left,
    Array.to_slice (Array.make 1#usize [255#u8]),
    Array.to_slice right])

theorem binary_parent_parts {H : Type} (d : ProverAspis.aspis_core.digest.Digest32 H)
    (hash : H) (left right : Aeneas.Std.Array Std.U8 32#usize) :
    ProverAspis.multiproof.binary_parent d hash left right = d.digest hash (parts left right) := by
  simp [ProverAspis.multiproof.binary_parent, parts, emitted_node_tag, emitted_node_separator, lift]

theorem parts_bytes (left right : Aeneas.Std.Array Std.U8 32#usize) :
    ((parts left right).val.map Slice.val).flatten =
      [18#u8] ++ left.val ++ [255#u8] ++ right.val := by
  simp [parts, Array.val_to_slice, Array.make]

#print axioms parts_bytes
#print axioms binary_parent_parts
#print axioms emitted_node_tag
#print axioms emitted_node_separator
end AspisRR.RoundKS10
