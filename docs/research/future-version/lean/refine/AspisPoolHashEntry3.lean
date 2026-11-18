import AspisPoolHashValidate3
import AspisPoolHashLaneCounter3

/-! The first-append codec closes without an empty-root recurrence premise:
its append and validation reconstructions both start at level zero. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash3
open Aeneas Aeneas.Std AspisX2
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.PoolHash1 AspisRefine.PoolHash2
open aspis_statement.pool_v1.incremental_merkle

 theorem first_frontier_shape3 (frontier : Frontier12) (empty : EmptyRoots12) (leaf : Digest12)
    (shape : FrontierShape12 (0#u64) frontier empty) :
    FrontierShape12 (1#u64) (Aeneas.Std.Array.set frontier (0#usize) leaf) empty := by
  intro i zero
  have nonzero : i.val ≠ 0 := by intro eq; simp [eq] at zero
  have old := shape i (by simp)
  simpa only [Array.set_val_eq,UScalar.ofNatCore_val_eq,List.getElem?_set_ne (Ne.symm nonzero)] using old

 theorem entry_lane_codec3 : EntryLaneCodecGoal12 := by
  intro row master laneId bump leaf masterNonzero laneRange leafCanonical
  obtain ⟨empty,emptySuccess,emptyCanonical⟩ := empty_roots_success
  let frontier : Frontier12 := Array.make 20#usize (empty.val.take 20) (by simp)
  have fc : CanonicalNodes12 frontier := by
    intro x hx
    have member : x ∈ empty.val.take 20 := by simpa only [frontier,Array.make_val] using hx
    exact emptyCanonical x (List.mem_of_mem_take member)
  have fs : FrontierShape12 (0#u64) frontier empty := by
    intro i _
    simp [frontier,show i.val < 20 from i.isLt]
  obtain ⟨root,append,appendSuccess,rootCanonical,frontierCanonical,reconstruction⟩ :=
    first_append3 (Array.repeat 8#usize (0#u32)) leaf frontier empty fc emptyCanonical leafCanonical
  let tree : Tree12 := ⟨1#u64,root,Aeneas.Std.Array.set frontier (0#usize) leaf⟩
  have shape : FrontierShape12 tree.next_leaf_index tree.frontier empty := first_frontier_shape3 frontier empty leaf fs
  have reconstructed : IncrementalMerkleTreeV1.reconstruct_nonfull_root_from_level tree empty (0#usize) = .ok (.Ok root) :=
    (reconstruct_root_irrelevant3 (1#u64) root (Array.repeat 8#usize (0#u32)) tree.frontier empty (0#usize)).trans reconstruction
  have valid := validate_reconstructed3 tree.next_leaf_index root tree.frontier empty
    (by scalar_tac) (by scalar_tac) shape reconstructed
  refine ⟨empty,tree,append,laneBytes3 master laneId bump tree,emptySuccess,appendSuccess,
    rfl,rootCanonical,frontierCanonical,shape,?_,?_,lane_counter_image3 master laneId bump tree rfl⟩
  · exact lane_encode3 master laneId bump tree empty masterNonzero laneRange (by scalar_tac) valid
  · exact lane_decode3 row master laneId bump tree empty masterNonzero laneRange (by scalar_tac)
      rootCanonical frontierCanonical valid

#print axioms first_frontier_shape3
#print axioms entry_lane_codec3
end AspisRefine.PoolHash3
end
