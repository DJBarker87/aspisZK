import AspisMerkleLeaves
import AspisMerkleKeys
import AspisMerkleBuffers
import AspisMerkleSiblingRead
import AspisMerkleNodes
import AspisMerkleCounting

/-! Import and axioms audit of the delivered helper closure only.
The emitted merged-multiproof verdict/root refinement is NOT established. -/

#print axioms AspisRefine.Merkle.batch_leaf_model_deployed
#print axioms AspisRefine.Merkle.batch_leaf_model
#print axioms AspisRefine.Merkle.batch_leaf_deployed_refines
#print axioms AspisRefine.Merkle.batchInput_prefix
#print axioms AspisRefine.Merkle.batch_leaf_refines
#print axioms AspisRefine.Merkle.private_leaf_refines
#print axioms AspisRefine.Merkle.private_leaf_deployed_refines
#print axioms AspisRefine.Merkle.batchInput_model
#print axioms AspisRefine.Merkle.key_index
#print axioms AspisRefine.Merkle.key_position
#print axioms AspisRefine.Merkle.key_shift_no_wrap
#print axioms AspisRefine.Merkle.packKey_val
#print axioms AspisRefine.Merkle.packKey_order
#print axioms AspisRefine.Merkle.sibling_test
#print axioms AspisRefine.Merkle.write_preserves_unread
#print axioms AspisRefine.Merkle.write_preserves_suffix
#print axioms AspisRefine.Merkle.write_appends_prefix
#print axioms AspisRefine.Merkle.read_step_no_wrap
#print axioms AspisRefine.Merkle.pair_step_no_wrap
#print axioms AspisRefine.Merkle.sibling_read_no_wrap
#print axioms AspisRefine.Merkle.nodeBytes_children
#print axioms AspisRefine.Merkle.parent_frame
#print axioms AspisRefine.Merkle.parent_refines
#print axioms AspisRefine.Merkle.parent_deployed_refines
#print axioms AspisRefine.Merkle.runLevel_available
#print axioms AspisRefine.Merkle.runLevels_available
#print axioms AspisRefine.Merkle.runLevels_exact_bytes
#print axioms AspisRefine.Merkle.runLevels_count
#print axioms AspisRefine.Merkle.runLevel_count
#print axioms AspisRefine.Merkle.countLevel_nil
#print axioms AspisRefine.Merkle.countLevel_bounds
#print axioms AspisRefine.Merkle.countLevel_accounting
#print axioms AspisRefine.Merkle.nodeCount_bound
#print axioms AspisRefine.Merkle.merged_sibling_bound
