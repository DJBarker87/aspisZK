import AspisMerkleSortedModel

/-! Focused Round 2 key-construction/sorting closure audit. This does not claim
that the duplicate-leaf or Merkle-level loops have been refined. -/
#print axioms AspisRefine.Merkle.insertion_loop
#print axioms AspisRefine.Merkle.insertion_extends_order
#print axioms AspisRefine.Merkle.insertPass_perm
#print axioms AspisRefine.Merkle.sorting_all_values
#print axioms AspisRefine.Merkle.merged_keys_values
#print axioms AspisRefine.Merkle.merged_keys_model
#print axioms AspisRefine.Merkle.merged_keys_positions
