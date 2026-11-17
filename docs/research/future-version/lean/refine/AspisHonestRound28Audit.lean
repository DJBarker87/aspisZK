import AspisHonestSparseBudget
import AspisHonestSparseInPlace
import AspisHonestSparseIndices
import AspisHonestSparseLeaves
import AspisHonestSparseLevel
import AspisHonestSparseLevels
import AspisHonestSparseRoot
import AspisHonestSparseTree

set_option pp.universes true

#check @AspisRefine.HonestSparseBudget.length_bound
#print axioms AspisRefine.HonestSparseBudget.length_bound

#check @AspisRefine.HonestSparseBudget.full_bound
#print axioms AspisRefine.HonestSparseBudget.full_bound

#check @AspisRefine.HonestSparseBudget.split_bound
#print axioms AspisRefine.HonestSparseBudget.split_bound

#check @AspisRefine.HonestSparseBudget.capacity296
#print axioms AspisRefine.HonestSparseBudget.capacity296

#check @AspisRefine.HonestSparseBudget.nodeCount_add
#print axioms AspisRefine.HonestSparseBudget.nodeCount_add

#check @AspisRefine.HonestSparseBudget.nodeCount_singleton
#print axioms AspisRefine.HonestSparseBudget.nodeCount_singleton

#check @AspisRefine.HonestSparseBudget.capacity254
#print axioms AspisRefine.HonestSparseBudget.capacity254

#check @AspisRefine.HonestSparseInPlace.honest_inPlace
#print axioms AspisRefine.HonestSparseInPlace.honest_inPlace

#check @AspisRefine.HonestSparseInPlace.honest_padded
#print axioms AspisRefine.HonestSparseInPlace.honest_padded

#check @AspisRefine.HonestSparseInPlace.honest_capacity296
#print axioms AspisRefine.HonestSparseInPlace.honest_capacity296

#check @AspisRefine.HonestSparseInPlace.honest_capacity254
#print axioms AspisRefine.HonestSparseInPlace.honest_capacity254

#check @AspisRefine.HonestSparseIndices.count_shape
#print axioms AspisRefine.HonestSparseIndices.count_shape

#check @AspisRefine.HonestSparseIndices.count_sorted
#print axioms AspisRefine.HonestSparseIndices.count_sorted

#check @AspisRefine.HonestSparseIndices.count_conservation
#print axioms AspisRefine.HonestSparseIndices.count_conservation

#check @AspisRefine.HonestSparseLeaves.hashLeaves_forward
#print axioms AspisRefine.HonestSparseLeaves.hashLeaves_forward

#check @AspisRefine.HonestSparseLevel.state_prefix
#print axioms AspisRefine.HonestSparseLevel.state_prefix

#check @AspisRefine.HonestSparseLevel.run_construct
#print axioms AspisRefine.HonestSparseLevel.run_construct

#check @AspisRefine.HonestSparseLevel.indices
#print axioms AspisRefine.HonestSparseLevel.indices

#check @AspisRefine.HonestSparseLevels.run_construct
#print axioms AspisRefine.HonestSparseLevels.run_construct

#check @AspisRefine.HonestSparseLevels.bytes_length
#print axioms AspisRefine.HonestSparseLevels.bytes_length

#check @AspisRefine.HonestSparseLevels.padded_length
#print axioms AspisRefine.HonestSparseLevels.padded_length

#check @AspisRefine.HonestSparseLevels.padded_parts
#print axioms AspisRefine.HonestSparseLevels.padded_parts

#check @AspisRefine.HonestSparseRoot.frontier_root
#print axioms AspisRefine.HonestSparseRoot.frontier_root

#check @AspisRefine.HonestSparseRoot.construct_root
#print axioms AspisRefine.HonestSparseRoot.construct_root

#check @AspisRefine.HonestSparseRoot.construct_length
#print axioms AspisRefine.HonestSparseRoot.construct_length

#check @AspisRefine.HonestSparseRoot.run_construct
#print axioms AspisRefine.HonestSparseRoot.run_construct

#check @AspisRefine.HonestSparseRoot.honest_root
#print axioms AspisRefine.HonestSparseRoot.honest_root

#check @AspisRefine.HonestSparseTree.live_indices
#print axioms AspisRefine.HonestSparseTree.live_indices

#check @AspisRefine.HonestSparseTree.parent
#print axioms AspisRefine.HonestSparseTree.parent

#check @AspisRefine.HonestSparseTree.level_tree
#print axioms AspisRefine.HonestSparseTree.level_tree
