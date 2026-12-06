import AspisPoolHashChainCertified3
import AspisPoolHashBadAppend3

/-! The unrestricted append target is false on its stated canonical domain. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash3
open AspisRefine.BorrowFix12 AspisRefine.PoolHash3.Cert

theorem unrestricted_tree_append_false3 : ¬TreeAppendGoal12 :=
  tree_append_false_of_cells3 chain3 bad_root3 (fun i hi => chain_canonical3 i (by omega))
    (fun i hi => checked_chain_nat3 i (by omega)) checked_mixed_cell3 checked_root_different3

#print axioms unrestricted_tree_append_false3
end AspisRefine.PoolHash3
end
