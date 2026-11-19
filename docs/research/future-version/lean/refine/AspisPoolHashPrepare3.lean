import AspisPoolHashChainCertified3

/-! The exact prepare helper uses the emitted fixed table. -/
set_option autoImplicit false
namespace AspisRefine.PoolHash3
open AspisRefine.BorrowFix12

theorem prepare_append3 : PrepareAppendGoal12 :=
  prepare_append_of_coherent_table3 fixed_pair_empty_chain3

#print axioms prepare_append3
end AspisRefine.PoolHash3
