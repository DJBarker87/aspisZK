import AspisPoolHashLaneBridge3

/-! The prepare helper consumes append correctness and the fixed table's
previously compiled canonical success theorem. No comparison row is added. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash3
open Aeneas Aeneas.Std AspisX2
open AspisRefine.BorrowFix12 AspisRefine.PoolHash2

 theorem prepare_append_of_append3 (appendTarget : TreeAppendGoal12) : PrepareAppendGoal12 := by
  intro master laneId bump n oldRoot leaf frontier masterNonzero laneRange bound leafCanonical frontierCanonical
  obtain ⟨empty,emptySuccess,emptyCanonical⟩ := empty_roots_success
  refine ⟨empty,emptySuccess,?_⟩
  intro shape
  obtain ⟨next,append,success,index,leafIndex,sequence,root,rootCanonical,_,_,valid⟩ :=
    appendTarget n oldRoot leaf frontier empty bound leafCanonical frontierCanonical emptyCanonical shape
  have encode := lane_encode3 master laneId bump next empty masterNonzero laneRange (by omega) valid
  refine ⟨append,laneBytes3 master laneId bump next,?_,leafIndex,?_,?_⟩
  · unfold pair_forest.prepare_deposit_append_v1
    simp only [emptySuccess,success,encode,bind_ok,core.result.Result.map_err,
      core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq]
    dsimp only
    simp only [encode,bind_ok,core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq]
  · simpa only [sequence] using index
  · simpa only [root] using rootCanonical

#print axioms prepare_append_of_append3
end AspisRefine.PoolHash3
end
