import AspisCheckpointPlanRows59

/-! Forward use of the adopted item 33 array rows at the checkpoint root call. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix65
open Aeneas Aeneas.Std AspisX2
open AspisRefine.PoolHash59

theorem checkpoint_roots65 (eachRef : AspisContracts.CoreArraySliceOps.arrayEachRef59)
    (mapRow : AspisContracts.CoreArraySliceOps.arrayMapPool59)
    (ls : Array LaneState59 8#usize) :
    core.array.Array.each_ref ls = .ok ls ∧
    ∃ roots, core.array.Array.map
      pair_forest.plan_pair_forest_checkpoint_accounts_v1.closure.Insts.CoreOpsFunctionFnMutTupleShared0PoolV1PairForestLaneStateV1ArrayM318
      ls () = .ok roots ∧ roots.val = ls.val.map (fun x => x.tree.root) := by
  refine ⟨eachRef ls, ?_⟩
  have h := mapRow
    pair_forest.plan_pair_forest_checkpoint_accounts_v1.closure.Insts.CoreOpsFunctionFnMutTupleShared0PoolV1PairForestLaneStateV1ArrayM318 ls ()
  rw [mapList_roots59] at h
  simp only [bind_tc_eq, bind_ok] at h
  obtain ⟨roots, hm, hv⟩ := bind_ok_inv59 _ _ _ h
  exact ⟨roots, hm, Result.ok_injective hv⟩

#print axioms checkpoint_roots65
end AspisRefine.BorrowFix65
end
