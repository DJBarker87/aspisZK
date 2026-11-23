import AspisCheckpointPlanStage59
import contracts.CoreArraySliceOps_arrayEachRef59
import contracts.CoreArraySliceOps_arrayMapPool59

/-! Round 59, part 2c. The plan stage with the two array rows (hypotheses): the lane roots are the decoded lanes' tree roots, the global root is the three-level combination of those roots (`Global57`),
and the checkpoint value the instruction stores has `global_root = G`.

Hypotheses: `arrayEachRef59` (contracts/CoreArraySliceOps_arrayEachRef59.lean, DRAFT projection of the adopted Pool trust-map row CoreArraySliceOps, "members incl. new: array each_ref"; no Lean contract existed) and
`arrayMapPool59` (contracts/CoreArraySliceOps_arrayMapPool59.lean, the Pool-namespace copy of the adopted verifier-namespace contract `arrayMap`). Neither is an axiom or adopted by this round. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.PoolHash59
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.WP
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.PoolHash1 AspisRefine.PoolHash2 AspisRefine.PoolHash57

theorem mapList_roots59 (l : List LaneState59) :
    AspisContracts.CoreArraySliceOps.mapListPool59
      pair_forest.plan_pair_forest_checkpoint_accounts_v1.closure.Insts.CoreOpsFunctionFnMutTupleShared0PoolV1PairForestLaneStateV1ArrayM318
      l () = .ok (l.map (fun x => x.tree.root), ()) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [AspisContracts.CoreArraySliceOps.mapListPool59, ih,
      pair_forest.plan_pair_forest_checkpoint_accounts_v1.closure.Insts.CoreOpsFunctionFnMutTupleShared0PoolV1PairForestLaneStateV1ArrayM318,
      pair_forest.plan_pair_forest_checkpoint_accounts_v1.closure.Insts.CoreOpsFunctionFnMutTupleShared0PoolV1PairForestLaneStateV1ArrayM318.call_mut,
      bind_ok, List.map_cons]
    rfl

theorem roots_of_rows59 (eachRef : AspisContracts.CoreArraySliceOps.arrayEachRef59)
    (mapRow : AspisContracts.CoreArraySliceOps.arrayMapPool59)
    (ls a : Array LaneState59 8#usize) (roots : Array Digest12 8#usize)
    (hEach : core.array.Array.each_ref ls = .ok a)
    (hMap : core.array.Array.map
      pair_forest.plan_pair_forest_checkpoint_accounts_v1.closure.Insts.CoreOpsFunctionFnMutTupleShared0PoolV1PairForestLaneStateV1ArrayM318
      a () = .ok roots) :
    roots.val = ls.val.map (fun x => x.tree.root) := by
  have e := eachRef ls
  rw [hEach] at e
  have ha : a = ls := Result.ok_injective e
  subst ha
  have m := mapRow
    pair_forest.plan_pair_forest_checkpoint_accounts_v1.closure.Insts.CoreOpsFunctionFnMutTupleShared0PoolV1PairForestLaneStateV1ArrayM318
    a ()
  rw [hMap, mapList_roots59] at m
  simp only [bind_tc_eq, bind_ok] at m
  exact Result.ok_injective m

theorem plan_stage_rows59 (eachRef : AspisContracts.CoreArraySliceOps.arrayEachRef59)
    (mapRow : AspisContracts.CoreArraySliceOps.arrayMapPool59)
    (program : solana_pubkey.Pubkey) (master : solana_account_info.AccountInfo)
    (lanes : Slice solana_account_info.AccountInfo) (ck : solana_account_info.AccountInfo)
    (planned : pair_forest.PlannedPairForestCheckpointAccountsV1)
    (h : pair_forest.plan_pair_forest_checkpoint_accounts_v1 program master lanes ck = .ok (.Ok planned)) :
    ∃ (mv : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1) (ls : Array LaneState59 8#usize)
      (G : Digest12) (addr : solana_pubkey.Pubkey) (bump : U8)
      (plan : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestCheckpointPlanV1),
    pair_forest.decode_checkpoint_master_box_v1 program master = .ok (.Ok mv) ∧
    pair_forest.decode_checkpoint_lanes_box_v1 program master.key lanes = .ok (.Ok ls) ∧
    Global57 (fun i => (ls.val[i.val]'(by simp)).tree.root) G ∧
    aspis_statement.pool_v1.pair_forest_accounts.plan_pool_v1_pair_forest_checkpoint_v1 mv ls G bump = .ok (.Ok plan) ∧
    plan.checkpoint.global_root = G ∧ plan.checkpoint.bump = bump ∧
    plan.checkpoint.checkpoint_sequence = mv.next_checkpoint_sequence ∧ plan.checkpoint.master = mv.identity.pool ∧
    plan.next_master.has_checkpoint = true ∧
    pair_forest.pool_v1_pair_forest_checkpoint_address program master.key mv.next_checkpoint_sequence = .ok (addr, bump) ∧
    aspis_statement.pool_v1.pair_forest_accounts.encode_pool_v1_pair_forest_checkpoint_v1 plan.checkpoint =
      .ok (.Ok planned.checkpoint_image) ∧
    aspis_statement.pool_v1.pair_forest_accounts.encode_pool_v1_pair_forest_master_v1 plan.next_master =
      .ok (.Ok planned.next_master_image) ∧
    planned.master = master.key ∧ planned.checkpoint = addr := by
  obtain ⟨mv, ls, a, roots, G, addr, bump, plan, prep, _, hm, hl, hEach, hMap, hG, haddr, hplan, _, hnm, hck, hmk, hck', _⟩ :=
    plan_stage59 program master lanes ck planned h
  have hr := roots_of_rows59 eachRef mapRow ls a roots hEach hMap
  have glob := global_root_of_ok59 roots G hG
  have fe : (fun i : Fin 8 => roots.val[i.val]'(by simp)) = (fun i : Fin 8 => (ls.val[i.val]'(by simp)).tree.root) := by
    funext i
    simp only [hr, List.getElem_map]
  rw [fe] at glob
  obtain ⟨g1, b1, s1, m1, nm1, mst1⟩ := plan_checkpoint57 mv ls G bump plan hplan
  exact ⟨mv, ls, G, addr, bump, plan, hm, hl, glob, hplan, g1, b1, s1, m1, nm1, haddr, hck, hnm, hmk, hck'⟩

#print axioms mapList_roots59
#print axioms roots_of_rows59
#print axioms plan_stage_rows59
end AspisRefine.PoolHash59
end
