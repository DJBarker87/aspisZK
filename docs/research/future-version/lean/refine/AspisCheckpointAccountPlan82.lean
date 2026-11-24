import AspisCheckpointGlobalPlan82
import AspisCheckpointAddress82
import AspisCheckpointDecoderRoots73
import AspisCheckpointAlias78

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix82
open Aeneas Aeneas.Std AspisX2 AspisRefine.PoolHash59 AspisRefine.BorrowFix12
open aspis_statement.pool_v1.pair_forest_accounts

theorem checkpoint_account_plan82
    (program : solana_pubkey.Pubkey) (master ck : solana_account_info.AccountInfo)
    (accounts : Slice solana_account_info.AccountInfo)
    (mv : PoolV1PairForestMasterV1) (lanes a : Array LaneState59 8#usize)
    (roots : Array Digest12 8#usize) (root : Digest12) (bump : U8)
    (plan : PoolV1PairForestCheckpointPlanV1) (mi : Array U8 384#usize) (ci : Array U8 192#usize)
    (len : Slice.len accounts = 8#usize)
    (noalias : pair_forest.require_alias_free master accounts ck = .ok (.Ok ()))
    (hm : pair_forest.decode_checkpoint_master_box_v1 program master = .ok (.Ok mv))
    (hl : pair_forest.decode_checkpoint_lanes_box_v1 program master.key accounts = .ok (.Ok lanes))
    (each : core.array.Array.each_ref lanes = .ok a)
    (map : core.array.Array.map pair_forest.plan_pair_forest_checkpoint_accounts_v1.closure.Insts.CoreOpsFunctionFnMutTupleShared0PoolV1PairForestLaneStateV1ArrayM318 a () = .ok roots)
    (global : pair_forest.pool_v1_pair_forest_global_root_v1 roots = .ok root)
    (addr : pair_forest.pool_v1_pair_forest_checkpoint_address program master.key mv.next_checkpoint_sequence = .ok (ck.key,bump))
    (pure : plan_pool_v1_pair_forest_checkpoint_v1 mv lanes root bump = .ok (.Ok plan))
    (fresh : processor.plan_fresh_program_pda ck program ck.key 192#usize = .ok (.Ok processor.FreshPdaPreparationV1.ProgramOwnedZeroed))
    (em : encode_pool_v1_pair_forest_master_v1 plan.next_master = .ok (.Ok mi))
    (ec : encode_pool_v1_pair_forest_checkpoint_v1 plan.checkpoint = .ok (.Ok ci)) :
    ∃ planned, pair_forest.plan_pair_forest_checkpoint_accounts_v1 program master accounts ck = .ok (.Ok planned) ∧
      planned.master = master.key ∧ planned.checkpoint = ck.key ∧ planned.lane_sequences = plan.checkpoint.lane_sequences ∧
      planned.next_master_image = mi ∧ planned.checkpoint_image = ci := by
  unfold pair_forest.plan_pair_forest_checkpoint_accounts_v1
  simp only [len, POOL_V1_PAIR_FOREST_LANE_COUNT, bne_self_eq_false, Bool.false_eq_true, ite_false,
    noalias, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, hm, hl, each, map, global, addr,
    pure, core.result.Result.map_err, fresh, POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES, em, ec, bind_tc_eq]
  refine ⟨⟨master.key, ck.key, plan.checkpoint.lane_sequences, mi, ci⟩, ?_, rfl, rfl, rfl, rfl, rfl⟩
  simp [pure, fresh, em, ec, core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq]

#print axioms checkpoint_account_plan82
end AspisRefine.BorrowFix82
end
