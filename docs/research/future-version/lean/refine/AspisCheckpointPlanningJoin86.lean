import AspisCheckpointAccountPlan82

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix86
open Aeneas Aeneas.Std AspisX2 AspisRefine.PoolHash3 AspisRefine.PoolHash59
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix12 AspisRefine.BorrowFix82
open aspis_statement.pool_v1.pair_forest_accounts

theorem checkpoint_planning_join86
    (fixed : Fixed10) (asRef : AspisContracts.SdkTypeModels.poolAsRef10)
    (program : solana_pubkey.Pubkey) (master ck : solana_account_info.AccountInfo)
    (accounts : Slice solana_account_info.AccountInfo)
    (id : aspis_statement.pool_v1.format.PoolIdentityV1)
    (registry authority binding : Array U8 32#usize) (bump : U8)
    (lanes : Array LaneState59 8#usize) (roots : Array Digest12 8#usize) (cbump : U8)
    (mb : Array U8 32#usize) (guard : core.cell.Ref (Slice U8))
    (release : core.result.Result (core.cell.Ref (Slice U8)) solana_program_error.ProgramError → Unit)
    (len : Slice.len accounts = 8#usize)
    (noalias : pair_forest.require_alias_free master accounts ck = .ok (.Ok ()))
    (hm : pair_forest.decode_checkpoint_master_box_v1 program master = .ok (.Ok (masterValue3 id registry authority binding bump)))
    (hl : pair_forest.decode_checkpoint_lanes_box_v1 program master.key accounts = .ok (.Ok lanes))
    (each : core.array.Array.each_ref lanes = .ok lanes)
    (map : core.array.Array.map pair_forest.plan_pair_forest_checkpoint_accounts_v1.closure.Insts.CoreOpsFunctionFnMutTupleShared0PoolV1PairForestLaneStateV1ArrayM318 lanes () = .ok roots)
    (nonzero : ∀ bytes ∈ [id.pool,id.asset_mint,id.token_program,id.deployment_domain,registry,authority,binding], bytes.val ≠ List.replicate 32 (0#u8))
    (canonical : CanonicalNodes12 roots)
    (lane_master : ∀ i : Fin 8, (lanes.val[i.val]'(by simp)).master = id.pool)
    (lane_order : ∀ i : Fin 8, core.convert.num.FromUsizeU8.from (lanes.val[i.val]'(by simp)).lane_id = UScalar.ofNat i.val (by scalar_tac))
    (lane_bound : ∀ i : Fin 8, (lanes.val[i.val]'(by simp)).tree.next_leaf_index ≤ 1048576#u64)
    (bytes : solana_pubkey.Pubkey.to_bytes master.key = .ok mb)
    (find : solana_pubkey.Pubkey.find_program_address
      (Array.to_slice (Array.make 3#usize [pair_forest.POOL_V1_PAIR_FOREST_CHECKPOINT_SEED,
        Array.to_slice mb, Array.to_slice (core.num.U64.to_le_bytes 0#u64)])) program = .ok (ck.key, cbump))
    (owner : ck.owner = program) (writable : ck.is_writable = true)
    (executable : ck.executable = false) (signer : ck.is_signer = false)
    (borrow : solana_account_info.AccountInfo.try_borrow_data ck = .ok (.Ok guard, release))
    (read : core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard = .ok (Array.to_slice (zeroBytes3 192#usize))) :
    ∃ root plan mi ci planned,
      plan_pool_v1_pair_forest_checkpoint_v1 (masterValue3 id registry authority binding bump) lanes root cbump = .ok (.Ok plan) ∧
      encode_pool_v1_pair_forest_master_v1 plan.next_master = .ok (.Ok mi) ∧
      encode_pool_v1_pair_forest_checkpoint_v1 plan.checkpoint = .ok (.Ok ci) ∧
      pair_forest.plan_pair_forest_checkpoint_accounts_v1 program master accounts ck = .ok (.Ok planned) ∧
      planned.next_master_image = mi ∧ planned.checkpoint_image = ci ∧ planned.checkpoint = ck.key := by
  obtain ⟨root, plan, mi, ci, global, pure, em, ec⟩ :=
    checkpoint_global_plan82 id registry authority binding bump lanes roots cbump nonzero canonical lane_master lane_order lane_bound
  obtain ⟨addr, fresh⟩ := checkpoint_address_reuse82 fixed asRef program master.key mb ck cbump guard release bytes find owner writable executable signer borrow read
  have addr' : pair_forest.pool_v1_pair_forest_checkpoint_address program master.key (masterValue3 id registry authority binding bump).next_checkpoint_sequence = .ok (ck.key,cbump) := by
    simpa [masterValue3] using addr
  obtain ⟨planned, hp, _, hck, _, hmi, hci⟩ := checkpoint_account_plan82 program master ck accounts (masterValue3 id registry authority binding bump) lanes lanes roots root cbump plan mi ci len noalias hm hl each map global addr' pure fresh em ec
  exact ⟨root, plan, mi, ci, planned, pure, em, ec, hp, hmi, hci, hck⟩

#print axioms checkpoint_planning_join86
end AspisRefine.BorrowFix86
end
