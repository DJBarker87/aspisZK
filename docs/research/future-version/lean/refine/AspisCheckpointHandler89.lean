import AspisCheckpointAlias78
import AspisCheckpointPayer75
import AspisCheckpointFresh79

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix89
open Aeneas Aeneas.Std AspisX2 AspisRefine.BorrowFix74

/-- Control-flow composition, conditional on the separately established stage results. -/
theorem checkpoint_handler89 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program : solana_pubkey.Pubkey) (a : Fin 12 → solana_account_info.AccountInfo)
    (rent : solana_rent.Rent) (runtime : R)
    (planned : pair_forest.PlannedPairForestCheckpointAccountsV1)
    (row : AspisContracts.CoreArraySliceOps.poolSharedSliceArrayNe74)
    (unique : Function.Injective (fun i => (a i).key))
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes)
    (payer : processor.require_payer_and_system_program (a 10) (a 11) = .ok (.Ok ()))
    (plan : pair_forest.plan_pair_forest_checkpoint_accounts_v1 program (a 0) (checkpointLanes74 a) (a 9) = .ok (.Ok planned))
    (fresh : processor.plan_fresh_program_pda (a 9) program planned.checkpoint 192#usize = .ok (.Ok processor.FreshPdaPreparationV1.ProgramOwnedZeroed))
    (zeroed : pair_forest.checkpoint_zeroed_data_len_v1 program (a 9) none rent = .ok (.Ok 192#usize))
    (writes : pair_forest.write_checkpoint_accounts_v1 (a 9) (a 0) 192#usize planned.checkpoint_image planned.next_master_image = .ok (.Ok ())) :
    pair_forest.process_pair_forest_checkpoint_with_runtime_v1 inst program (checkpointTable74 a)
      (Array.to_slice checkpointWire74) rent runtime = .ok (.Ok (), runtime) := by
  have wire := checkpoint_wire_decodes74 row
  have count := checkpoint_table_count74 a
  have uniq := checkpoint_table_unique74 a unique eqRow bytesRow
  obtain ⟨v0,v9,v10,v11,vs⟩ := checkpoint_table_views74 a
  have reuse := AspisRefine.BorrowFix77.checkpoint_reuse77 inst program (checkpointTable74 a) planned runtime
  have add : Usize.wrapping_add 1#usize 8#usize = 9#usize := AspisRefine.Pool.usize_add_eq _ _ _ (by decide)
  simp only [pair_forest.process_pair_forest_checkpoint_with_runtime_v1, wire, count, uniq,
    bind_ok, core.result.Result.Insts.CoreOpsTry.branch, v0,
    pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX,
    aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_COUNT,
    add, lift, vs, v9, v10, v11, payer, plan,
    aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES,
    fresh, reuse]
  simp [zeroed, writes, bind_ok]

#print axioms checkpoint_handler89
end AspisRefine.BorrowFix89
end
