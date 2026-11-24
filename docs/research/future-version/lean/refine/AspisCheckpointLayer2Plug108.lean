import AspisCheckpointEndpoint107

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix108
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
open AspisRefine.BorrowFix74 AspisRefine.BorrowFix106 AspisRefine.BorrowFix107
open AspisRefine.Pool.VaultConfig.Sequence13

theorem checkpoint_layer2_plug108 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (pool : solana_pubkey.Pubkey) (a : Fin 12 → solana_account_info.AccountInfo)
    (rent : solana_rent.Rent) (runtime : R) (root : Execution21) (t : ObservedTransaction13)
    (planned : pair_forest.PlannedPairForestCheckpointAccountsV1)
    (masterImage : Array U8 384#usize) (checkpointImage : Array U8 192#usize)
    (mg cg : core.cell.Ref (Slice U8))
    (mr cr : core.result.Result (core.cell.Ref (Slice U8)) solana_program_error.ProgramError → Unit)
    (cells : PoolCellBytes)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cells)
    (entry : AspisContracts.EntryData cells (checkpointTable74 a) root)
    (obs : ObsWriteCk107 a planned masterImage checkpointImage mg cg mr cr)
    (plan : pair_forest.plan_pair_forest_checkpoint_accounts_v1 pool (a 0) (checkpointLanes74 a) (a 9) = .ok (.Ok planned))
    (fresh : processor.plan_fresh_program_pda (a 9) pool planned.checkpoint 192#usize = .ok (.Ok processor.FreshPdaPreparationV1.ProgramOwnedZeroed))
    (run : pair_forest.process_pair_forest_checkpoint_with_runtime_v1 inst pool (checkpointTable74 a)
      (Array.to_slice checkpointWire74) rent runtime = .ok (.Ok (), runtime))
    (sites : AtSitesCk106 inst pool a rent runtime root)
    (distinct : (a 0).key ≠ (a 9).key)
    (committed : t.1.committed = true)
    (rootEnumeration : t.1.instructions = t.2.map Prod.fst)
    (soleRoot : t.2.map Prod.fst = [root])
    (threading : Thread21 t.1.instructions t.1.entry t.1.tentative) :
    (t.1.after (a 9).key).copied_data.deref.val = (Array.to_slice planned.checkpoint_image).val ∧
    (t.1.after (a 0).key).copied_data.deref.val = (Array.to_slice planned.next_master_image).val ∧
    ∀ key, key ≠ (a 9).key → key ≠ (a 0).key →
      (t.1.after key).copied_data = (t.1.entry key).copied_data := by
  have frame := checkpoint_observed_frame107 inst pool a rent runtime root planned masterImage checkpointImage
    mg cg mr cr cells carried entry obs plan fresh run sites distinct
  obtain ⟨pre, post⟩ := checkpoint_endpoint107 root t committed rootEnumeration soleRoot threading
  simpa only [pre, post] using frame

#print axioms checkpoint_layer2_plug108
end AspisRefine.BorrowFix108
end
