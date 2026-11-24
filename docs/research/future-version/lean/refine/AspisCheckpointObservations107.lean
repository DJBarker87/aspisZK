import AspisCheckpointSites106
import AspisCheckpointEntryCells104
import AspisCheckpointTableViews74

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix107
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
open AspisRefine.BorrowFix74 AspisRefine.BorrowFix104 AspisRefine.BorrowFix106

/-- Reads at the invocation's entry cells and the two writes at its planned images. -/
def ObsWriteCk107 (a : Fin 12 → solana_account_info.AccountInfo)
    (planned : pair_forest.PlannedPairForestCheckpointAccountsV1)
    (masterImage : Array U8 384#usize) (checkpointImage : Array U8 192#usize)
    (mg cg : core.cell.Ref (Slice U8))
    (mr cr : core.result.Result (core.cell.Ref (Slice U8)) solana_program_error.ProgramError → Unit) : Prop :=
  solana_account_info.AccountInfo.try_borrow_data (a 0) = .ok (.Ok mg,mr) ∧
  core.cell.Ref.Insts.CoreOpsDerefDeref.deref mg = .ok (Array.to_slice masterImage) ∧
  solana_account_info.AccountInfo.try_borrow_data (a 9) = .ok (.Ok cg,cr) ∧
  core.cell.Ref.Insts.CoreOpsDerefDeref.deref cg = .ok (Array.to_slice checkpointImage) ∧
  account_write.write_account_data_v1 (a 9) 0#usize 192#usize (Array.to_slice planned.checkpoint_image) = .ok (.Ok ()) ∧
  account_write.write_account_data_v1 (a 0) 0#usize 384#usize (Array.to_slice planned.next_master_image) = .ok (.Ok ())

/-- The two entry reads supply the physical lengths required by the ordered
write frame. Site occurrence and source success remain separate premises. -/
theorem checkpoint_observed_frame107 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (pool : solana_pubkey.Pubkey) (a : Fin 12 → solana_account_info.AccountInfo)
    (rent : solana_rent.Rent) (runtime : R) (root : Execution21)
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
    (distinct : (a 0).key ≠ (a 9).key) :
    (root.post (a 9).key).copied_data.deref.val = (Array.to_slice planned.checkpoint_image).val ∧
    (root.post (a 0).key).copied_data.deref.val = (Array.to_slice planned.next_master_image).val ∧
    ∀ key, key ≠ (a 9).key → key ≠ (a 0).key →
      (root.post key).copied_data = (root.pre key).copied_data := by
  obtain ⟨mb,mr',cb,cr',cw,mw⟩ := obs
  have views := checkpoint_table_views74 a
  have me := checkpoint_entry_cell104 cells (checkpointTable74 a) root _ (a 0) mg mr
    (Array.to_slice masterImage) carried entry views.1 mb mr'
  have ce := checkpoint_entry_cell104 cells (checkpointTable74 a) root _ (a 9) cg cr
    (Array.to_slice checkpointImage) carried entry views.2.1 cb cr'
  have ml : (root.pre (a 0).key).copied_data.deref.val.length = 384 := by
    rw [← me]; simp
  have cl : (root.pre (a 9).key).copied_data.deref.val.length = 192 := by
    rw [← ce]; simp
  exact checkpoint_sites_frame106 inst pool a rent runtime root planned plan fresh run sites distinct cl ml cw mw

#print axioms checkpoint_observed_frame107
end AspisRefine.BorrowFix107
end
