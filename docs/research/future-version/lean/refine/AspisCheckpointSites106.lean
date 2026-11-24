import AspisCheckpointWriteFrame102
import AspisCheckpointHandler89

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix106
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.BorrowFix10
open AspisRefine.BorrowFix74 AspisRefine.BorrowFix102

/-- Runtime event identification and the two AccountWriteBoundary occurrences
for the program-owned zeroed checkpoint path. The source guard names the
actual plan and the successful reuse branch. -/
def AtSitesCk106 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (pool : solana_pubkey.Pubkey) (a : Fin 12 → solana_account_info.AccountInfo)
    (rent : solana_rent.Rent) (runtime : R) (root : Execution21) : Prop :=
  ∀ planned : pair_forest.PlannedPairForestCheckpointAccountsV1,
    pair_forest.plan_pair_forest_checkpoint_accounts_v1 pool (a 0) (checkpointLanes74 a) (a 9) = .ok (.Ok planned) →
    processor.plan_fresh_program_pda (a 9) pool planned.checkpoint 192#usize = .ok (.Ok processor.FreshPdaPreparationV1.ProgramOwnedZeroed) →
    pair_forest.process_pair_forest_checkpoint_with_runtime_v1 inst pool (checkpointTable74 a)
      (Array.to_slice checkpointWire74) rent runtime = .ok (.Ok (), runtime) →
    ∃ (ix : solana_instruction.Instruction) (b middle after : PhysicalAccountState),
      ix.program_id = pool ∧
      root = .call ix (checkpointTable74 a) [] b after true
        (.seq (.atom b middle) (.atom middle after)) ∧
      WriteAt10 (a 9) 0#usize 192#usize (Array.to_slice planned.checkpoint_image) b middle ∧
      WriteAt10 (a 0) 0#usize 384#usize (Array.to_slice planned.next_master_image) middle after

/-- Given the source write successes and their physical occurrences, the
reuse-path root has the planned images and preserves all other account data. -/
theorem checkpoint_sites_frame106 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (pool : solana_pubkey.Pubkey) (a : Fin 12 → solana_account_info.AccountInfo)
    (rent : solana_rent.Rent) (runtime : R) (root : Execution21)
    (planned : pair_forest.PlannedPairForestCheckpointAccountsV1)
    (plan : pair_forest.plan_pair_forest_checkpoint_accounts_v1 pool (a 0) (checkpointLanes74 a) (a 9) = .ok (.Ok planned))
    (fresh : processor.plan_fresh_program_pda (a 9) pool planned.checkpoint 192#usize = .ok (.Ok processor.FreshPdaPreparationV1.ProgramOwnedZeroed))
    (run : pair_forest.process_pair_forest_checkpoint_with_runtime_v1 inst pool (checkpointTable74 a)
      (Array.to_slice checkpointWire74) rent runtime = .ok (.Ok (), runtime))
    (sites : AtSitesCk106 inst pool a rent runtime root)
    (distinct : (a 0).key ≠ (a 9).key)
    (clen : (root.pre (a 9).key).copied_data.deref.val.length = 192)
    (mlen : (root.pre (a 0).key).copied_data.deref.val.length = 384)
    (cw : account_write.write_account_data_v1 (a 9) 0#usize 192#usize (Array.to_slice planned.checkpoint_image) = .ok (.Ok ()))
    (mw : account_write.write_account_data_v1 (a 0) 0#usize 384#usize (Array.to_slice planned.next_master_image) = .ok (.Ok ())) :
    (root.post (a 9).key).copied_data.deref.val = (Array.to_slice planned.checkpoint_image).val ∧
    (root.post (a 0).key).copied_data.deref.val = (Array.to_slice planned.next_master_image).val ∧
    ∀ key, key ≠ (a 9).key → key ≠ (a 0).key →
      (root.post key).copied_data = (root.pre key).copied_data := by
  obtain ⟨ix,b,middle,after,_,shape,cocc,mocc⟩ := sites planned plan fresh run
  have cl : (b (a 9).key).copied_data.deref.val.length = (192#usize).val := by simpa [shape, Execution21.pre] using clen
  have ml : (b (a 0).key).copied_data.deref.val.length = (384#usize).val := by simpa [shape, Execution21.pre] using mlen
  have frame := checkpoint_write_frame102 (a 9) (a 0) distinct 192#usize 384#usize
    (Array.to_slice planned.checkpoint_image) (Array.to_slice planned.next_master_image) b middle after
    cl ml (by simp) (by simp) cw mw cocc mocc
  simpa [shape, Execution21.pre, Execution21.post] using frame

#print axioms checkpoint_sites_frame106
end AspisRefine.BorrowFix106
end
