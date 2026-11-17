import AspisVaultWriteLogRanges6
import AspisVaultWriteOwnership6
import AspisStateHandlerLogs5

noncomputable section
namespace AspisRefine.Pool.VaultConfig.Write6
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool Logged28 Combined30
open AspisRefine.State.Log5
open aspis_statement.pool_v1.pair_forest_accounts

theorem checkpoint_planned_master_owner (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (program : solana_pubkey.Pubkey) (ma ca : solana_account_info.AccountInfo)
    (lanes : Slice solana_account_info.AccountInfo)
    (plan : pair_forest.PlannedPairForestCheckpointAccountsV1)
    (h : pair_forest.plan_pair_forest_checkpoint_accounts_v1 program ma lanes ca = .ok (.Ok plan)) :
    ma.owner = program := by
  unfold pair_forest.plan_pair_forest_checkpoint_accounts_v1 at h
  trace_steps h
  all_goals
    have decoded : ∃ master, pair_forest.decode_checkpoint_master_box_v1 program ma = .ok (.Ok master) := by exact ⟨_,by assumption⟩
    obtain ⟨master,decoded⟩ := decoded
    unfold pair_forest.decode_checkpoint_master_box_v1 at decoded
    trace_steps decoded
    all_goals exact decoded_master_owner eqRow program ma true _ (by assumption)

/-- Every successful COMPUTED AS8C log consists of Pool calls followed by
exactly the checkpoint and master WRITE. Original input owners and both
source range guards are derived, not assumed. -/
theorem checkpoint_source_facts {R : Type}
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (inst : processor.PoolCpiRuntimeV1 R) (program system : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (rent : solana_rent.Rent) (r s : R) (out : List (Entry R))
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (h : checkpointTrace inst program accounts data rent r [] = .ok ((.Ok (),s),out)) :
    ∃ (ma ca : solana_account_info.AccountInfo) (cs ms : Usize)
      (ci : Array U8 192#usize) (mi : Array U8 384#usize) (pre : List (CallRecord R)),
      Slice.index_usize accounts pair_forest.FOREST_MASTER_ACCOUNT_INDEX = .ok ma ∧
      Slice.index_usize accounts pair_forest.FOREST_MINT_OR_CHECKPOINT_ACCOUNT_INDEX = .ok ca ∧
      ma.owner = program ∧ (ca.owner = program ∨ ca.owner = system) ∧
      pair_forest.account_data_len_v1 ma = .ok (.Ok ms) ∧
      Checked cs 0#usize POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES (Array.to_slice ci) ∧
      Checked ms 0#usize POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES (Array.to_slice mi) ∧
      out = pre.map Entry.pool ++ [
        .WRITE ca 0#usize POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES (Array.to_slice ci) (.Ok ()),
        .WRITE ma 0#usize POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES (Array.to_slice mi) (.Ok ())] ∧
      account_write.write_account_data_v1 ca 0#usize POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES
        (Array.to_slice ci) = .ok (.Ok ()) ∧
      account_write.write_account_data_v1 ma 0#usize POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES
        (Array.to_slice mi) = .ok (.Ok ()) := by
  unfold checkpointTrace at h
  trace_steps h
  all_goals
    try casesm* _ × _
    trace_steps h
    have he := Result.ok_injective h
    try casesm* _ × _
    cases he
    try casesm* Unit
    simp only [Aeneas.Std.lift,Result.ok.injEq] at *
    subst_vars
    have writeCall : ∃ ca ma cs ci mi initial,
        checkpointWrites ca ma cs ci mi initial = .ok (.Ok (),out) := by exact ⟨_,_,_,_,_,_,by assumption⟩
    obtain ⟨ca,ma,cs,ci,mi,initial,writeCall⟩ := writeCall
    obtain ⟨ms,readMaster,fitC,fitM,wc,wm,writes⟩ := checkpoint_suffix ca ma cs ci mi initial out writeCall
    have creation : ∃ planned prep runtime after created,
        create_checkpoint_account_if_needed_v1Trace inst program accounts planned prep runtime [] =
          .ok ((.Ok created,after),initial) := by exact ⟨_,_,_,_,_,by assumption⟩
    obtain ⟨planned,prep,runtime,after,created,creation⟩ := creation
    unfold create_checkpoint_account_if_needed_v1Trace at creation
    obtain ⟨pre,source,logEq⟩ := collect_inv _ Entry.pool [] initial _ after creation
    simp only [List.nil_append] at logEq
    refine ⟨ma,ca,cs,ms,ci,mi,pre,by assumption,by assumption,?_,?_,readMaster,
      range_facts _ _ _ _ fitC,range_facts _ _ _ _ fitM,?_,wc,wm⟩
    · exact checkpoint_planned_master_owner eqRow program ma ca _ _ (by assumption)
    · exact fresh_input_owner eqRow ca program _ system _ _ systemId (by assumption)
    · exact writes.trans (congrArg (fun log => log ++ _) logEq)

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @checkpoint_planned_master_owner
#check @checkpoint_source_facts
#print axioms checkpoint_planned_master_owner
#print axioms checkpoint_source_facts
end AspisRefine.Pool.VaultConfig.Write6
end
