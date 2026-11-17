import AspisVaultWriteLogRanges6
import AspisVaultWriteOwnership6

noncomputable section
namespace AspisRefine.Pool.VaultConfig.Write6
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool

theorem initialize_lane_owner (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (program master system : solana_pubkey.Pubkey) (a : solana_account_info.AccountInfo)
    (id : U8) (prep : processor.FreshPdaPreparationV1) (bump : U8)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (h : pair_forest.plan_initialize_lane_v1 program master a id = .ok (.Ok (prep,bump))) :
    a.owner = program ∨ a.owner = system := by
  unfold pair_forest.plan_initialize_lane_v1 at h
  simp only [core.result.Result.Insts.CoreOpsTry.branch] at h
  accepted_steps h
  all_goals exact fresh_input_owner eqRow a program _ system _ _ systemId (by assumption)

theorem initialize_plan_owners (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (program system : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (plan : pair_forest.InitializePlanV1)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (h : pair_forest.plan_initialize_accounts_v1 program accounts = .ok (.Ok plan)) :
    ∀ slot : Usize, slot.val < 9 → ∀ a,
      Slice.index_usize accounts slot = .ok a → a.owner = program ∨ a.owner = system := by
  unfold pair_forest.plan_initialize_accounts_v1 at h
  simp only [core.result.Result.Insts.CoreOpsTry.branch] at h
  accepted_steps h
  all_goals
    try casesm* _ × _
    simp only [Aeneas.Std.lift,Result.ok.injEq] at *
    subst_vars
    simp only [pair_forest.FOREST_MASTER_ACCOUNT_INDEX,
initialize_lane_index 0#usize 1#usize (by decide) (by rfl),
      initialize_lane_index 1#usize 2#usize (by decide) (by rfl),
      initialize_lane_index 2#usize 3#usize (by decide) (by rfl),
      initialize_lane_index 3#usize 4#usize (by decide) (by rfl),
      initialize_lane_index 4#usize 5#usize (by decide) (by rfl),
      initialize_lane_index 5#usize 6#usize (by decide) (by rfl),
      initialize_lane_index 6#usize 7#usize (by decide) (by rfl),
      initialize_lane_index 7#usize 8#usize (by decide) (by rfl)] at *
    intro slot bound a input
    have casesSlot : slot.val = 0 ∨ slot.val = 1 ∨ slot.val = 2 ∨ slot.val = 3 ∨
        slot.val = 4 ∨ slot.val = 5 ∨ slot.val = 6 ∨ slot.val = 7 ∨ slot.val = 8 := by omega
    rcases casesSlot with slotValue | slotValue | slotValue | slotValue | slotValue | slotValue | slotValue | slotValue | slotValue
    · have slotEq : slot = 0#usize := by apply UScalar.val_eq_imp; simpa using slotValue
      subst slot
      repeat' dedup_write_source6
      exact fresh_input_owner eqRow a program _ system _ _ systemId (by assumption)
    · have slotEq : slot = 1#usize := by apply UScalar.val_eq_imp; simpa using slotValue
      subst slot
      repeat' dedup_write_source6
      exact initialize_lane_owner eqRow program _ system a _ _ _ systemId (by assumption)
    · have slotEq : slot = 2#usize := by apply UScalar.val_eq_imp; simpa using slotValue
      subst slot
      repeat' dedup_write_source6
      exact initialize_lane_owner eqRow program _ system a _ _ _ systemId (by assumption)
    · have slotEq : slot = 3#usize := by apply UScalar.val_eq_imp; simpa using slotValue
      subst slot
      repeat' dedup_write_source6
      exact initialize_lane_owner eqRow program _ system a _ _ _ systemId (by assumption)
    · have slotEq : slot = 4#usize := by apply UScalar.val_eq_imp; simpa using slotValue
      subst slot
      repeat' dedup_write_source6
      exact initialize_lane_owner eqRow program _ system a _ _ _ systemId (by assumption)
    · have slotEq : slot = 5#usize := by apply UScalar.val_eq_imp; simpa using slotValue
      subst slot
      repeat' dedup_write_source6
      exact initialize_lane_owner eqRow program _ system a _ _ _ systemId (by assumption)
    · have slotEq : slot = 6#usize := by apply UScalar.val_eq_imp; simpa using slotValue
      subst slot
      repeat' dedup_write_source6
      exact initialize_lane_owner eqRow program _ system a _ _ _ systemId (by assumption)
    · have slotEq : slot = 7#usize := by apply UScalar.val_eq_imp; simpa using slotValue
      subst slot
      repeat' dedup_write_source6
      exact initialize_lane_owner eqRow program _ system a _ _ _ systemId (by assumption)
    · have slotEq : slot = 8#usize := by apply UScalar.val_eq_imp; simpa using slotValue
      subst slot
      repeat' dedup_write_source6
      exact initialize_lane_owner eqRow program _ system a _ _ _ systemId (by assumption)

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @initialize_lane_owner
#check @initialize_plan_owners
#print axioms initialize_lane_owner
#print axioms initialize_plan_owners
end AspisRefine.Pool.VaultConfig.Write6
end
