import AspisVaultWriteIndex6

set_option linter.unusedSimpArgs false
noncomputable section
namespace AspisRefine.Pool.VaultConfig.Write6
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open aspis_statement.pool_v1.pair_forest_accounts

theorem decoded_master_owner (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (program : solana_pubkey.Pubkey) (a : solana_account_info.AccountInfo)
    (writable : Bool) (master : PoolV1PairForestMasterV1)
    (h : pair_forest.decode_master_account program a writable = .ok (.Ok master)) :
    a.owner = program := by
  unfold pair_forest.decode_master_account at h
  obtain ⟨guard,hguard,h⟩ := bind_ok_inv _ _ _ h
  cases guard with
  | Ok u => cases u; exact program_owner eqRow a program writable hguard
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame,bind_tc_eq] at h

theorem decoded_lane_owner (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (program master : solana_pubkey.Pubkey) (id : U8)
    (a : solana_account_info.AccountInfo) (writable : Bool)
    (lane : PoolV1PairForestLaneStateV1)
    (h : pair_forest.decode_lane_account program master id a writable = .ok (.Ok lane)) :
    a.owner = program := by
  unfold pair_forest.decode_lane_account at h
  obtain ⟨guard,hguard,h⟩ := bind_ok_inv _ _ _ h
  cases guard with
  | Ok u => cases u; exact program_owner eqRow a program writable hguard
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame,bind_tc_eq] at h

theorem invariant_lane_owner (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (program master : solana_pubkey.Pubkey) (id : U8)
    (a : solana_account_info.AccountInfo) (writable : Bool)
    (lane : PoolV1PairForestLaneStateV1)
    (h : pair_forest.decode_lane_account_from_program_invariant_v1 program master id a writable = .ok (.Ok lane)) :
    a.owner = program := by
  unfold pair_forest.decode_lane_account_from_program_invariant_v1 at h
  obtain ⟨guard,hguard,h⟩ := bind_ok_inv _ _ _ h
  cases guard with
  | Ok u => cases u; exact program_owner eqRow a program writable hguard
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame,bind_tc_eq] at h

theorem marker_input_owner (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (program system : solana_pubkey.Pubkey) (a : solana_account_info.AccountInfo)
    (prep : nullifier.NullifierMarkerPreparationV1)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (h : nullifier.classify_nullifier_marker_account_v1 program a = .ok (.Ok prep)) :
    a.owner = program ∨ a.owner = system := by
  classical
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  by_cases hp : a.owner = program
  · exact Or.inl hp
  by_cases hs : a.owner = system
  · exact Or.inr hs
  exfalso
  unfold nullifier.classify_nullifier_marker_account_v1 at h
  simp only [eqRow,systemId,decide_eq_false hp,decide_eq_false hs,bind_ok,
    Bool.false_eq_true,ite_false] at h
  accepted_steps h

/-- Exact pending entry-owner clause remains Primitive3.EntryOwner, whose
definition is the verbatim P1-ACC round-34 formula. Pool/System original
metadata excludes the Token-owned canonical vault by that clause. -/
theorem admitted_input_ne_vault
    (accounts : Slice solana_account_info.AccountInfo)
    (root : AspisRefine.Payment.Execution21)
    (entryOwner : Primitive3.EntryOwner accounts root)
    (i : Usize) (a : solana_account_info.AccountInfo)
    (input : Slice.index_usize accounts i = .ok a)
    (program system token vault : solana_pubkey.Pubkey)
    (vaultOwner : (root.pre vault).copied_owner = token)
    (poolDistinct : program ≠ token) (systemDistinct : system ≠ token)
    (owner : a.owner = program ∨ a.owner = system) : a.key ≠ vault := by
  apply Primitive3.input_key_ne_vault accounts root entryOwner i a input vault token vaultOwner
  rcases owner with owner | owner
  · rwa [owner]
  · rwa [owner]

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @decoded_master_owner
#check @decoded_lane_owner
#check @invariant_lane_owner
#check @marker_input_owner
#check @admitted_input_ne_vault
#print axioms decoded_master_owner
#print axioms decoded_lane_owner
#print axioms invariant_lane_owner
#print axioms marker_input_owner
#print axioms admitted_input_ne_vault
end AspisRefine.Pool.VaultConfig.Write6
end
