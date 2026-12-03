import AspisVaultWriteOwnership6
import AspisPoolLayoutChecks
import AspisCombinedLog30

set_option linter.unusedSimpArgs false
noncomputable section
namespace AspisRefine.Pool.VaultConfig.Write6
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool Combined30
open aspis_statement.pool_v1.pair_forest_accounts

theorem validated_page_owner (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (program : solana_pubkey.Pubkey) (laneAccount page : solana_account_info.AccountInfo)
    (lane : PoolV1PairForestLaneStateV1) (writable : Bool) (hint : Option U8)
    (header : history.RootPageHeaderV1)
    (h : pair_forest.validate_lane_current_page program laneAccount page lane writable hint = .ok (.Ok header)) :
    page.owner = program := by
  unfold pair_forest.validate_lane_current_page at h
  obtain ⟨location,hlocation,h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨guard,hguard,h⟩ := bind_ok_inv _ _ _ h
  cases guard with
  | Ok u => cases u; exact program_owner eqRow page program writable hguard
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame,bind_tc_eq] at h

theorem zeroed_page_owner (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (program : solana_pubkey.Pubkey) (page : solana_account_info.AccountInfo)
    (h : pair_forest.account_is_zeroed_program_page page program = .ok (.Ok true)) :
    page.owner = program := by
  classical
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  by_contra different
  simp [pair_forest.account_is_zeroed_program_page, core.cmp.impls.PartialEqShared.ne,
    core.cmp.PartialEq.ne.default, eqRow,different,bind_tc_eq] at h

def selected_deposit_page (mode : pair_forest.PairForestDepositPageModeV1) : Usize :=
  match mode with
  | .FreshRollover _ _ _ => 3#usize
  | _ => pair_forest.FOREST_DEPOSIT_CURRENT_PAGE_ACCOUNT_INDEX

/-- Selection authenticates the original page metadata, including the fresh
System-owned alternatives, before the optional creation/read-back CPI. -/
theorem deposit_page_input_owner
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (program system : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (la current : solana_account_info.AccountInfo) (lane : PoolV1PairForestLaneStateV1)
    (sequence : U64) (is_native : Bool) (mode : pair_forest.PairForestDepositPageModeV1) (tokenStart count : Usize)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (currentInput : Slice.index_usize accounts pair_forest.FOREST_DEPOSIT_CURRENT_PAGE_ACCOUNT_INDEX = .ok current)
    (h : pair_forest.select_deposit_page_mode_v1 program accounts la current lane sequence is_native = .ok (.Ok (mode,tokenStart,count))) :
    ∃ page, Slice.index_usize accounts (selected_deposit_page mode) = .ok page ∧
      (page.owner = program ∨ page.owner = system) := by
  unfold pair_forest.select_deposit_page_mode_v1 at h
  trace_steps h
  all_goals
    have he := Result.ok_injective h
    try casesm* _ × _
    cases he
    simp only [selected_deposit_page]
    first
    | (refine ⟨current,currentInput,?_⟩
       exact fresh_input_owner eqRow current program _ system _ _ systemId (by assumption))
    | (refine ⟨current,currentInput,Or.inl ?_⟩
       exact validated_page_owner eqRow program la current lane _ _ _ (by assumption))
    | (refine ⟨_,by assumption,?_⟩
       exact fresh_input_owner eqRow _ program _ system _ _ systemId (by assumption))

theorem prepared_deposit_page_index {R : Type}
    (inst : processor.PoolCpiRuntimeV1 R) (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (la current : solana_account_info.AccountInfo)
    (mode : pair_forest.PairForestDepositPageModeV1) (is_native : Bool) (tokenStart : Usize) (rent : solana_rent.Rent)
    (r s : R) (index : Usize) (created : Option Usize) (updatedLamports : Option U64)
    (h : pair_forest.prepare_deposit_writable_page_v1 inst program accounts la current mode is_native tokenStart rent r =
      .ok (.Ok (index,created,updatedLamports),s)) : index = selected_deposit_page mode := by
  unfold pair_forest.prepare_deposit_writable_page_v1 at h
  trace_steps h
  all_goals
    have he := Result.ok_injective h
    try casesm* _ × _
    cases he
    rfl

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @validated_page_owner
#check @zeroed_page_owner
#check @deposit_page_input_owner
#check @prepared_deposit_page_index
#print axioms validated_page_owner
#print axioms zeroed_page_owner
#print axioms deposit_page_input_owner
#print axioms prepared_deposit_page_index
end AspisRefine.Pool.VaultConfig.Write6
end
