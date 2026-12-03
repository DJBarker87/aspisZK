import AspisWithdrawCarrier25
import AspisWithdrawSource24

/-! The carrier check at the source sites of an accepted withdrawal. `SourceSites18` already contains the
accepted `prepare_terminal_marker_v1`, which runs `require_delivery_carrier_v1` on account 17 before the
marker plan. This theorem names that consequence and adds the three account-level guards. -/

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix24
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.BorrowFix20 AspisRefine.BorrowFix21 AspisRefine.BorrowFix22
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

theorem carrier_at_source25 (pool : solana_pubkey.Pubkey)
    (a : Fin 18 → solana_account_info.AccountInfo) (data : Slice U8) (slot : U64) (rent : solana_rent.Rent)
    (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (inputs : pair_forest.TerminalInputsV1) (header : history.RootPageHeaderV1)
    (marker : nullifier.PlannedPairForestNullifierMarkerV1) (plan : vault.LegacyWithdrawalTransferPlanV1)
    (verified : pair_forest.TerminalVerifiedV1) (dispatch : pair_forest_dispatch.PlannedPairForestDispatchV1)
    (append : history.RootPageAppendOneV1) (fixed : Fixed10)
    (source : SourceSites18 pool a data slot rent runtime runtimeOut inputs header marker plan verified dispatch append) :
    pair_forest.require_delivery_carrier_v1 pool (a 17) inputs.request = .ok (.Ok ()) ∧
    ∃ id, solana_sdk_ids.sysvar.instructions.ID = .ok id ∧ (a 17).key = id ∧
      (a 17).is_writable = false ∧ (a 17).is_signer = false := by
  obtain ⟨isNative,nat,layoutOk⟩ := prepare_layout24 pool a inputs (Layout18 header) marker (some (.Spl plan)) none none rent runtime runtime source.2.1
  have carrier := carrier_at_prepare25 pool a inputs header rent runtime runtime _ isNative nat layoutOk source.2.1
  exact ⟨carrier,carrier_guards25 fixed.1 pool (a 17) inputs.request carrier⟩

#print axioms carrier_at_source25
end AspisRefine.BorrowFix24
end
