import AspisPoolValueUnit

namespace AspisRefine.Pool
open Aeneas Aeneas.Std AspisX2

/-- Stage 8 at the deposit planner: the amount taken from the depositor and credited to the
vault is the statement value times the unit of the mint's decimals; the product is checked
(overflow is rejected before a plan exists). -/
theorem deposit_plan_unit
    (program pool : solana_pubkey.Pubkey)
    (identity : aspis_statement.pool_v1.format.PoolIdentityV1)
    (accounts : Slice solana_account_info.AccountInfo) (amount : U32)
    (p : vault.LegacyDepositTransferPlanV1)
    (h : vault.plan_legacy_deposit_transfer_from_identity_v1 program pool identity accounts amount =
      .ok (.Ok p)) :
    ∃ unit : U64, vault.value_unit_from_decimals p.decimals = .ok (.Ok unit) ∧
      p.amount.val = amount.val * unit.val := by
  unfold vault.plan_legacy_deposit_transfer_from_identity_v1 at h
  accepted_steps h
  all_goals
    have hp := core.result.Result.Ok.inj (Result.ok_injective h)
    cases hp
    obtain ⟨unit,hu,hv⟩ := value_to_base_units_spec _ _ _ (by assumption)
    exact ⟨unit,hu,hv⟩

#print axioms deposit_plan_unit
end AspisRefine.Pool
