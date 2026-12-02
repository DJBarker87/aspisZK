import AspisPoolSuccess
import AspisPoolTerminalRanges
import contracts.SdkTypeModels_poolPubkeyEq
import AspisPayoutModel
import AspisPoolValueUnit

namespace AspisRefine.Pool
open Aeneas Aeneas.Std AspisX2
open aspis_statement.pool_v1.pair_forest_terminal

/-- Accepted checked-value planning preserves the supplied keys and exact
bounded balances. The plan amount is the statement value times the unit of the
mint's decimals (stage 8): vault debit and destination credit are that base-unit
amount. No token-program transfer semantics are assumed. -/
theorem checked_plan_values
    (mint vaultKey destination authority : solana_pubkey.Pubkey)
    (amount : U32) (before destBefore : U64) (decimals bump : U8)
    (p : vault.LegacyWithdrawalTransferPlanV1)
    (h : vault.withdrawal_plan_from_checked_values_v1 mint vaultKey destination authority
      amount before destBefore decimals bump = .ok (.Ok p)) :
    ∃ unit : U64, vault.value_unit_from_decimals decimals = .ok (.Ok unit) ∧
    p.mint = mint ∧ p.vault = vaultKey ∧ p.destination = destination ∧
    p.authority = authority ∧ p.amount.val = amount.val * unit.val ∧
    p.vault_before = before ∧ p.destination_before = destBefore ∧
    p.vault_after.val + p.amount.val = before.val ∧
    p.destination_after.val = destBefore.val + p.amount.val ∧ p.decimals = decimals := by
  unfold vault.withdrawal_plan_from_checked_values_v1 at h
  obtain ⟨r, hr, h⟩ := bind_ok_inv _ _ _ h
  cases r with
  | Ok base =>
    obtain ⟨unit, hu, hb⟩ := value_to_base_units_spec amount decimals base hr
    refine ⟨unit, hu, ?_⟩
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.lift, bind_ok] at h
    cases hs : U64.checked_sub before base with
    | none => simp only [hs] at h; accepted_steps h
    | some va =>
      simp only [hs] at h
      cases ht : U64.checked_add destBefore base with
      | none => simp only [ht] at h; accepted_steps h
      | some da =>
        simp only [ht] at h
        accepted_steps h
        all_goals
          have hp := core.result.Result.Ok.inj (Result.ok_injective h)
          cases hp
          have subSpec := U64.checked_sub_bv_spec before base
          have addSpec := U64.checked_add_bv_spec destBefore base
          rw [hs] at subSpec
          rw [ht] at addSpec
          exact ⟨rfl,rfl,rfl,rfl,hb,rfl,rfl,(by change va.val + base.val = before.val; omega),
            (by change da.val = destBefore.val + base.val; omega),rfl⟩
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h

#print axioms checked_plan_values
end AspisRefine.Pool
