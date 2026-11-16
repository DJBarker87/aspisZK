import AspisPoolSuccess
import AspisPoolTerminalRanges
import contracts.SdkTypeModels_poolPubkeyEq
import AspisPayoutModel

namespace AspisRefine.Pool
open Aeneas Aeneas.Std AspisX2
open aspis_statement.pool_v1.pair_forest_terminal

/-- Accepted checked-value planning preserves the supplied keys and exact
bounded balances. No token-program transfer semantics are assumed. -/
theorem checked_plan_values
    (mint vaultKey destination authority : solana_pubkey.Pubkey)
    (amount : U32) (before destBefore : U64) (decimals bump : U8)
    (p : vault.LegacyWithdrawalTransferPlanV1)
    (h : vault.withdrawal_plan_from_checked_values_v1 mint vaultKey destination authority
      amount before destBefore decimals bump = .ok (.Ok p)) :
    p.mint = mint ∧ p.vault = vaultKey ∧ p.destination = destination ∧
    p.authority = authority ∧ p.amount.val = amount.val ∧
    p.vault_before = before ∧ p.destination_before = destBefore ∧
    p.vault_after.val + amount.val = before.val ∧
    p.destination_after.val = destBefore.val + amount.val := by
  unfold vault.withdrawal_plan_from_checked_values_v1 at h
  simp only [Aeneas.Std.lift, bind_ok] at h
  cases hs : U64.checked_sub before (core.convert.num.FromU64U32.from amount) with
  | none => simp only [hs] at h; accepted_steps h
  | some va =>
    simp only [hs] at h
    cases ht : U64.checked_add destBefore (core.convert.num.FromU64U32.from amount) with
    | none => simp only [ht] at h; accepted_steps h
    | some da =>
      simp only [ht] at h
      accepted_steps h
      all_goals
        have hp := core.result.Result.Ok.inj (Result.ok_injective h)
        cases hp
        have ha : (core.convert.num.FromU64U32.from amount).val = amount.val := by
          change (BitVec.setWidth 64 amount.bv).toNat = amount.val
          rw [BitVec.toNat_setWidth]
          simp only [UScalar.bv_toNat]
          apply Nat.mod_eq_of_lt
          have hb := amount.hSize
          simp only [UScalar.size, UScalarTy.numBits] at hb
          omega
        have subSpec := U64.checked_sub_bv_spec before (core.convert.num.FromU64U32.from amount)
        have addSpec := U64.checked_add_bv_spec destBefore (core.convert.num.FromU64U32.from amount)
        rw [hs] at subSpec
        rw [ht] at addSpec
        exact ⟨rfl,rfl,rfl,rfl,ha,rfl,rfl,(by change va.val + amount.val = before.val; omega),
          (by change da.val = destBefore.val + amount.val; omega)⟩

#print axioms checked_plan_values
end AspisRefine.Pool
