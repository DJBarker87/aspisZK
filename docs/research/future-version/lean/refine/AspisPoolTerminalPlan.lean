import AspisPoolSuccess
import AspisPoolDispatchPlan
import AspisPoolTerminalRanges

namespace AspisRefine.Pool
open Aeneas Aeneas.Std AspisX2
open aspis_statement.pool_v1.pair_forest_terminal

/-- Private transfers do not plan a token withdrawal. -/
theorem transfer_plan_none (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (masterAccount : solana_account_info.AccountInfo)
    (master : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1)
    (request : PoolV1PairForestTerminalRequestV1) (start : Usize)
    (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (pub : aspis_statement.pool_v1.payment_relation.PoolV1PrivateTransferPublicV1)
    (ht : request.public = .PrivateTransfer pub) :
    pair_forest.plan_terminal_withdrawal_v1 program accounts masterAccount master request start hints =
      .ok (.Ok none) := by
  simp only [pair_forest.plan_terminal_withdrawal_v1, ht]

/-- A successful present plan comes from the same request's withdrawal amount
and destination. Its wrapping range endpoint is exact, including on arbitrary
emitted inputs that succeed. -/
theorem terminal_plan_calls (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (masterAccount : solana_account_info.AccountInfo)
    (master : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1)
    (request : PoolV1PairForestTerminalRequestV1) (start : Usize)
    (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (p : vault.LegacyWithdrawalTransferPlanV1)
    (h : pair_forest.plan_terminal_withdrawal_v1 program accounts masterAccount master request start hints =
      .ok (.Ok (some p))) :
    (Usize.wrapping_add start 5#usize).val = start.val + 5 ∧
    ∃ pub tokens destination vaultHints,
      request.public = .Withdrawal pub ∧
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        solana_account_info.AccountInfo) accounts
        {start := start, «end» := Usize.wrapping_add start 5#usize} = .ok tokens ∧
      solana_pubkey.Pubkey.new_from_array pub.destination_token_account = .ok destination ∧
      pair_forest.PoolV1PairForestTerminalBumpHintsV1.vault hints = .ok vaultHints ∧
      vault.plan_legacy_withdrawal_transfer_from_identity_v1 program masterAccount.key master.identity
        tokens destination pub.amount (some vaultHints) = .ok (.Ok p) := by
  unfold pair_forest.plan_terminal_withdrawal_v1 at h
  cases ht : request.public with
  | PrivateTransfer pub => simp [ht] at h
  | Withdrawal pub =>
    simp only [ht, Aeneas.Std.lift, bind_ok] at h
    obtain ⟨tokens,htokens,h⟩ := bind_ok_inv _ _ _ h
    have nowrap := successful_range_add_no_wrap accounts tokens start 5#usize htokens
    pool_take
    pool_try
    obtain ⟨destination,hdestination,h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨vaultHints,hhints,h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨res,hplan,h⟩ := bind_ok_inv _ _ _ h
    cases res with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    | Ok plan =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
      have hp := Option.some.inj (core.result.Result.Ok.inj (Result.ok_injective h))
      subst plan
      exact ⟨by simpa using nowrap,pub,tokens,destination,vaultHints,rfl,htokens,
        hdestination,hhints,hplan⟩

#print axioms transfer_plan_none
#print axioms terminal_plan_calls
end AspisRefine.Pool
