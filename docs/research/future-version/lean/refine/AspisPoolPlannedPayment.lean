import AspisPoolTerminalPlan
import AspisPoolWithdrawalIdentity

namespace AspisRefine.Pool
open Aeneas Aeneas.Std AspisX2
open aspis_statement.pool_v1.pair_forest_terminal

/-- A withdrawal request cannot succeed with an absent token plan. -/
theorem withdrawal_plan_present (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (masterAccount : solana_account_info.AccountInfo)
    (master : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1)
    (request : PoolV1PairForestTerminalRequestV1) (start : Usize)
    (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (pub : aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1)
    (plan : Option vault.LegacyWithdrawalTransferPlanV1)
    (ht : request.public = .Withdrawal pub)
    (h : pair_forest.plan_terminal_withdrawal_v1 program accounts masterAccount master request start hints =
      .ok (.Ok plan)) : ∃ p, plan = some p := by
  unfold pair_forest.plan_terminal_withdrawal_v1 at h
  simp only [ht,Aeneas.Std.lift,bind_ok] at h
  pool_take
  pool_take
  pool_try
  pool_take
  pool_take
  pool_try
  have he := core.result.Result.Ok.inj (Result.ok_injective h)
  exact ⟨_,he.symm⟩

/-- The source plan pays the statement's amount and destination (represented
by Pubkey::new_from_array), with exact checked pre/post balance equations. -/
theorem planned_payment_fields
    (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (masterAccount : solana_account_info.AccountInfo)
    (master : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1)
    (request : PoolV1PairForestTerminalRequestV1) (start : Usize)
    (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (p : vault.LegacyWithdrawalTransferPlanV1)
    (h : pair_forest.plan_terminal_withdrawal_v1 program accounts masterAccount master request start hints =
      .ok (.Ok (some p))) :
    ∃ pub,
      request.public = .Withdrawal pub ∧
      solana_pubkey.Pubkey.new_from_array pub.destination_token_account = .ok p.destination ∧
      p.amount.val = pub.amount.val ∧ 0 < p.amount.val ∧
      p.vault_after.val + p.amount.val = p.vault_before.val ∧
      p.destination_after.val = p.destination_before.val + p.amount.val := by
  obtain ⟨_,pub,tokens,destination,vaultHints,ht,_,hd,_,hp⟩ :=
    terminal_plan_calls program accounts masterAccount master request start hints p h
  obtain ⟨hn,hdest,hamount,mk,vk,ak,em,ea,bump,dec,v,d,vb,db,_,_,_,_,_,_,_,_,hc⟩ :=
    identity_plan_calls eqContract program masterAccount.key destination master.identity tokens pub.amount
      (some vaultHints) p hp
  have hv := checked_plan_values mk vk destination ak pub.amount v.amount d.amount dec bump p hc
  have hpos : 0 < pub.amount.val := by
    have hnval : pub.amount.val ≠ 0 := by
      intro he
      apply hn
      apply UScalar.val_eq_imp
      exact he
    omega
  exact ⟨pub,ht,hdest ▸ hd,hamount,by omega,
    by rw [hamount,hv.2.2.2.2.2.1]; exact hv.2.2.2.2.2.2.2.1,
    by rw [hamount,hv.2.2.2.2.2.2.1]; exact hv.2.2.2.2.2.2.2.2⟩

#print axioms withdrawal_plan_present
#print axioms planned_payment_fields
end AspisRefine.Pool
