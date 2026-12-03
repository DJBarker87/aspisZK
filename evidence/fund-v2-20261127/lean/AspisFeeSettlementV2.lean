import AspisTerminalFeeV2
import AspisPoolWithdrawalSettle

namespace AspisRefine.Pool.FeeV2
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool

/-- The emitted fee helper delegates once to the existing exact withdrawal
settlement operation on its reordered five accounts. -/
theorem fee_settlement_call {R : Type}
    (inst : processor.PoolCpiRuntimeV1 R) (runtime runtimeOut : R)
    (accounts : Slice solana_account_info.AccountInfo) (master : solana_account_info.AccountInfo)
    (start : Usize) (withdrawal : Bool) (p : vault.LegacyWithdrawalTransferPlanV1)
    (h : pair_forest.settle_terminal_fee_v1 inst runtime accounts master start withdrawal (.Spl p) =
      .ok (.Ok (),runtimeOut)) :
    ∃ tokens, pair_forest.settle_terminal_withdrawal_v1 inst runtime tokens master 0#usize (some (.Spl p)) =
      .ok (.Ok (),runtimeOut) := by
  unfold pair_forest.settle_terminal_fee_v1 at h
  accepted_steps h
  all_goals exact ⟨_,h⟩

/-- A zero statement fee cannot produce a fee plan at successful preparation.
The terminal's absent-plan branch contains no payout settlement call. -/
theorem zero_statement_fee_no_plan {R : Type}
    (inst : processor.PoolCpiRuntimeV1 R) (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (inputs : pair_forest.TerminalInputsV1) (payout : Array U8 32#usize)
    (rent : solana_rent.Rent) (runtime runtimeOut : R)
    (layout : pair_forest.PairForestSpendLayoutV1)
    (marker : nullifier.PlannedPairForestNullifierMarkerV1)
    (withdrawal feePlan : Option pair_forest.TerminalWithdrawalPlanV1) (created : Option Usize)
    (hl : pair_forest.load_terminal_inputs_v1 program accounts data = .ok (.Ok inputs))
    (hf : pair_forest.terminal_fee_v1 inputs.request = .ok (0#u32,payout))
    (hp : pair_forest.prepare_terminal_marker_v1 inst program accounts inputs rent runtime =
      .ok (.Ok (layout,marker,withdrawal,feePlan,created),runtimeOut)) : feePlan = none := by
  obtain ⟨fee,pay,hf',hshape⟩ := loaded_fee_shape program accounts data inputs hl
  have he := Result.ok_injective (hf'.symm.trans hf)
  cases he
  have hz : inputs.has_fee = false := by simpa using hshape
  exact zero_fee_preparation inst program accounts inputs rent runtime runtimeOut layout marker
    withdrawal feePlan created hz hp

/-- Exact positive fee at the emitted preparation/settlement call sites, in
source-attribution style. The CPI read-backs authenticate the statement payout
credit and combined withdrawal-plus-fee vault debit. Instantiation of these
source-call equations for a validator trace is an explicit remaining boundary. -/
theorem prepared_fee_settlement_exact {R : Type}
    (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (inst : processor.PoolCpiRuntimeV1 R) (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (inputs : pair_forest.TerminalInputsV1) (rent : solana_rent.Rent)
    (runtime preparedRuntime settlementRuntime runtimeOut : R)
    (layout : pair_forest.PairForestSpendLayoutV1)
    (marker : nullifier.PlannedPairForestNullifierMarkerV1)
    (withdrawal : Option pair_forest.TerminalWithdrawalPlanV1)
    (p : vault.LegacyWithdrawalTransferPlanV1) (created : Option Usize)
    (master : solana_account_info.AccountInfo) (fee : U32) (payout : Array U8 32#usize)
    (hl : pair_forest.load_terminal_inputs_v1 program accounts data = .ok (.Ok inputs))
    (hf : pair_forest.terminal_fee_v1 inputs.request = .ok (fee,payout))
    (positive : 0 < fee.val)
    (hm : Slice.index_usize accounts 0#usize = .ok master)
    (hp : pair_forest.prepare_terminal_marker_v1 inst program accounts inputs rent runtime =
      .ok (.Ok (layout,marker,withdrawal,some (.Spl p),created),preparedRuntime))
    (hw : pair_forest.settle_terminal_withdrawal_v1 inst preparedRuntime accounts master
      layout.token_start withdrawal = .ok (.Ok (),settlementRuntime))
    (hs : pair_forest.settle_terminal_fee_v1 inst settlementRuntime accounts master layout.token_start
      inputs.withdrawal (.Spl p) = .ok (.Ok (),runtimeOut)) :
    ∃ raw tokens infos back seeds v d vs ds,
      pair_forest.plan_terminal_fee_v1 program accounts master inputs.master inputs.request
        layout.token_start inputs.hints inputs.withdrawal false rent = .ok (.Ok (.Spl raw)) ∧
      (∃ unit : U64, vault.value_unit_from_decimals p.decimals = .ok (.Ok unit) ∧
        p.amount.val = fee.val * unit.val) ∧ solana_pubkey.Pubkey.new_from_array payout = .ok p.destination ∧
      vault.exact_withdrawal_transfer_account_infos_v1 tokens = .ok (.Ok infos,back) ∧
      inst.invoke_signed_copy_two_v1 settlementRuntime p.instruction (Array.to_slice infos) seeds
        0#usize 2#usize = .ok (.Ok (v,d),runtimeOut) ∧
      vault.parse_legacy_token_account_v1 v.copied_data.deref = .ok (.Ok vs) ∧
      vault.parse_legacy_token_account_v1 d.copied_data.deref = .ok (.Ok ds) ∧
      vs.amount.val + p.amount.val + (match withdrawal with | some (.Spl w) => w.amount.val | _ => 0) = raw.vault_before.val ∧
      ds.amount.val = p.destination_before.val + p.amount.val := by
  obtain ⟨loadedFee,loadedPay,hf',hshape⟩ := loaded_fee_shape program accounts data inputs hl
  have he := Result.ok_injective (hf'.symm.trans hf)
  cases he
  have nonzero : fee ≠ 0#u32 := by intro hz; subst fee; simp at positive
  have hn : inputs.has_fee = true := by
    rw [hshape]
    exact bne_iff_ne.mpr nonzero
  obtain ⟨master',raw,unit,hm',hraw,hunit,ha,hkey,hd,hbefore,hafter⟩ := prepared_fee_reservation eqContract inst
    program accounts inputs rent runtime preparedRuntime layout marker withdrawal p created fee payout hf hn hp
  have hmaster : master' = master := Result.ok_injective (hm'.symm.trans hm)
  subst master'
  obtain ⟨feeTokens,hcall⟩ := fee_settlement_call inst settlementRuntime runtimeOut accounts master
    layout.token_start inputs.withdrawal p hs
  obtain ⟨_,tokens,infos,back,seeds,v,d,_,hi,hc,hdelta⟩ :=
    settle_withdrawal_calls inst settlementRuntime runtimeOut feeTokens master 0#usize p hcall
  obtain ⟨vs,ds,hvs,hds,_,_,_,hv,hd'⟩ := exact_delta_values eqContract tokens p _ _ hdelta
  refine ⟨raw,tokens,infos,back,seeds,v,d,vs,ds,hraw,⟨unit,hunit,ha⟩,hkey,hi,hc,hvs,hds,?_,?_⟩
  · rw [hv]
    cases withdrawal with
    | none => dsimp only at hbefore ⊢; omega
    | some tp => cases tp <;> dsimp only at hbefore ⊢ <;> omega
  · rw [hd']; exact hd

#print axioms fee_settlement_call
#print axioms zero_statement_fee_no_plan
#print axioms prepared_fee_settlement_exact
end AspisRefine.Pool.FeeV2
