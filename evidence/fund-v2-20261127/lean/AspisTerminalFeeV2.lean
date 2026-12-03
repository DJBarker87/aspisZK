import AspisPoolSuccess
import AspisPoolWithdrawalIdentity
import AspisPoolValueUnit
import AspisPoolLayoutChecks

namespace AspisRefine.Pool.FeeV2
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open aspis_statement.pool_v1.pair_forest_terminal

/-- The fee is copied from either public statement, without a quote or conversion. -/
theorem terminal_fee_fields (request : PoolV1PairForestTerminalRequestV1) :
    pair_forest.terminal_fee_v1 request = .ok
      (match request.public with
       | .PrivateTransfer p => (p.fee_amount, p.fee_payout_token_account)
       | .Withdrawal p => (p.fee_amount, p.fee_payout_token_account)) := by
  unfold pair_forest.terminal_fee_v1
  cases request.public <;> rfl

/-- The successful emitted fee planner uses the statement fee and payout.
The checked arithmetic equations describe the pre-reservation plan. -/
theorem fee_plan_not_native_of_spl
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (masterAccount : solana_account_info.AccountInfo)
    (master : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1)
    (request : PoolV1PairForestTerminalRequestV1) (start : Usize)
    (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1) (withdrawal is_native : Bool)
    (rent : solana_rent.Rent) (p : vault.LegacyWithdrawalTransferPlanV1)
    (h : pair_forest.plan_terminal_fee_v1 program accounts masterAccount master request start hints
      withdrawal is_native rent = .ok (.Ok (.Spl p))) : is_native = false := by
  cases is_native
  · rfl
  · exfalso
    unfold pair_forest.plan_terminal_fee_v1 at h
    obtain ⟨⟨fee, payout⟩, _, h⟩ := bind_ok_inv _ _ _ h
    cases withdrawal <;> simp only [ite_true, Bool.false_eq_true, ite_false, Aeneas.Std.lift, bind_ok] at h
    · accepted_steps h
      all_goals (have he := core.result.Result.Ok.inj (Result.ok_injective h); cases he)
    · accepted_steps h
      all_goals (have he := core.result.Result.Ok.inj (Result.ok_injective h); cases he)

theorem fee_plan_fields
    (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (masterAccount : solana_account_info.AccountInfo)
    (master : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1)
    (request : PoolV1PairForestTerminalRequestV1) (start : Usize)
    (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1) (withdrawal : Bool)
    (rent : solana_rent.Rent)
    (fee : U32) (payout : Array U8 32#usize) (p : vault.LegacyWithdrawalTransferPlanV1)
    (hf : pair_forest.terminal_fee_v1 request = .ok (fee,payout))
    (h : pair_forest.plan_terminal_fee_v1 program accounts masterAccount master request start hints
      withdrawal false rent = .ok (.Ok (.Spl p))) :
    solana_pubkey.Pubkey.new_from_array payout = .ok p.destination ∧
    ∃ unit : U64, vault.value_unit_from_decimals p.decimals = .ok (.Ok unit) ∧
    p.amount.val = fee.val * unit.val ∧ 0 < p.amount.val ∧
    p.vault_after.val + p.amount.val = p.vault_before.val ∧
    p.destination_after.val = p.destination_before.val + p.amount.val := by
  unfold pair_forest.plan_terminal_fee_v1 at h
  simp only [hf, bind_ok, Bool.false_eq_true, ite_false] at h
  accepted_steps h
  all_goals
    have hpe := pair_forest.TerminalWithdrawalPlanV1.Spl.inj (core.result.Result.Ok.inj (Result.ok_injective h))
    cases hpe
    obtain ⟨hn,hdest,mk,vk,ak,em,ea,bump,dec,v,d,vb,db,
      _,_,_,_,_,_,_,_,hc,_⟩ := identity_plan_calls eqContract _ _ _ _ _ _ _ _ (by assumption)
    obtain ⟨unit,hunit,_,_,_,_,hamt,hvb,hdb,hsub,hadd,hdec⟩ :=
      checked_plan_values mk vk _ ak fee v.amount d.amount dec bump _ hc
    have hunit' : vault.value_unit_from_decimals p.decimals = .ok (.Ok unit) := by rw [hdec]; exact hunit
    have hpos : 0 < fee.val := by
      by_contra hz
      apply hn
      apply UScalar.val_eq_imp
      exact (show fee.val = 0 by omega)
    have hu := value_unit_pos _ _ hunit'
    refine ⟨?_,unit,hunit',hamt,by rw [hamt]; exact Nat.mul_pos hpos hu,by rw [hvb]; exact hsub,by rw [hdb]; exact hadd⟩
    rw [hdest]; assumption

/-- Zero-fee preparation returns no fee plan; the emitted terminal's none
branch has no fee settlement call. -/
theorem zero_fee_preparation {R : Type}
    (inst : processor.PoolCpiRuntimeV1 R) (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (inputs : pair_forest.TerminalInputsV1)
    (rent : solana_rent.Rent) (runtime runtimeOut : R)
    (layout : pair_forest.PairForestSpendLayoutV1)
    (marker : nullifier.PlannedPairForestNullifierMarkerV1)
    (withdrawal feePlan : Option pair_forest.TerminalWithdrawalPlanV1) (created : Option Usize)
    (hz : inputs.has_fee = false)
    (h : pair_forest.prepare_terminal_marker_v1 inst program accounts inputs rent runtime =
      .ok (.Ok (layout,marker,withdrawal,feePlan,created),runtimeOut)) : feePlan = none := by
  unfold pair_forest.prepare_terminal_marker_v1 at h
  simp only [hz, pair_forest.plan_terminal_fee_after_withdrawal_v1, Bool.false_eq_true, ite_false] at h
  obtain ⟨master,hm,h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨is_native,hnat,h⟩ := bind_ok_inv _ _ _ h
  pool_try
  pool_take
  pool_take
  pool_try
  pool_take
  pool_try
  pool_take
  pool_take
  pool_take
  pool_take
  pool_try
  obtain ⟨res,hplan,h⟩ := bind_ok_inv _ _ _ h
  cases res with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  | Ok planned =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,Aeneas.Std.lift,bind_ok] at h
    obtain ⟨⟨made,runtime1⟩,hmake,h⟩ := bind_ok_inv _ _ _ h
    dsimp only [Aeneas.Std.uncurry] at h
    cases made with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    | Ok ready =>
      rcases ready with ⟨ready,createdLen⟩
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
      have he := core.result.Result.Ok.inj (congrArg Prod.fst (Result.ok_injective h))
      cases he
      rfl

/-- A successful input loader records precisely the nonzero test it performed. -/
theorem loaded_fee_shape
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (inputs : pair_forest.TerminalInputsV1)
    (h : pair_forest.load_terminal_inputs_v1 program accounts data = .ok (.Ok inputs)) :
    ∃ fee payout, pair_forest.terminal_fee_v1 inputs.request = .ok (fee,payout) ∧
      inputs.has_fee = (fee != 0#u32) := by
  unfold pair_forest.load_terminal_inputs_v1 at h
  accepted_steps h
  all_goals
    have he := core.result.Result.Ok.inj (Result.ok_injective h)
    cases he
    exact ⟨_,_,by assumption,rfl⟩

private theorem checked_sub_eq (x y z : U64) (h : U64.checked_sub x y = some z) :
    z.val + y.val = x.val := by
  have hs := U64.checked_sub_bv_spec x y
  rw [h] at hs
  omega

/-- Reservation changes only vault balances. Withdrawal is reserved first;
the payout and exact statement fee survive into the returned fee plan. -/
theorem prepared_fee_reservation {R : Type}
    (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (inst : processor.PoolCpiRuntimeV1 R) (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (inputs : pair_forest.TerminalInputsV1)
    (rent : solana_rent.Rent) (runtime runtimeOut : R)
    (layout : pair_forest.PairForestSpendLayoutV1)
    (marker : nullifier.PlannedPairForestNullifierMarkerV1)
    (withdrawal : Option pair_forest.TerminalWithdrawalPlanV1)
    (p : vault.LegacyWithdrawalTransferPlanV1) (created : Option Usize)
    (fee : U32) (payout : Array U8 32#usize)
    (hf : pair_forest.terminal_fee_v1 inputs.request = .ok (fee,payout))
    (hn : inputs.has_fee = true)
    (h : pair_forest.prepare_terminal_marker_v1 inst program accounts inputs rent runtime =
      .ok (.Ok (layout,marker,withdrawal,some (.Spl p),created),runtimeOut)) :
    ∃ master raw, ∃ unit : U64,
      Slice.index_usize accounts 0#usize = .ok master ∧
      pair_forest.plan_terminal_fee_v1 program accounts master inputs.master inputs.request
        layout.token_start inputs.hints inputs.withdrawal false rent = .ok (.Ok (.Spl raw)) ∧
      vault.value_unit_from_decimals p.decimals = .ok (.Ok unit) ∧
      p.amount.val = fee.val * unit.val ∧ solana_pubkey.Pubkey.new_from_array payout = .ok p.destination ∧
      p.destination_after.val = p.destination_before.val + p.amount.val ∧
      p.vault_before.val + (match withdrawal with | some (.Spl w) => w.amount.val | _ => 0) = raw.vault_before.val ∧
      p.vault_after.val + p.amount.val = p.vault_before.val := by
  unfold pair_forest.prepare_terminal_marker_v1 at h
  obtain ⟨master,hm,h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨is_native,hnat,h⟩ := bind_ok_inv _ _ _ h
  pool_try
  pool_take
  pool_take
  pool_try
  pool_take
  pool_try
  pool_take
  pool_take
  pool_take
  pool_take
  pool_try
  obtain ⟨res,hplan,h⟩ := bind_ok_inv _ _ _ h
  cases res with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  | Ok planned =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
    obtain ⟨feeAfterRes,hfeeAfter,h⟩ := bind_ok_inv _ _ _ h
    cases feeAfterRes with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    | Ok feeOpt =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,Aeneas.Std.lift,bind_ok] at h
      obtain ⟨⟨made,rt⟩,hmake,h⟩ := bind_ok_inv _ _ _ h
      dsimp only [Aeneas.Std.uncurry] at h
      cases made with
      | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
      | Ok ready =>
        rcases ready with ⟨ready,createdLen⟩
        simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
        have he := core.result.Result.Ok.inj (congrArg Prod.fst (Result.ok_injective h))
        cases he
        unfold pair_forest.plan_terminal_fee_after_withdrawal_v1 at hfeeAfter
        simp only [hn, ite_true] at hfeeAfter
        obtain ⟨feeResult,hfee,hfa⟩ := bind_ok_inv _ _ _ hfeeAfter
        cases feeResult with
        | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hfa
        | Ok rawTp =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,lift] at hfa
          cases withdrawal with
          | none =>
            have hraw := Option.some.inj (core.result.Result.Ok.inj (Result.ok_injective hfa))
            cases hraw
            have hnf := fee_plan_not_native_of_spl _ _ _ _ _ _ _ _ _ _ _ hfee
            subst hnf
            obtain ⟨hpayout,unit,hunit,hamount,hpos,hvault,hdest⟩ := fee_plan_fields eqContract
              program accounts master inputs.master inputs.request _ inputs.hints inputs.withdrawal rent fee payout _ hf hfee
            exact ⟨master,_,unit,hm,hfee,hunit,hamount,hpayout,hdest,Nat.add_zero _,hvault⟩
          | some wTp =>
            cases rawTp with
            | Native np =>
              cases wTp with
              | Spl _ =>
                have hraw := Option.some.inj (core.result.Result.Ok.inj (Result.ok_injective hfa))
                cases hraw
              | Native nw =>
                cases hs : U64.checked_sub np.vault_before nw.amount with
                | none => simp only [hs] at hfa; accepted_steps hfa
                | some v1 =>
                  simp only [hs] at hfa
                  cases ht : U64.checked_sub v1 np.amount with
                  | none => simp only [ht] at hfa; accepted_steps hfa
                  | some v2 =>
                    simp only [ht] at hfa
                    accepted_steps hfa
                    all_goals (have hraw := Option.some.inj (core.result.Result.Ok.inj (Result.ok_injective hfa)); cases hraw)
            | Spl raw =>
              have hnf := fee_plan_not_native_of_spl _ _ _ _ _ _ _ _ _ _ _ hfee
              subst hnf
              cases wTp with
              | Native _ =>
                have hraw := Option.some.inj (core.result.Result.Ok.inj (Result.ok_injective hfa))
                cases hraw
                obtain ⟨hpayout,unit,hunit,hamount,hpos,hvault,hdest⟩ := fee_plan_fields eqContract
                  program accounts master inputs.master inputs.request _ inputs.hints inputs.withdrawal rent fee payout _ hf hfee
                exact ⟨master,_,unit,hm,hfee,hunit,hamount,hpayout,hdest,Nat.add_zero _,hvault⟩
              | Spl w =>
                cases hs : U64.checked_sub raw.vault_before w.amount with
                | none =>
                  simp only [hs] at hfa
                  accepted_steps hfa
                | some vb =>
                  simp only [hs] at hfa
                  cases ht : U64.checked_sub vb raw.amount with
                  | none =>
                    simp only [ht] at hfa
                    accepted_steps hfa
                  | some va =>
                    simp only [ht] at hfa
                    have hraw := pair_forest.TerminalWithdrawalPlanV1.Spl.inj
                      (Option.some.inj (core.result.Result.Ok.inj (Result.ok_injective hfa)))
                    cases hraw
                    obtain ⟨hpayout,unit,hunit,hamount,hpos,hvault,hdest⟩ := fee_plan_fields eqContract
                      program accounts master inputs.master inputs.request _ inputs.hints inputs.withdrawal rent fee payout _ hf hfee
                    exact ⟨master,_,unit,hm,hfee,hunit,hamount,hpayout,hdest,checked_sub_eq _ _ _ hs,checked_sub_eq _ _ _ ht⟩

#print axioms prepared_fee_reservation
#print axioms loaded_fee_shape
#print axioms terminal_fee_fields
#print axioms fee_plan_fields
#print axioms zero_fee_preparation
end AspisRefine.Pool.FeeV2
