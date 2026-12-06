import AspisMarkerPrepareFold33
import AspisPoolRangeAccountKeys
import AspisPoolInstructionFrame
import AspisTerminalFeeV2

noncomputable section
namespace AspisRefine.State.MarkerFold33.FeeV3
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool AspisRefine.Payment
open AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30 AspisRefine.Pool.Faithful31

local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-- Shape of the emitted fee helper: the five cloned accounts at the indices
start, start+1, start+4+shift, start+2+shift, start+3+shift feed one exact
withdrawal-style settlement at relative start 0. Position 1 is a clone of the vault
account and position 2 a clone of the payout account. -/
theorem idx5 {α : Type} (a b c d e : α) :
    Array.index_usize (Array.make 5#usize [a,b,c,d,e] (by simp)) 0#usize = .ok a ∧
    Array.index_usize (Array.make 5#usize [a,b,c,d,e] (by simp)) 1#usize = .ok b ∧
    Array.index_usize (Array.make 5#usize [a,b,c,d,e] (by simp)) 2#usize = .ok c ∧
    Array.index_usize (Array.make 5#usize [a,b,c,d,e] (by simp)) 3#usize = .ok d ∧
    Array.index_usize (Array.make 5#usize [a,b,c,d,e] (by simp)) 4#usize = .ok e := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> rfl

theorem fee_helper_shape {R : Type}
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (inst : processor.PoolCpiRuntimeV1 R) (runtime runtimeOut : R)
    (accounts : Slice solana_account_info.AccountInfo) (master : solana_account_info.AccountInfo)
    (start : Usize) (withdrawal : Bool) (p : vault.LegacyWithdrawalTransferPlanV1)
    (h : pair_forest.settle_terminal_fee_v1 inst runtime accounts master start withdrawal (.Spl p) =
      .ok (.Ok (),runtimeOut)) :
    ∃ (s : Slice solana_account_info.AccountInfo) (a1 a2 : solana_account_info.AccountInfo),
      Slice.index_usize accounts (Usize.wrapping_add start 1#usize) = .ok a1 ∧
      Slice.index_usize accounts (Usize.wrapping_add (Usize.wrapping_add start 4#usize)
        (core.convert.num.FromUsizeBool.from withdrawal)) = .ok a2 ∧
      Slice.index_usize s 1#usize = .ok a1 ∧ Slice.index_usize s 2#usize = .ok a2 ∧
      pair_forest.settle_terminal_withdrawal_v1 inst runtime s master 0#usize (some (.Spl p)) =
        .ok (.Ok (),runtimeOut) := by
  unfold pair_forest.settle_terminal_fee_v1 pair_forest.terminal_fee_account_indices_v1 at h
  simp only [Aeneas.Std.lift, bind_ok] at h
  obtain ⟨i0,i1,i2,i3,i4⟩ := idx5 start (Usize.wrapping_add start 1#usize)
    (Usize.wrapping_add (Usize.wrapping_add start 4#usize) (core.convert.num.FromUsizeBool.from withdrawal))
    (Usize.wrapping_add (Usize.wrapping_add start 2#usize) (core.convert.num.FromUsizeBool.from withdrawal))
    (Usize.wrapping_add (Usize.wrapping_add start 3#usize) (core.convert.num.FromUsizeBool.from withdrawal))
  rw [i0,i1,i2,i3,i4] at h
  simp only [bind_ok] at h
  obtain ⟨ai,hai,h1⟩ := bind_ok_inv _ _ _ h
  obtain ⟨⟨ai1,b1⟩,hc1,h2⟩ := bind_ok_inv _ _ _ h1
  obtain ⟨ai2,hai2,h3⟩ := bind_ok_inv _ _ _ h2
  obtain ⟨⟨ai3,b3⟩,hc3,h4⟩ := bind_ok_inv _ _ _ h3
  obtain ⟨ai4,hai4,h5⟩ := bind_ok_inv _ _ _ h4
  obtain ⟨⟨ai5,b5⟩,hc5,h6⟩ := bind_ok_inv _ _ _ h5
  obtain ⟨ai6,hai6,h7⟩ := bind_ok_inv _ _ _ h6
  obtain ⟨⟨ai7,b7⟩,hc7,h8⟩ := bind_ok_inv _ _ _ h7
  obtain ⟨ai8,hai8,h9⟩ := bind_ok_inv _ _ _ h8
  obtain ⟨⟨ai9,b9⟩,hc9,h10⟩ := bind_ok_inv _ _ _ h9
  have e3 := clone _ _ _ hc3
  have e5 := clone _ _ _ hc5
  subst e3 e5
  refine ⟨_,_,_,hai2,hai4,?_,?_,h10⟩ <;> rfl

private theorem small_add (x y : Usize) (h : x.val + y.val ≤ 32) :
    (Usize.wrapping_add x y).val = x.val + y.val := by
  rw [Usize.wrapping_add_val_eq]
  have hs : 32 < Usize.size := by scalar_tac
  exact Nat.mod_eq_of_lt (by simpa using (show x.val + y.val < Usize.size by omega))

/-- The optional fee transfer is exactly one settlement call on the five cloned accounts. It writes
only the vault and the payout token accounts: every account strictly before the token section
reads back unchanged in the fold. -/
theorem fee_settlement_prefix_frame
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (execute : SignedCopyTwoSemantics)
    (boundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyTwo execute)
    (u : InvocationPostState) (s : SignedInvocationPostState) (v : InvocationPostState)
    (w : WriteDataPostState) (frame : AspisContracts.RuntimeCpi.poolFrame execute s)
    (before : PhysicalAccountState)
    (r after : processor.SolanaPoolCpiRuntimeV1)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (inputs : pair_forest.TerminalInputsV1)
    (plannerMaster settlementMaster : solana_account_info.AccountInfo)
    (start : Usize) (withdrawal : Bool) (rent : solana_rent.Rent)
    (plan raw : vault.LegacyWithdrawalTransferPlanV1)
    (unique : processor.require_unique_accounts accounts = .ok (.Ok ()))
    (hstart : start.val ≤ 12)
    (planned : pair_forest.plan_terminal_fee_v1 program accounts plannerMaster inputs.master
      inputs.request start inputs.hints withdrawal false rent = .ok (.Ok (.Spl raw)))
    (hins : plan.instruction = raw.instruction) (hvault : plan.vault = raw.vault)
    (hdest : plan.destination = raw.destination)
    (calls : List (CallRecord processor.SolanaPoolCpiRuntimeV1))
    (h : pair_forest.settle_terminal_fee_v1 (logged solana) (r,[]) accounts settlementMaster start
      withdrawal (.Spl plan) = .ok (.Ok (),(after,calls))) :
    ∀ i account, i.val < start.val → Slice.index_usize accounts i = .ok account →
      fold u s v w before (calls.map Entry.pool) account.key = before account.key := by
  have writable : ∀ key, instructionWritable plan.instruction key ↔ key = plan.vault ∨ key = plan.destination := by
    unfold pair_forest.plan_terminal_fee_v1 at planned
    simp only [Bool.false_eq_true, ite_false] at planned
    accepted_steps planned
    all_goals
      have hre := pair_forest.TerminalWithdrawalPlanV1.Spl.inj (core.result.Result.Ok.inj (Result.ok_injective planned))
      cases hre
      cases ‹core.result.Result vault.LegacyWithdrawalTransferPlanV1 solana_program_error.ProgramError› with
      | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch] at *
      | Ok raw' =>
        have hraw' := core.ops.control_flow.ControlFlow.Continue.inj (Result.ok_injective ‹core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok raw') = _›)
        cases hraw'
        have wr := identity_plan_writable eqRow metas _ _ _ _ _ _ _ raw (by assumption)
        rw [hins,hvault,hdest]; exact wr
  obtain ⟨tk,a1,a2,hi1,hi2,ht1,ht2,hs⟩ := fee_helper_shape clone _ _ _ accounts settlementMaster start
    withdrawal plan h
  obtain ⟨_,tokenAccounts,infos,back,poolBytes,x,y,range,hInfos,hpool,hcall,delta⟩ :=
    settle_withdrawal_calls_exact (logged solana) (r,[]) (after,calls) tk settlementMaster 0#usize plan hs
  obtain ⟨va,da,hva,hda,hvk,hdk⟩ := delta_account_keys eqRow tokenAccounts plan _ _ delta
  obtain ⟨hv1,hv2⟩ := range_account_index tk tokenAccounts 0#usize (Usize.wrapping_add 0#usize 5#usize) 1#usize va range hva
  obtain ⟨hd1,hd2⟩ := range_account_index tk tokenAccounts 0#usize (Usize.wrapping_add 0#usize 5#usize) 2#usize da range hda
  have e1 : Usize.wrapping_add 0#usize 1#usize = 1#usize := by
    apply UScalar.val_eq_imp; rw [small_add _ _ (by simp)]; simp
  have e2 : Usize.wrapping_add 0#usize 2#usize = 2#usize := by
    apply UScalar.val_eq_imp; rw [small_add _ _ (by simp)]; simp
  rw [e1] at hv2
  rw [e2] at hd2
  have hva' : va = a1 := Result.ok_injective (hv2.symm.trans ht1)
  have hda' : da = a2 := Result.ok_injective (hd2.symm.trans ht2)
  subst hva' hda'
  have hb : (core.convert.num.FromUsizeBool.from withdrawal).val ≤ 1 := by cases withdrawal <;> decide
  have s1 := small_add start 1#usize (by simp; omega)
  have s4 := small_add start 4#usize (by simp; omega)
  have s5 := small_add (Usize.wrapping_add start 4#usize) (core.convert.num.FromUsizeBool.from withdrawal)
    (by simp at s4 ⊢; omega)
  simp only [UScalar.ofNatCore_val_eq] at s1 s4 s5
  intro i account hi hacc
  have dv : account.key ≠ va.key := unique_accounts_disjoint eqRow accounts unique i _ account va
    (by intro he; have := congrArg UScalar.val he; omega) hacc hi1
  have dd : account.key ≠ da.key := unique_accounts_disjoint eqRow accounts unique i _ account da
    (by intro he; have := congrArg UScalar.val he; omega) hacc hi2
  exact settlement_fold_frame execute boundary u s v w frame before r after tk settlementMaster 0#usize plan
    writable calls hs account.key (by rw [← hvk]; exact dv) (by rw [← hdk]; exact dd)

#print axioms fee_settlement_prefix_frame

private theorem checked_sub_eq' (x y z : U64) (h : U64.checked_sub x y = some z) :
    z.val + y.val = x.val := by
  have hs := U64.checked_sub_bv_spec x y
  rw [h] at hs
  omega

theorem prepared_fee_plan_source {R : Type}
    (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (inst : processor.PoolCpiRuntimeV1 R) (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (inputs : pair_forest.TerminalInputsV1)
    (rent : solana_rent.Rent) (runtime runtimeOut : R)
    (layout : pair_forest.PairForestSpendLayoutV1)
    (marker : nullifier.PlannedPairForestNullifierMarkerV1)
    (withdrawal : Option pair_forest.TerminalWithdrawalPlanV1)
    (p : vault.LegacyWithdrawalTransferPlanV1) (created : Option Usize)
    (hn : inputs.has_fee = true)
    (h : pair_forest.prepare_terminal_marker_v1 inst program accounts inputs rent runtime =
      .ok (.Ok (layout,marker,withdrawal,some (.Spl p),created),runtimeOut)) :
    ∃ master raw,
      Slice.index_usize accounts 0#usize = .ok master ∧
      pair_forest.plan_terminal_fee_v1 program accounts master inputs.master inputs.request
        layout.token_start inputs.hints inputs.withdrawal false rent = .ok (.Ok (.Spl raw)) ∧
      p.instruction = raw.instruction ∧ p.vault = raw.vault ∧ p.destination = raw.destination := by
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
            have hnf := AspisRefine.Pool.FeeV2.fee_plan_not_native_of_spl _ _ _ _ _ _ _ _ _ _ _ hfee
            subst hnf
            exact ⟨master,_,hm,hfee,rfl,rfl,rfl⟩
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
              have hnf := AspisRefine.Pool.FeeV2.fee_plan_not_native_of_spl _ _ _ _ _ _ _ _ _ _ _ hfee
              subst hnf
              cases wTp with
              | Native _ =>
                have hraw := Option.some.inj (core.result.Result.Ok.inj (Result.ok_injective hfa))
                cases hraw
                exact ⟨master,_,hm,hfee,rfl,rfl,rfl⟩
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
                    exact ⟨master,_,hm,hfee,rfl,rfl,rfl⟩


#print axioms prepared_fee_plan_source
/-- Shape of the emitted fee planner: the identity planner is run on the five cloned accounts,
with the vault at position 1 and the payout at position 2 (clones of the accounts at
start+1 and start+4+shift). -/
theorem fee_plan_shape
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (masterAccount : solana_account_info.AccountInfo)
    (master : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1)
    (request : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
    (start : Usize) (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1) (withdrawal : Bool)
    (rent : solana_rent.Rent)
    (raw : vault.LegacyWithdrawalTransferPlanV1)
    (h : pair_forest.plan_terminal_fee_v1 program accounts masterAccount master request start hints
      withdrawal false rent = .ok (.Ok (.Spl raw))) :
    ∃ (s : Slice solana_account_info.AccountInfo) (a1 a2 : solana_account_info.AccountInfo)
      (payout : solana_pubkey.Pubkey) (fee : U32) (vh : vault.VaultBumpHintsV1),
      Slice.index_usize accounts (Usize.wrapping_add start 1#usize) = .ok a1 ∧
      Slice.index_usize accounts (Usize.wrapping_add (Usize.wrapping_add start 4#usize)
        (core.convert.num.FromUsizeBool.from withdrawal)) = .ok a2 ∧
      Slice.index_usize s 1#usize = .ok a1 ∧ Slice.index_usize s 2#usize = .ok a2 ∧
      vault.plan_legacy_withdrawal_transfer_from_identity_v1 program masterAccount.key master.identity
        s payout fee (some vh) = .ok (.Ok raw) := by
  unfold pair_forest.plan_terminal_fee_v1 pair_forest.terminal_fee_account_indices_v1 at h
  obtain ⟨⟨fee,payoutBytes⟩,hfv,h⟩ := bind_ok_inv _ _ _ h
  simp only [Bool.false_eq_true, ite_false, Aeneas.Std.lift, bind_ok] at h
  obtain ⟨i0,i1,i2,i3,i4⟩ := idx5 start (Usize.wrapping_add start 1#usize)
    (Usize.wrapping_add (Usize.wrapping_add start 4#usize) (core.convert.num.FromUsizeBool.from withdrawal))
    (Usize.wrapping_add (Usize.wrapping_add start 2#usize) (core.convert.num.FromUsizeBool.from withdrawal))
    (Usize.wrapping_add (Usize.wrapping_add start 3#usize) (core.convert.num.FromUsizeBool.from withdrawal))
  rw [i0,i1,i2,i3,i4] at h
  simp only [bind_ok] at h
  obtain ⟨ai,hai,h1⟩ := bind_ok_inv _ _ _ h
  obtain ⟨⟨ai1,b1⟩,hc1,h2⟩ := bind_ok_inv _ _ _ h1
  obtain ⟨ai2,hai2,h3⟩ := bind_ok_inv _ _ _ h2
  obtain ⟨⟨ai3,b3⟩,hc3,h4⟩ := bind_ok_inv _ _ _ h3
  obtain ⟨ai4,hai4,h5⟩ := bind_ok_inv _ _ _ h4
  obtain ⟨⟨ai5,b5⟩,hc5,h6⟩ := bind_ok_inv _ _ _ h5
  obtain ⟨ai6,hai6,h7⟩ := bind_ok_inv _ _ _ h6
  obtain ⟨⟨ai7,b7⟩,hc7,h8⟩ := bind_ok_inv _ _ _ h7
  obtain ⟨ai8,hai8,h9⟩ := bind_ok_inv _ _ _ h8
  obtain ⟨⟨ai9,b9⟩,hc9,h10⟩ := bind_ok_inv _ _ _ h9
  have e3 := clone _ _ _ hc3
  have e5 := clone _ _ _ hc5
  have e9 := clone _ _ _ hc9
  subst e3 e5 e9
  obtain ⟨ai10,hai10,h10'⟩ := bind_ok_inv _ _ _ h10
  have e10 : ai10 = ai9 := Result.ok_injective (hai10.symm.trans (idx5 ai1 ai3 ai5 ai7 ai9).2.2.2.2)
  subst e10
  obtain ⟨r,hr,h11⟩ := bind_ok_inv _ _ _ h10'
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h11
  | Ok u =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h11
    obtain ⟨pk,hpk,h13⟩ := bind_ok_inv _ _ _ h11
    obtain ⟨vb,hvb,h14⟩ := bind_ok_inv _ _ _ h13
    obtain ⟨res,hplan,h15⟩ := bind_ok_inv _ _ _ h14
    cases res with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h15
    | Ok p =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h15
      have hp := pair_forest.TerminalWithdrawalPlanV1.Spl.inj (core.result.Result.Ok.inj (Result.ok_injective h15))
      subst hp
      exact ⟨_,_,_,pk,fee,vb,hai2,hai4,rfl,rfl,hplan⟩

end AspisRefine.State.MarkerFold33.FeeV3
end
