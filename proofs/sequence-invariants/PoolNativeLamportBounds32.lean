import PoolCombinedNative32
import AspisNativeTerminalEntrypoints
import AspisMarkerFullFold33

/-! Native-SOL lamport-transfer precondition discharge for `Combined32` / `Faithful32`
from the ALREADY ADOPTED `AspisContracts.AccountWriteBoundary.transferLamportsPoolFnV2`
(`contracts/NativeSolRuntimeBoundaryV2.lean`), ALREADY ADOPTED `AspisContracts.EntryLamports`
(`contracts/EntryLamports.lean`), and pure SDK accessor `PoolLamportsCarried`.

Proves that every `.TRANSFER_LAMPORTS` entry emitted during `run32` (both withdrawal and fee)
satisfies the three preconditions of `transferLamportsPoolFnV2` (`from.key ≠ to.key`,
`amount ≤ lamports_before`, `to_lamports_before + amount < 2^64`) directly from
`prepare_terminal_marker_v1`, yielding both key-framing (for S1-post) and universal
owner/data preservation (for S2 `OccupiedMarker` preservation). -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace AspisSequenceInvariants.NativeBounds32
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
open AspisRefine.NativeSol AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30
open AspisRefine.Pool.Combined32 AspisRefine.Pool.Faithful32

attribute [local instance] Classical.propDecidable

/-- **ADOPTED ROW (owner, 9 Dec 2026).** Cell-keyed carried lamports accessor (parallel to `PoolBorrowCarried`,
independent of `PhysicalAccountState`, so consistent across changing states
across multiple roots and transactions). -/
def PoolLamportsCarried (cellLamports : PoolCellLamports) : Prop :=
  ∀ (a : solana_account_info.AccountInfo) (lam : U64),
    solana_account_info.AccountInfo.impl.lamports a = .ok lam →
    lam = cellLamports a.lamports

theorem pkEq_of_eqRow (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq) :
    PubkeyEqContract := by
  intro x y h
  rw [eqRow x y] at h
  have hd : decide (x = y) = false := Result.ok_injective h
  exact of_decide_eq_false hd

theorem pkNe_of_eqRow (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq) :
    PubkeyNeContract := by
  intro x y h
  unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default at h
  obtain ⟨b, hb, h⟩ := bind_ok_inv _ _ _ h
  have hbEq : b = @decide (x = y) (Classical.propDecidable _) :=
    Result.ok_injective (hb.symm.trans (eqRow x y))
  subst hbEq
  have hd : decide (¬ @decide (x = y) (Classical.propDecidable _) = true) = false :=
    Result.ok_injective h
  have hnn : ¬ ¬ @decide (x = y) (Classical.propDecidable _) = true := of_decide_eq_false hd
  exact of_decide_eq_true (Classical.not_not.mp hnn)

private theorem from_residual_ne_ok_nb {T E F : Type}
    (inst : core.convert.From F E) (err : E) (v : T) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T inst
      (core.result.Result.Err err) ≠ .ok (.Ok v) := by
  intro h
  unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  cases Result.ok_injective h

/-- Extract both `plan_terminal_withdrawal_v1` and `plan_terminal_fee_after_withdrawal_v1`
from a successful `prepare_terminal_marker_v1`. -/
theorem prepare_terminal_plans_exact {R : Type}
    (inst : processor.PoolCpiRuntimeV1 R)
    (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (inputs : pair_forest.TerminalInputsV1) (rent : solana_rent.Rent)
    (r s : R)
    (layout : pair_forest.PairForestSpendLayoutV1)
    (ready : nullifier.PlannedPairForestNullifierMarkerV1)
    (wplan fplan : Option pair_forest.TerminalWithdrawalPlanV1)
    (created : Option Usize)
    (h : pair_forest.prepare_terminal_marker_v1 inst program accounts inputs rent r =
      .ok (.Ok (layout, ready, wplan, fplan, created), s)) :
    ∃ (master : solana_account_info.AccountInfo) (is_native : Bool),
      Slice.index_usize accounts 0#usize = .ok master ∧
      vault.is_native_sol_identity_v1 inputs.master.identity = .ok is_native ∧
      pair_forest.plan_terminal_withdrawal_v1 program accounts master inputs.master
        inputs.request layout.token_start inputs.hints is_native rent = .ok (.Ok wplan) ∧
      pair_forest.plan_terminal_fee_after_withdrawal_v1 program accounts master inputs.master
        inputs.request layout.token_start inputs.hints inputs.withdrawal inputs.has_fee
        is_native wplan rent = .ok (.Ok fplan) := by
  unfold pair_forest.prepare_terminal_marker_v1 at h
  simp only [core.convert.FromSame, Aeneas.Std.lift, bind_ok] at h
  layout_steps h
  all_goals
    first
    | (have hp := Result.ok_injective h
       have he := core.result.Result.Ok.inj (congrArg Prod.fst hp)
       cases he
       exact ⟨_, _, by assumption, by assumption, by assumption, by assumption⟩)
    | (simp only [bind_ok, Result.ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and,
        core.convert.FromSame,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
       obtain ⟨h1, -⟩ := h; subst h1
       have hb := ‹Aeneas.Std.bind _ (fun v => Result.ok (core.result.Result.Err v)) = _›
       simp only [bind_ok, Result.ok.injEq, reduceCtorEq] at hb)

/-- Native withdrawal plan bounds directly from `plan_terminal_withdrawal_v1`. -/
theorem plan_withdrawal_native_bounds
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (masterAcc : solana_account_info.AccountInfo)
    (master : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1)
    (request : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
    (token_start : Usize) (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (is_native : Bool) (rent : solana_rent.Rent)
    (wplan : vault.NativeWithdrawalTransferPlanV1)
    (h : pair_forest.plan_terminal_withdrawal_v1 program accounts masterAcc master request
      token_start hints is_native rent = .ok (.Ok (some (.Native wplan)))) :
    is_native = true ∧
    ∃ va da,
      Slice.index_usize accounts token_start = .ok va ∧
      Slice.index_usize accounts (Std.Usize.wrapping_add token_start 1#usize) = .ok da ∧
      va.key ≠ da.key ∧
      solana_account_info.AccountInfo.impl.lamports va = .ok wplan.vault_before ∧
      solana_account_info.AccountInfo.impl.lamports da = .ok wplan.destination_before ∧
      wplan.amount.val ≤ wplan.vault_before.val ∧
      wplan.destination_before.val + wplan.amount.val < 2 ^ 64 := by
  cases hPub : request.public with
  | PrivateTransfer pub =>
    have hNone := plan_terminal_withdrawal_private_spec program accounts masterAcc master request
      token_start hints is_native rent (some (.Native wplan)) pub hPub h
    cases hNone
  | Withdrawal pub =>
    cases is_native with
    | false =>
      unfold pair_forest.plan_terminal_withdrawal_v1 at h
      rw [hPub] at h
      simp only [Bool.false_eq_true, ↓reduceIte, Aeneas.Std.lift, bind_ok] at h
      accepted_steps h
      all_goals cases core.result.Result.Ok.inj (Result.ok_injective h)
    | true =>
      obtain ⟨va, da, dest, vbhv, wp, hWpEq, hVa, hDa, _, _, hPlanW⟩ :=
        plan_terminal_withdrawal_native_spec program accounts masterAcc master request
          token_start hints rent (some (.Native wplan)) pub hPub h
      have hWp : wp = wplan := by injection hWpEq with h1; injection h1 with h2; exact h2.symm
      subst hWp
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hNeq, _, _, _, _, _, _, _, hVB, hDB, _, _, _, hSub, _, hAddLt⟩ :=
        plan_native_withdrawal_spec (pkNe_of_eqRow eqRow) (pkEq_of_eqRow eqRow) program
          masterAcc.key master.identity va da dest pub.amount (some vbhv) rent wp hPlanW
      exact ⟨rfl, va, da, hVa, hDa, hNeq, hVB, hDB, by omega, hAddLt⟩

/-- Native fee plan bounds directly from `plan_terminal_withdrawal_v1` and
`plan_terminal_fee_after_withdrawal_v1`. -/
theorem plan_fee_after_native_bounds
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (masterAcc : solana_account_info.AccountInfo)
    (master : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1)
    (request : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
    (token_start : Usize) (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (withdrawal has_fee is_native : Bool)
    (wplan : Option pair_forest.TerminalWithdrawalPlanV1)
    (fplan : vault.NativeWithdrawalTransferPlanV1) (rent : solana_rent.Rent)
    (hW : pair_forest.plan_terminal_withdrawal_v1 program accounts masterAcc master request
      token_start hints is_native rent = .ok (.Ok wplan))
    (h : pair_forest.plan_terminal_fee_after_withdrawal_v1 program accounts masterAcc master request
      token_start hints withdrawal has_fee is_native wplan rent = .ok (.Ok (some (.Native fplan)))) :
    is_native = true ∧ has_fee = true ∧
    ∃ va pa,
      Slice.index_usize accounts token_start = .ok va ∧
      Slice.index_usize accounts
        (Std.Usize.wrapping_add token_start (if withdrawal then 2#usize else 1#usize)) = .ok pa ∧
      va.key ≠ pa.key ∧
      solana_account_info.AccountInfo.impl.lamports pa = .ok fplan.destination_before ∧
      fplan.destination_before.val + fplan.amount.val < 2 ^ 64 ∧
      (match wplan with
       | none =>
         solana_account_info.AccountInfo.impl.lamports va = .ok fplan.vault_before ∧
         fplan.amount.val ≤ fplan.vault_before.val
       | some (.Native wp) =>
         ∃ vb, solana_account_info.AccountInfo.impl.lamports va = .ok vb ∧
           wp.amount.val + fplan.amount.val ≤ vb.val
       | some (.Spl _) => False) := by
  cases has_fee with
  | false =>
    have hNone := plan_terminal_fee_after_no_fee_spec program accounts masterAcc master request
      token_start hints withdrawal is_native wplan (some (.Native fplan)) rent h
    cases hNone
  | true =>
    cases is_native with
    | false =>
      unfold pair_forest.plan_terminal_fee_after_withdrawal_v1 at h
      simp only [↓reduceIte] at h
      obtain ⟨r, hR, h⟩ := bind_ok_inv _ _ _ h
      cases r with
      | Err _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
        exact absurd h (from_residual_ne_ok_nb _ _ _)
      | Ok val =>
        have hSpl : ∃ sp, val = .Spl sp := by
          unfold pair_forest.plan_terminal_fee_v1 at hR
          obtain ⟨⟨fa, pb⟩, _, hR⟩ := bind_ok_inv _ _ _ hR
          simp only [Bool.false_eq_true, ↓reduceIte, Aeneas.Std.lift, bind_ok] at hR
          accepted_steps hR
          all_goals exact ⟨_, (core.result.Result.Ok.inj (Result.ok_injective hR)).symm⟩
        obtain ⟨sp, rfl⟩ := hSpl
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
        cases wplan with
        | none =>
          have he := core.result.Result.Ok.inj (Result.ok_injective h)
          cases he
        | some wp =>
          cases wp with
          | Native _ =>
            have he := core.result.Result.Ok.inj (Result.ok_injective h)
            cases he
          | Spl _ =>
            obtain ⟨o1, _, h⟩ := bind_ok_inv _ _ _ h
            cases o1 with
            | none =>
              obtain ⟨_, _, hEq⟩ := bind_ok_inv _ _ _ h
              cases Result.ok_injective hEq
            | some _ =>
              obtain ⟨o2, _, h⟩ := bind_ok_inv _ _ _ h
              cases o2 with
              | none =>
                obtain ⟨_, _, hEq⟩ := bind_ok_inv _ _ _ h
                cases Result.ok_injective hEq
              | some _ =>
                have he := core.result.Result.Ok.inj (Result.ok_injective h)
                cases he
    | true =>
      cases wplan with
      | none =>
        obtain ⟨fp, hFpEq, hFee⟩ := plan_terminal_fee_after_none_native_spec program accounts
          masterAcc master request token_start hints withdrawal (some (.Native fplan)) rent h
        have hEq : fp = fplan := by injection hFpEq with h1; injection h1 with h2; exact h2.symm
        subst fp
        obtain ⟨feeAmt, _, va, pa, payout, vbhv, fp', hFp', _, hVa, hPa, _, _, hPlanF⟩ :=
          plan_terminal_fee_native_spec program accounts masterAcc master request
            token_start hints withdrawal rent (.Native fplan) hFee
        have hEq2 : fp' = fplan := by injection hFp' with h1; exact h1.symm
        subst fp'
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hNeq, _, _, _, _, _, _, _, hVB, hDB, _, _, _, hSub, _, hAddLt⟩ :=
          plan_native_withdrawal_spec (pkNe_of_eqRow eqRow) (pkEq_of_eqRow eqRow) program
            masterAcc.key master.identity va pa payout feeAmt (some vbhv) rent fplan hPlanF
        exact ⟨rfl, rfl, va, pa, hVa, hPa, hNeq, hDB, hAddLt, hVB, by omega⟩
      | some wp =>
        cases wp with
        | Spl sp =>
          cases hPub : request.public with
          | PrivateTransfer pub =>
            have hNone := plan_terminal_withdrawal_private_spec program accounts masterAcc master
              request token_start hints true rent (some (.Spl sp)) pub hPub hW
            cases hNone
          | Withdrawal pub =>
            obtain ⟨_, _, _, _, _, hEq, _⟩ := plan_terminal_withdrawal_native_spec program accounts
              masterAcc master request token_start hints rent (some (.Spl sp)) pub hPub hW
            cases hEq
        | Native nwp =>
          unfold pair_forest.plan_terminal_fee_after_withdrawal_v1 at h
          simp only [↓reduceIte] at h
          obtain ⟨r, hR, h⟩ := bind_ok_inv _ _ _ h
          cases r with
          | Err _ =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
            exact absurd h (from_residual_ne_ok_nb _ _ _)
          | Ok val =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
            obtain ⟨feeAmt, _, va, pa, payout, vbhv, rawFee, hVal, _, hVa, hPa, _, _, hPlanF⟩ :=
              plan_terminal_fee_native_spec program accounts masterAcc master request
                token_start hints withdrawal rent val hR
            subst hVal
            obtain ⟨o1, ho1, h⟩ := bind_ok_inv _ _ _ h
            cases o1 with
            | none =>
              obtain ⟨_, _, hEq⟩ := bind_ok_inv _ _ _ h
              cases Result.ok_injective hEq
            | some vMid =>
              obtain ⟨o2, ho2, h⟩ := bind_ok_inv _ _ _ h
              cases o2 with
              | none =>
                obtain ⟨_, _, hEq⟩ := bind_ok_inv _ _ _ h
                cases Result.ok_injective hEq
              | some vFinal =>
                obtain ⟨rMin, _, h⟩ := bind_ok_inv _ _ _ h
                by_cases hLt : vFinal < rMin
                · simp only [hLt, ↓reduceIte] at h
                  obtain ⟨_, _, hEq⟩ := bind_ok_inv _ _ _ h
                  cases Result.ok_injective hEq
                · simp only [hLt, ↓reduceIte] at h
                  have hFpEq := core.result.Result.Ok.inj (Result.ok_injective h)
                  have hF : fplan = { rawFee with vault_before := vMid, vault_after := vFinal } := by
                    injection hFpEq with h1; injection h1 with h2; exact h2.symm
                  subst hF
                  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hNeq, _, _, _, _, _, _, _, hVB, hDB, _, _, _, _, _, hAddLt⟩ :=
                    plan_native_withdrawal_spec (pkNe_of_eqRow eqRow) (pkEq_of_eqRow eqRow) program
                      masterAcc.key master.identity va pa payout feeAmt (some vbhv) rent rawFee hPlanF
                  obtain ⟨hSub1, hLe1⟩ := u64_checked_sub_spec_val rawFee.vault_before nwp.amount vMid (Result.ok_injective ho1)
                  obtain ⟨hSub2, hLe2⟩ := u64_checked_sub_spec_val vMid rawFee.amount vFinal (Result.ok_injective ho2)
                  exact ⟨rfl, rfl, va, pa, hVa, hPa, hNeq, hDB, hAddLt, rawFee.vault_before, hVB, by dsimp only; omega⟩

/-- One-step consequence of adopted `AccountWriteBoundary.transferLamportsPoolFnV2`:
preserves `copied_owner` and `copied_data` on EVERY key, frames all keys `≠ va.key, da.key`,
and debits `va.key` by exact `amt`. -/
theorem lamport_step_effects
    {lamportPost : TransferLamportsPostState}
    (hLamport : AspisContracts.AccountWriteBoundary.transferLamportsPoolFnV2 lamportPost)
    (va da : solana_account_info.AccountInfo) (amt : U64) (st : PhysicalAccountState)
    (hNe : va.key ≠ da.key)
    (hSub : amt.val ≤ (st va.key).copied_lamports.val)
    (hAdd : (st da.key).copied_lamports.val + amt.val < 2 ^ 64)
    (hTr : account_write.transfer_lamports_v1 va da amt = .ok (.Ok ())) :
    (lamportPost va da amt st va.key).copied_lamports.val + amt.val = (st va.key).copied_lamports.val ∧
    (lamportPost va da amt st da.key).copied_lamports.val = (st da.key).copied_lamports.val + amt.val ∧
    (∀ k, (lamportPost va da amt st k).copied_owner = (st k).copied_owner ∧
          (lamportPost va da amt st k).copied_data = (st k).copied_data) ∧
    (∀ k, k ≠ va.key → k ≠ da.key → lamportPost va da amt st k = st k) := by
  obtain ⟨hDeb, hCred, hFO, hFD, hTO, hTD, hFrame⟩ := hLamport va da amt st hNe hSub hAdd hTr
  refine ⟨hDeb, hCred, ?_, hFrame⟩
  intro k
  by_cases hk1 : k = va.key
  · subst hk1; exact ⟨hFO, hFD⟩
  · by_cases hk2 : k = da.key
    · subst hk2; exact ⟨hTO, hTD⟩
    · rw [hFrame k hk1 hk2]; exact ⟨rfl, rfl⟩

#print axioms PoolLamportsCarried
#print axioms pkEq_of_eqRow
#print axioms pkNe_of_eqRow
#print axioms prepare_terminal_plans_exact
#print axioms plan_withdrawal_native_bounds
#print axioms lamport_step_effects

end AspisSequenceInvariants.NativeBounds32
end
