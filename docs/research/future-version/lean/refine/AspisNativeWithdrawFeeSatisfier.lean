import AspisNativeWithdrawLayer1
import AspisNativeSeqSolvency

/-! Concrete non-vacuity satisfier for the native-SOL withdrawal with fee
(`native_withdraw_fee_layer1`, `AccountWriteBoundary.transferLamportsPoolFnV2`,
and `NativeTxClass.nativeWithdrawFee`).

Exhibits:
1. A concrete state-transition function `concreteNativePost : TransferLamportsPostState`
   satisfying `AspisContracts.AccountWriteBoundary.transferLamportsPoolFnV2` unconditionally
   (no auxiliary boundary-validity assumption required).
2. Concrete numerical witnesses (`rentMin = 890880`, `wAmount = 2#u32` = `2_000_000`
   lamports, `fAmount = 1#u32` = `1_000_000` lamports, `outstanding = 5` -> `2`,
   `vault_before = 5_890_880` -> `vault_mid = 3_890_880` -> `vault_after = 2_890_880`,
   `dest_before = 1_000_000` -> `3_000_000`, `payout_before = 1_000_000` -> `2_000_000`)
   jointly satisfying EVERY hypothesis of `native_withdraw_fee_layer1` and
   `NativeTxClass.nativeWithdrawFee`, and establishing `NativeVaultSolvency` before
   (`outstanding = 5`) and after (`outstanding = 2`). -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace AspisRefine.NativeSol
open Aeneas Aeneas.Std Result AspisX2
attribute [local instance] Classical.propDecidable

/-- Concrete lamport-transfer transition function realizing `TransferLamportsPostState`:
subtracts `amount` from `fromAcc.key`, adds `amount` to `toAcc.key` (when distinct),
and leaves owner, data, and every other account unchanged. -/
def concreteNativePost : TransferLamportsPostState :=
  fun fromAcc toAcc amount before k =>
    if k = fromAcc.key then
      { before k with copied_lamports := U64.wrapping_sub (before fromAcc.key).copied_lamports amount }
    else if k = toAcc.key then
      { before k with copied_lamports := U64.wrapping_add (before toAcc.key).copied_lamports amount }
    else
      before k

private theorem u64_wrapping_sub_val_of_le (a b : U64) (h : b.val ≤ a.val) :
    (U64.wrapping_sub a b).val = a.val - b.val := by
  have h1 : b.bv.toNat ≤ a.bv.toNat := h
  have h2 : a.bv.toNat < 2 ^ 64 := a.bv.isLt
  have hbv : (a.bv - b.bv).toNat = a.bv.toNat - b.bv.toNat := by
    rw [BitVec.toNat_sub]
    omega
  exact hbv

private theorem u64_wrapping_add_val_of_lt (a b : U64) (h : a.val + b.val < 2 ^ 64) :
    (U64.wrapping_add a b).val = a.val + b.val := by
  have hbv : (a.bv + b.bv).toNat = a.bv.toNat + b.bv.toNat := by
    rw [BitVec.toNat_add]
    exact Nat.mod_eq_of_lt h
  exact hbv

/-- `concreteNativePost` satisfies the corrected Pool-function boundary row
`transferLamportsPoolFnV2` unconditionally (no auxiliary boundary-validity assumption). -/
theorem concreteNativePost_satisfies_transferLamportsPoolFnV2 :
    AspisContracts.AccountWriteBoundary.transferLamportsPoolFnV2 concreteNativePost := by
  intro fromAcc toAcc amount before hNe hSubLe hAddLt _hTr
  have hFromVal := u64_wrapping_sub_val_of_le (before fromAcc.key).copied_lamports amount hSubLe
  have hToVal := u64_wrapping_add_val_of_lt (before toAcc.key).copied_lamports amount hAddLt
  have hToNeFrom : toAcc.key ≠ fromAcc.key := Ne.symm hNe
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [concreteNativePost]
    rw [if_pos rfl, hFromVal]
    omega
  · dsimp only [concreteNativePost]
    rw [if_neg hToNeFrom, if_pos rfl, hToVal]
  · dsimp only [concreteNativePost]; rw [if_pos rfl]
  · dsimp only [concreteNativePost]; rw [if_pos rfl]
  · dsimp only [concreteNativePost]; rw [if_neg hToNeFrom, if_pos rfl]
  · dsimp only [concreteNativePost]; rw [if_neg hToNeFrom, if_pos rfl]
  · intro k hk1 hk2
    dsimp only [concreteNativePost]; rw [if_neg hk1, if_neg hk2]

/-- Forward evaluation of `vault.value_to_base_units_v1` at `NATIVE_SOL_DECIMALS = 9`
for `2#u32` (= `2_000_000` lamports) and `1#u32` (= `1_000_000` lamports). -/
theorem value_to_base_units_native_two :
    vault.value_to_base_units_v1 2#u32 vault.NATIVE_SOL_DECIMALS = .ok (.Ok 2000000#u64) := by
  unfold vault.value_to_base_units_v1
  rw [value_unit_native_sol]
  have hFrom : core.convert.num.FromU64U32.from 2#u32 = 2#u64 := by decide
  have hMul : U64.checked_mul 2#u64 1000000#u64 = some 2000000#u64 := by decide
  simp only [core.result.Result.Insts.CoreOpsTry.branch, lift, bind_ok, hFrom, hMul]

theorem value_to_base_units_native_one :
    vault.value_to_base_units_v1 1#u32 vault.NATIVE_SOL_DECIMALS = .ok (.Ok 1000000#u64) := by
  unfold vault.value_to_base_units_v1
  rw [value_unit_native_sol]
  have hFrom : core.convert.num.FromU64U32.from 1#u32 = 1#u64 := by decide
  have hMul : U64.checked_mul 1#u64 1000000#u64 = some 1000000#u64 := by decide
  simp only [core.result.Result.Insts.CoreOpsTry.branch, lift, bind_ok, hFrom, hMul]

/-- Concrete satisfier for `native_withdraw_fee_layer1` and `NativeTxClass.nativeWithdrawFee`:
with `rentMin = 890_880` lamports, `wAmount = 2` (`2_000_000` lamports),
`fAmount = 1` (`1_000_000` lamports), `outstanding = 5`, `vault_before = 5_890_880`,
`dest_before = 1_000_000`, `payout_before = 1_000_000`:
all hypotheses of `native_withdraw_fee_layer1` and `NativeTxClass.nativeWithdrawFee` hold
simultaneously, and the post-state satisfies:
- `vault_after.copied_lamports = 2_890_880` (`= 890_880 + 2 * 10^6`);
- `dest_after.copied_lamports = 3_000_000`;
- `payout_after.copied_lamports = 2_000_000`;
- `NativeVaultSolvency program_id 890880 2 (after vault_account.key)`. -/
theorem native_withdraw_fee_satisfier
    {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (pkNe : PubkeyNeContract) (pkEq : PubkeyEqContract)
    (pkNeSelf : ∀ k : solana_pubkey.Pubkey,
      core.cmp.PartialEq.ne.trait_default
        solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey k k = .ok false)
    (pkEqDiff : ∀ a b : solana_pubkey.Pubkey, a ≠ b →
      solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq a b = .ok false)
    (program_id sysId : solana_pubkey.Pubkey)
    (master_account vault_account dest_account payout_account : solana_account_info.AccountInfo)
    (master : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1)
    (request : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
    (pub : aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1)
    (thints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (rent : solana_rent.Rent) (runtime : R)
    (emptyVec : alloc.vec.Vec U8) (hEmptyVec : emptyVec.deref.val = [])
    (hKeysVD : vault_account.key ≠ dest_account.key)
    (hKeysVP : vault_account.key ≠ payout_account.key)
    (hKeysDP : dest_account.key ≠ payout_account.key)
    (hPub : request.public = .Withdrawal pub)
    (hPubAmt : pub.amount = 2#u32)
    (hPubFee : pub.fee_amount = 1#u32)
    (hPayoutBytes : solana_pubkey.Pubkey.new_from_array pub.fee_payout_token_account = .ok payout_account.key)
    (hHintsVault : pair_forest.PoolV1PairForestTerminalBumpHintsV1.vault thints =
      .ok { vault_authority := 0#u8, vault_token_account := 0#u8 })
    -- Concrete AccountInfo shapes matching Solana's runtime layout
    (hVOwn : vault_account.owner = program_id)
    (hVExec : vault_account.executable = false)
    (hVSig : vault_account.is_signer = false)
    (hVWr : vault_account.is_writable = true)
    (hVEmpty : solana_account_info.AccountInfo.data_is_empty vault_account = .ok true)
    (hDOwn : dest_account.owner = sysId)
    (hDEmpty : solana_account_info.AccountInfo.data_is_empty dest_account = .ok true)
    (hDWr : dest_account.is_writable = true)
    (hDExec : dest_account.executable = false)
    (hPOwn : payout_account.owner = sysId)
    (hPEmpty : solana_account_info.AccountInfo.data_is_empty payout_account = .ok true)
    (hPWr : payout_account.is_writable = true)
    (hPExec : payout_account.executable = false)
    -- Opaque SDK evaluations on the concrete witness
    (hNat : vault.is_native_sol_identity_v1 master.identity = .ok true)
    (hAddr : vault.native_vault_address_ok_v1 program_id master_account.key vault_account.key
      (some { vault_authority := 0#u8, vault_token_account := 0#u8 }) = .ok true)
    (hSysId : solana_sdk_ids.system_program.id = .ok sysId)
    (hRent : solana_rent.Rent.minimum_balance rent 0#usize = .ok 890880#u64)
    (hVLam : solana_account_info.AccountInfo.impl.lamports vault_account = .ok 5890880#u64)
    (hDLam : solana_account_info.AccountInfo.impl.lamports dest_account = .ok 1000000#u64)
    (hPLam : solana_account_info.AccountInfo.impl.lamports payout_account = .ok 1000000#u64)
    (hTrW : account_write.transfer_lamports_v1 vault_account dest_account 2000000#u64 = .ok (.Ok ()))
    (hTrF : account_write.transfer_lamports_v1 vault_account payout_account 1000000#u64 = .ok (.Ok ())) :
    let accounts : Slice solana_account_info.AccountInfo :=
      Array.to_slice (Array.make 3#usize [vault_account, dest_account, payout_account])
    let before : NativePhysicalState := fun k =>
      if k = vault_account.key then
        { copied_owner := program_id, copied_lamports := 5890880#u64, copied_data := emptyVec }
      else if k = dest_account.key then
        { copied_owner := sysId, copied_lamports := 1000000#u64, copied_data := emptyVec }
      else
        { copied_owner := sysId, copied_lamports := 1000000#u64, copied_data := emptyVec }
    let wplan : vault.NativeWithdrawalTransferPlanV1 := {
      vault := vault_account.key, destination := dest_account.key,
      amount := 2000000#u64, vault_before := 5890880#u64, vault_after := 3890880#u64,
      destination_before := 1000000#u64, destination_after := 3000000#u64
    }
    let rawFee : vault.NativeWithdrawalTransferPlanV1 := {
      vault := vault_account.key, destination := payout_account.key,
      amount := 1000000#u64, vault_before := 5890880#u64, vault_after := 4890880#u64,
      destination_before := 1000000#u64, destination_after := 2000000#u64
    }
    let fplan : vault.NativeWithdrawalTransferPlanV1 := {
      rawFee with vault_before := 3890880#u64, vault_after := 2890880#u64
    }
    let mid := concreteNativePost vault_account dest_account wplan.amount before
    let after := concreteNativePost vault_account payout_account fplan.amount mid
    -- All hypotheses of `native_withdraw_fee_layer1` are inhabited:
    AspisContracts.AccountWriteBoundary.transferLamportsPoolFnV2 concreteNativePost ∧
    vault.plan_native_withdrawal_transfer_from_identity_v1
      program_id master_account.key master.identity vault_account dest_account dest_account.key
      2#u32 (some { vault_authority := 0#u8, vault_token_account := 0#u8 }) rent = .ok (.Ok wplan) ∧
    vault.plan_native_withdrawal_transfer_from_identity_v1
      program_id master_account.key master.identity vault_account payout_account payout_account.key
      1#u32 (some { vault_authority := 0#u8, vault_token_account := 0#u8 }) rent = .ok (.Ok rawFee) ∧
    pair_forest.plan_terminal_fee_v1 program_id accounts master_account master request
      0#usize thints true true rent = .ok (.Ok (.Native rawFee)) ∧
    pair_forest.plan_terminal_fee_after_withdrawal_v1 program_id accounts master_account master
      request 0#usize thints true true true (some (.Native wplan)) rent = .ok (.Ok (some (.Native fplan))) ∧
    pair_forest.settle_terminal_withdrawal_v1 inst runtime accounts master_account
      0#usize (some (.Native wplan)) = .ok (.Ok (), runtime) ∧
    pair_forest.settle_terminal_fee_v1 inst runtime accounts master_account
      0#usize true (.Native fplan) = .ok (.Ok (), runtime) ∧
    -- Concrete post-state values and solvency witness (outstanding 5 -> 2):
    NativeVaultSolvency program_id 890880 5 (before vault_account.key) ∧
    NativeVaultSolvency program_id 890880 2 (after vault_account.key) ∧
    (after vault_account.key).copied_lamports.val = 2890880 ∧
    (after dest_account.key).copied_lamports.val = 3000000 ∧
    (after payout_account.key).copied_lamports.val = 2000000 ∧
    -- And the concrete step inhabits `NativeTxClass.nativeWithdrawFee`:
    NativeTxClass program_id vault_account.key 890880
      { before := before, after := after, deposited := 0, withdrawn := 3 } := by
  intro accounts before wplan rawFee fplan mid after
  have hRow := concreteNativePost_satisfies_transferLamportsPoolFnV2
  have hVIdx : Slice.index_usize accounts 0#usize = .ok vault_account := rfl
  have hW1 : Std.Usize.wrapping_add 0#usize 1#usize = 1#usize := by
    cases h : (1#usize : Std.Usize)
    exact congrArg UScalar.mk (BitVec.zero_add _)
  have hW2 : Std.Usize.wrapping_add 0#usize 2#usize = 2#usize := by
    cases h : (2#usize : Std.Usize)
    exact congrArg UScalar.mk (BitVec.zero_add _)
  have hDIdx : Slice.index_usize accounts (Std.Usize.wrapping_add 0#usize 1#usize) = .ok dest_account := by
    rw [hW1]; rfl
  have hPIdx : Slice.index_usize accounts (Std.Usize.wrapping_add 0#usize 2#usize) = .ok payout_account := by
    rw [hW2]; rfl
  have hTwoNe0 : (2#u32 = 0#u32) = False := by decide
  have hOneNe0 : (1#u32 = 0#u32) = False := by decide
  have hZeroNe0 : ((0#u8 != 0#u8) : Bool) = false := by decide
  have hSubW : U64.checked_sub 5890880#u64 2000000#u64 = some 3890880#u64 := by decide
  have hAddW : U64.checked_add 1000000#u64 2000000#u64 = some 3000000#u64 := by decide
  have hSubRawF : U64.checked_sub 5890880#u64 1000000#u64 = some 4890880#u64 := by decide
  have hAddF : U64.checked_add 1000000#u64 1000000#u64 = some 2000000#u64 := by decide
  have hSubMidF : U64.checked_sub 3890880#u64 1000000#u64 = some 2890880#u64 := by decide
  have hLtW : (3890880#u64 < 890880#u64) = False := by decide
  have hLtRawF : (4890880#u64 < 890880#u64) = False := by decide
  have hLtMidF : (2890880#u64 < 890880#u64) = False := by decide
  have hWPlan : vault.plan_native_withdrawal_transfer_from_identity_v1
      program_id master_account.key master.identity vault_account dest_account dest_account.key
      2#u32 (some { vault_authority := 0#u8, vault_token_account := 0#u8 }) rent = .ok (.Ok wplan) := by
    unfold vault.plan_native_withdrawal_transfer_from_identity_v1
    simp only [hTwoNe0, hZeroNe0, ite_false, ite_true, Bool.false_eq_true,
      hNat, hAddr, hVOwn, hVExec, hVSig, hVWr, hVEmpty, hDOwn, hDEmpty, hDWr, hDExec,
      hSysId, hRent, hVLam, hDLam, pkNeSelf, pkEqDiff _ _ (Ne.symm hKeysVD),
      value_to_base_units_native_two, core.result.Result.Insts.CoreOpsTry.branch,
      lift, bind_ok, hSubW, hAddW, hLtW, wplan]
  have hRawFeePlan : vault.plan_native_withdrawal_transfer_from_identity_v1
      program_id master_account.key master.identity vault_account payout_account payout_account.key
      1#u32 (some { vault_authority := 0#u8, vault_token_account := 0#u8 }) rent = .ok (.Ok rawFee) := by
    unfold vault.plan_native_withdrawal_transfer_from_identity_v1
    simp only [hOneNe0, hZeroNe0, ite_false, ite_true, Bool.false_eq_true,
      hNat, hAddr, hVOwn, hVExec, hVSig, hVWr, hVEmpty, hPOwn, hPEmpty, hPWr, hPExec,
      hSysId, hRent, hVLam, hPLam, pkNeSelf, pkEqDiff _ _ (Ne.symm hKeysVP),
      value_to_base_units_native_one, core.result.Result.Insts.CoreOpsTry.branch,
      lift, bind_ok, hSubRawF, hAddF, hLtRawF, rawFee]
  have hRawFeeLink : pair_forest.plan_terminal_fee_v1 program_id accounts master_account master
      request 0#usize thints true true rent = .ok (.Ok (.Native rawFee)) := by
    have hTF : pair_forest.terminal_fee_v1 request = .ok (1#u32, pub.fee_payout_token_account) := by
      unfold pair_forest.terminal_fee_v1; rw [hPub]; dsimp only; rw [hPubFee]
    unfold pair_forest.plan_terminal_fee_v1
    rw [hTF, bind_ok]
    change (do
      let ai ← Slice.index_usize accounts 0#usize
      let i ← lift (Std.Usize.wrapping_add 0#usize 2#usize)
      let ai1 ← Slice.index_usize accounts i
      let p ← solana_pubkey.Pubkey.new_from_array pub.fee_payout_token_account
      let vbhv ← pair_forest.PoolV1PairForestTerminalBumpHintsV1.vault thints
      let r ← vault.plan_native_withdrawal_transfer_from_identity_v1 program_id
        master_account.key master.identity ai ai1 p 1#u32 (some vbhv) rent
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        ok (core.result.Result.Ok (pair_forest.TerminalWithdrawalPlanV1.Native val))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          pair_forest.TerminalWithdrawalPlanV1 (core.convert.FromSame
          solana_program_error.ProgramError) residual) = .ok (.Ok (.Native rawFee))
    simp [lift, hVIdx, hPIdx, hPayoutBytes, hHintsVault, hRawFeePlan,
      core.result.Result.Insts.CoreOpsTry.branch]
  have hFeeAdj : pair_forest.plan_terminal_fee_after_withdrawal_v1 program_id accounts
      master_account master request 0#usize thints true true true (some (.Native wplan)) rent =
      .ok (.Ok (some (.Native fplan))) := by
    unfold pair_forest.plan_terminal_fee_after_withdrawal_v1
    simp only [ite_true, hRawFeeLink, core.result.Result.Insts.CoreOpsTry.branch, lift, bind_ok,
      rawFee, wplan, fplan, hSubW, hSubMidF, hRent, hLtMidF, ite_false]
  have hSettleW : pair_forest.settle_terminal_withdrawal_v1 inst runtime accounts master_account
      0#usize (some (.Native wplan)) = .ok (.Ok (), runtime) := by
    unfold pair_forest.settle_terminal_withdrawal_v1
    simp only [lift, bind_ok, hVIdx, hDIdx, wplan, hTrW]
  have hSettleF : pair_forest.settle_terminal_fee_v1 inst runtime accounts master_account
      0#usize true (.Native fplan) = .ok (.Ok (), runtime) := by
    unfold pair_forest.settle_terminal_fee_v1
    simp only [ite_true, lift, bind_ok, hVIdx, hPIdx, fplan, rawFee, hTrF]
  have hBeforeVault : (before vault_account.key).copied_lamports = wplan.vault_before := by
    dsimp only [before, wplan]; rw [if_pos rfl]
  have hBeforeDest : (before dest_account.key).copied_lamports = wplan.destination_before := by
    dsimp only [before, wplan]; rw [if_neg (Ne.symm hKeysVD), if_pos rfl]
  have hBeforePayout : (before payout_account.key).copied_lamports = rawFee.destination_before := by
    dsimp only [before, rawFee]; rw [if_neg (Ne.symm hKeysVP), if_neg (Ne.symm hKeysDP)]
  have hSolvBefore : NativeVaultSolvency program_id 890880 5 (before vault_account.key) := by
    refine ⟨⟨by dsimp only [before]; rw [if_pos rfl],
      by dsimp only [before]; rw [if_pos rfl]; exact hEmptyVec⟩, ?_⟩
    dsimp only [before, NATIVE_SOL_UNIT]; rw [if_pos rfl]; dsimp only
    decide
  have hL1 := native_withdraw_fee_layer1 inst pkNe pkEq program_id master_account.key
    master.identity accounts master_account vault_account dest_account payout_account
    master request 0#usize dest_account.key payout_account.key 2#u32 1#u32
    (some { vault_authority := 0#u8, vault_token_account := 0#u8 }) thints rent
    runtime runtime runtime wplan rawFee fplan concreteNativePost before 890880
    hRow ⟨890880#u64, hRent, Nat.le_refl _⟩ hVIdx hDIdx hPIdx
    hWPlan hRawFeePlan hFeeAdj hRawFeeLink hSettleW hSettleF
    hBeforeVault hBeforeDest hBeforePayout (fun h => False.elim (hKeysDP h))
  have hSolvAfter : NativeVaultSolvency program_id 890880 2 (after vault_account.key) := by
    have hS := hL1.2.2.2.2.2.2.2.2 5 (by decide) hSolvBefore
    have hSub5 : 5 - ((2#u32).val + (1#u32).val) = 2 := by decide
    rw [hSub5] at hS
    exact hS
  have hAfterVaultLam : (after vault_account.key).copied_lamports.val = 2890880 := by
    have hDeb := hL1.2.2.2.2.1
    rw [hBeforeVault] at hDeb
    have hV5 : wplan.vault_before.val = 5890880 := by change (5890880#u64).val = 5890880; decide
    have hSum : ((2#u32).val + (1#u32).val) * NATIVE_SOL_UNIT = 3000000 := by decide
    change (after vault_account.key).copied_lamports.val + ((2#u32).val + (1#u32).val) * NATIVE_SOL_UNIT =
      wplan.vault_before.val at hDeb
    rw [hV5, hSum] at hDeb
    omega
  have hAfterDestLam : (after dest_account.key).copied_lamports.val = 3000000 := by
    have hMidDest : (mid dest_account.key).copied_lamports = U64.wrapping_add 1000000#u64 2000000#u64 := by
      dsimp only [mid, concreteNativePost, before, wplan]
      rw [if_neg (Ne.symm hKeysVD), if_pos rfl, if_neg (Ne.symm hKeysVD), if_pos rfl]
    have hAfterDest : (after dest_account.key).copied_lamports = (mid dest_account.key).copied_lamports := by
      dsimp only [after, concreteNativePost]
      rw [if_neg (Ne.symm hKeysVD), if_neg hKeysDP]
    rw [hAfterDest, hMidDest]
    decide
  have hAfterPayoutLam : (after payout_account.key).copied_lamports.val = 2000000 := by
    have hMidPay : (mid payout_account.key).copied_lamports = 1000000#u64 := by
      dsimp only [mid, concreteNativePost, before]
      rw [if_neg (Ne.symm hKeysVP), if_neg (Ne.symm hKeysDP), if_neg (Ne.symm hKeysVP), if_neg (Ne.symm hKeysDP)]
    have hAfterPay : (after payout_account.key).copied_lamports = U64.wrapping_add 1000000#u64 1000000#u64 := by
      dsimp only [after, concreteNativePost, fplan, rawFee]
      rw [if_neg (Ne.symm hKeysVP), if_pos rfl, hMidPay]
    rw [hAfterPay]
    decide
  have hCls : NativeTxClass program_id vault_account.key 890880
      { before := before, after := after, deposited := 0, withdrawn := 3 } :=
    NativeTxClass.nativeWithdrawFee inst pkNe pkEq master_account.key master.identity accounts
      master_account vault_account dest_account payout_account master request 0#usize
      dest_account.key payout_account.key 2#u32 1#u32
      (some { vault_authority := 0#u8, vault_token_account := 0#u8 }) thints rent
      runtime runtime runtime wplan rawFee fplan concreteNativePost rfl hRow
      ⟨890880#u64, hRent, Nat.le_refl _⟩ hVIdx hDIdx hPIdx
      hWPlan hRawFeePlan hFeeAdj hRawFeeLink hSettleW hSettleF
      hBeforeVault hBeforeDest hBeforePayout (fun h => False.elim (hKeysDP h))
      rfl rfl rfl
  exact ⟨hRow, hWPlan, hRawFeePlan, hRawFeeLink, hFeeAdj, hSettleW, hSettleF,
    hSolvBefore, hSolvAfter, hAfterVaultLam, hAfterDestLam, hAfterPayoutLam, hCls⟩

#print axioms concreteNativePost_satisfies_transferLamportsPoolFnV2
#print axioms value_to_base_units_native_two
#print axioms value_to_base_units_native_one
#print axioms native_withdraw_fee_satisfier
end AspisRefine.NativeSol
