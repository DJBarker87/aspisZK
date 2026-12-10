import E2ENativeExhaustedJoin
import AspisNativeWithdrawFeeSatisfier
import AspisWithdrawLayout20

/-!
# E2ENativeWithdrawNonVacuity — Real-Shaped 15-Account Non-Vacuity for Repaired `VaultProjectedNativeTxClass.nativeWithdraw`

Exhibits a concrete, real-shaped 15-account Native SOL withdrawal (`wit = 2` = `2_000_000` lamports,
`rentMin = 890_880` lamports, `vault_before = 5_890_880 → 3_890_880`, `dest_before = 1_000_000 →
3_000_000`, `payer_before = 10_000_000 → 9_995_000` paying a 5,000-lamport transaction fee):

1. **Forward execution of the translated Pool custody & layout code** (`AspisX2/Funs.lean`):
   - `unique_fifteen`: `processor.require_unique_accounts (Entry15 a) = .ok (.Ok ())`;
   - `layout_native_withdraw15`: `pair_forest.plan_pair_forest_spend_layout_v1 ... = .ok (.Ok (LayoutNative15 header))`
     with `token_start = 11#usize` (`a 11 = vault`, `a 12 = dest`, `a 13 = verifier_checkpoint`, `a 14 = delivery_sysvar`);
   - `native_withdraw15_plan_and_settle`: forward evaluation of
     `vault.plan_native_withdrawal_transfer_from_identity_v1`,
     `pair_forest.plan_terminal_withdrawal_v1`,
     `pair_forest.plan_terminal_fee_after_withdrawal_v1` (`none`), and
     `pair_forest.settle_terminal_withdrawal_v1`;
   - `prepare_native_withdraw15`: forward evaluation of `pair_forest.prepare_terminal_marker_v1`;
   - `terminal_entry_native_withdraw15`: forward evaluation of
     `pair_forest.process_pair_forest_terminal_with_host_v1`.
2. **Every premise of repaired `VaultProjectedNativeTxClass.nativeWithdraw` is met simultaneously**:
   - `hRow` discharged unconditionally via `concreteNativePost_satisfies_transferLamportsPoolFnV2`;
   - `hBeforeSync` (scoped to `Entry15 a`) discharged from `Function.Injective (fun i => (a i).key)`;
   - `VaultProjectedNativeTxClass program_id (a 11).key 890880 t 0 2` inhabited;
   - `vault_projected_sequence_solvency_additive` instantiated on `[t]`.
3. **Simultaneous refutation of BOTH Findings 1a and 1b on the EXACT SAME `(Entry15 a, t)`**:
   - Finding 1a: `t.1.after ≠ concreteNativePost (a 11) (a 12) 2000000#u64 t.1.before` (because `payer`
     `a 5` paid a 5,000-lamport tx fee);
   - Finding 1b: the old `NativeObservedTxClass.nativeWithdraw` `hAfter` is provably `False` on
     `Entry15 a` (via `nativeObserved_withdraw_hAfter_unsatisfiable`, since `(a 0).key ≠ (a 1).key`).

Opaque Solana SDK syscalls (`AspisX2/FunsExternal.lean` axioms: `Pubkey`, `Rent.minimum_balance`,
`system_program.id`, `AccountInfo.{data_is_empty, impl.lamports}`, `transfer_lamports_v1`) and the
non-custody stages (`load_terminal_inputs_v1`, `validate_lane_current_page`,
`require_payer_and_system_program`, `require_delivery_carrier_v1`,
`plan_pair_forest_nullifier_marker_consumption_v1`, `create_pair_forest_nullifier_marker_if_needed_v1`,
`verify_terminal_v1`, `write_terminal_accounts_v1`, `hostInst.set_return_data`) are stated explicitly
as hypotheses rather than hidden.

Zero `sorry`, zero `native_decide`, zero new axioms, zero edits outside `proofs/end-to-end/`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace AspisE2E.Exhaustiveness

open Aeneas Aeneas.Std Result AspisX2
open AspisRefine.Pool AspisRefine.NativeSol AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix19 AspisRefine.BorrowFix20
open AspisRefine.PoolHash2 AspisRefine.PoolHash3

attribute [local instance] Classical.propDecidable

/-! ## 1. Real-Shaped 15-Account Native SOL Withdrawal Layout -/

/-- Exact 15-account slice for a Native SOL withdrawal with no relayer fee (`is_native = true`,
`withdrawal = true`, `has_fee = false`, `SamePage`, `verifier_checkpoint = some 13`):
`0 = master`, `1 = checkpoint`, `2 = lane`, `3 = root_history_page`, `4 = marker`,
`5 = payer`, `6 = system_program`, `7 = registry`, `8 = registry_entry`, `9 = verifier`,
`10 = proof`, `11 = native_vault`, `12 = destination`, `13 = verifier_checkpoint`,
`14 = delivery_sysvar`. -/
def Entry15 (a : Fin 15 → solana_account_info.AccountInfo) :
    Slice solana_account_info.AccountInfo :=
  Array.to_slice (Array.make 15#usize
    [a 0, a 1, a 2, a 3, a 4, a 5, a 6, a 7, a 8, a 9, a 10, a 11, a 12, a 13, a 14])

/-- Exact `PairForestSpendLayoutV1` returned by `plan_pair_forest_spend_layout_v1` for `Entry15`
with `withdrawal = true`, `has_fee = false`, `is_native = true`, `SamePage header`. -/
def LayoutNative15 (header : history.RootPageHeaderV1) :
    pair_forest.PairForestSpendLayoutV1 := {
  page := .SamePage header
  marker_index := 4#usize
  payer_index := 5#usize
  system_program_index := 6#usize
  registry_start := 7#usize
  verifier_index := 9#usize
  proof_index := 10#usize
  verifier_checkpoint_index := some 13#usize
  delivery_sysvar_index := 14#usize
  token_start := 11#usize
}

/-- Fifteen account keys padded by five zero keys (matching `UNIQUE_ACCOUNTS_MAX = 20`). -/
def UniqueKeys15 (a : Fin 15 → solana_account_info.AccountInfo) (zero : solana_pubkey.Pubkey) :
    Array solana_pubkey.Pubkey 20#usize :=
  Array.make 20#usize ((List.ofFn fun i : Fin 15 => (a i).key) ++ [zero, zero, zero, zero, zero])
    (by simp)

/-! ## 2. Pubkey Contract Corollaries from Adopted `poolPubkeyEq` -/

theorem pkEq_of_poolPubkeyEq (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq) :
    PubkeyEqContract := by
  intro a b hF hEq
  rw [eqRow a b, hEq] at hF
  simp at hF

theorem pkNe_of_poolPubkeyEq (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq) :
    PubkeyNeContract := by
  intro a b hNe
  unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default at hNe
  simp only [eqRow a b, bind_ok, Result.ok.injEq] at hNe
  by_contra hDiff
  simp [hDiff] at hNe

theorem pkNeSelf_of_poolPubkeyEq (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (k : solana_pubkey.Pubkey) :
    core.cmp.PartialEq.ne.trait_default
      solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey k k = .ok false := by
  unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default
  simp [eqRow k k]

theorem pkEqDiff_of_poolPubkeyEq (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (a b : solana_pubkey.Pubkey) (hNe : a ≠ b) :
    solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq a b = .ok false := by
  rw [eqRow a b]
  simp [hNe]

/-! ## 3. Forward Evaluation of `require_unique_accounts` and `plan_pair_forest_spend_layout_v1` -/

theorem unique_fifteen (a : Fin 15 → solana_account_info.AccountInfo)
    (unique : Function.Injective (fun i => (a i).key))
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes) :
    processor.require_unique_accounts (Entry15 a) = .ok (.Ok ()) := by
  obtain ⟨zero, ctor, _⟩ := bytesRow.2 (Array.repeat 32#usize (0#u8))
  have scan : processor.keys_repeat (UniqueKeys15 a zero) 15#usize = .ok false := by
    unfold processor.keys_repeat
    refine keys_repeat_loop_false20 eqRow (UniqueKeys15 a zero) 15#usize (by simp) ?_ _
      0#usize 1#usize rfl (by simp) (by simp) (by simp)
    intro i j p q hij hj hp hq
    have hi15 : i.val < 15 := by simp at hj; omega
    have hj15 : j.val < 15 := by simpa using hj
    have get : ∀ (k : Usize) (hk : k.val < 15) (r : solana_pubkey.Pubkey),
        Array.index_usize (UniqueKeys15 a zero) k = .ok r → r = (a ⟨k.val, hk⟩).key := by
      intro k hk r hr
      unfold Array.index_usize UniqueKeys15 at hr
      simp only [Array.make_val, Array.getElem?_Usize_eq] at hr
      have e : ((List.ofFn fun i : Fin 15 => (a i).key) ++ [zero, zero, zero, zero, zero])[k.val]? =
          some (a ⟨k.val, hk⟩).key := by
        rw [List.getElem?_append_left (by simpa using hk), List.getElem?_ofFn]
        simp [hk]
      rw [e] at hr
      exact (Result.ok_injective hr).symm
    rw [get i hi15 p hp, get j hj15 q hq]
    intro same
    have := unique same
    simp [Fin.ext_iff] at this
    omega
  have count : Slice.len (Entry15 a) = 15#usize := by
    apply UScalar.eq_of_val_eq; simp [Entry15, Slice.len]
  unfold processor.require_unique_accounts
  rw [count]
  have eqA : UniqueKeys15 a zero = Array.make 20#usize
      [(a 0).key, (a 1).key, (a 2).key, (a 3).key, (a 4).key,
       (a 5).key, (a 6).key, (a 7).key, (a 8).key, (a 9).key,
       (a 10).key, (a 11).key, (a 12).key, (a 13).key, (a 14).key,
       zero, zero, zero, zero, zero] := by
    unfold UniqueKeys15; congr 1
  rw [eqA] at scan
  unfold processor.keys_repeat at scan
  simp [processor.keys_repeat, processor.UNIQUE_ACCOUNTS_MAX,
    processor.account_key_or_zero, Entry15, Slice.len, Slice.index_usize, ctor, scan]

/-- Forward evaluation of `plan_pair_forest_spend_layout_v1` on `Entry15` for a Native SOL
withdrawal with no fee (`withdrawal = true`, `has_fee = false`, `is_native = true`). -/
theorem layout_native_withdraw15
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes)
    (program_id : solana_pubkey.Pubkey)
    (a : Fin 15 → solana_account_info.AccountInfo)
    (lane : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1)
    (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (header : history.RootPageHeaderV1)
    (unique : Function.Injective (fun i => (a i).key))
    (indexOne : lane.tree.next_leaf_index = 1#u64)
    (nextZero : hints.next_page = 0#u8)
    (page : pair_forest.validate_lane_current_page program_id (a 2) (a 3) lane true
      (some hints.current_page) = .ok (.Ok header)) :
    pair_forest.plan_pair_forest_spend_layout_v1 program_id (Entry15 a) lane
      true false true hints = .ok (.Ok (LayoutNative15 header)) := by
  have at2 : Slice.index_usize (Entry15 a) 2#usize = .ok (a 2) := by simp [Entry15, Slice.index_usize]
  have at3 : Slice.index_usize (Entry15 a) 3#usize = .ok (a 3) := by simp [Entry15, Slice.index_usize]
  have width : Slice.len (Entry15 a) = 15#usize := by
    apply UScalar.eq_of_val_eq; simp [Entry15, Slice.len]
  have oneTwo : U64.wrapping_add (1#u64) (1#u64) = 2#u64 := by decide
  have w4_1 : Usize.wrapping_add (4#usize) (1#usize) = 5#usize := usize_add_eq _ _ _ (by decide)
  have w4_2 : Usize.wrapping_add (4#usize) (2#usize) = 6#usize := usize_add_eq _ _ _ (by decide)
  have w4_3 : Usize.wrapping_add (4#usize) (3#usize) = 7#usize := usize_add_eq _ _ _ (by decide)
  have w4_5 : Usize.wrapping_add (4#usize) (5#usize) = 9#usize := usize_add_eq _ _ _ (by decide)
  have w4_6 : Usize.wrapping_add (4#usize) (6#usize) = 10#usize := usize_add_eq _ _ _ (by decide)
  have w4_7 : Usize.wrapping_add (4#usize) (7#usize) = 11#usize := usize_add_eq _ _ _ (by decide)
  have w13_1 : Usize.wrapping_add (13#usize) (1#usize) = 14#usize := usize_add_eq _ _ _ (by decide)
  have w14_1 : Usize.wrapping_add (14#usize) (1#usize) = 15#usize := usize_add_eq _ _ _ (by decide)
  have checked : Usize.checked_add (11#usize) (2#usize) = some (13#usize) :=
    checked_add_small2 _ _ _ (by decide)
  have uniqueOk := unique_fifteen a unique eqRow bytesRow
  have exactCount : pair_forest.require_exact_account_count (Entry15 a) (15#usize) = .ok (.Ok ()) := by
    simp [pair_forest.require_exact_account_count, width]
  unfold pair_forest.plan_pair_forest_spend_layout_v1 pair_forest.spend_layout_custody_count_v1
  simp only [pair_capacity_value3, indexOne, width, at2, at3, oneTwo,
    locations_one_two19.1, locations_one_two19.2, lift, bind_ok]
  norm_num only [ge_iff_le, UScalar.le_equiv, UScalar.ofNatCore_val_eq, Nat.reduceLT, ite_false, ite_true]
  simp [page, nextZero, w4_1, w4_2, w4_3, w4_5, w4_6, w4_7, w13_1, w14_1, checked,
    core.option.Option.is_some, core.convert.num.FromUsizeBool.from,
    exactCount, uniqueOk, LayoutNative15, core.result.Result.Insts.CoreOpsTry.branch, lift, bind_tc_eq]

/-! ## 4. Forward Evaluation of Native Withdrawal Planning, Prepare, Settlement, and Entrypoint -/

/-- Forward evaluation of `plan_native_withdrawal_transfer_from_identity_v1`,
`plan_terminal_withdrawal_v1`, `plan_terminal_fee_after_withdrawal_v1` (`none`), and
`settle_terminal_withdrawal_v1` on `Entry15 a` at `token_start = 11#usize` (`a 11 = vault`,
`a 12 = dest`, `wit = 2` = `2_000_000` lamports, `5_890_880 → 3_890_880`). -/
theorem native_withdraw15_plan_and_settle
    {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (program_id sysId : solana_pubkey.Pubkey)
    (a : Fin 15 → solana_account_info.AccountInfo)
    (master : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1)
    (request : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
    (pub : aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1)
    (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (rent : solana_rent.Rent) (runtime : R)
    (hKeysVD : (a 11).key ≠ (a 12).key)
    (hPub : request.public = .Withdrawal pub)
    (hPubAmt : pub.amount = 2#u32)
    (hDestBytes : solana_pubkey.Pubkey.new_from_array pub.destination_token_account = .ok (a 12).key)
    (hHintsVault : pair_forest.PoolV1PairForestTerminalBumpHintsV1.vault hints =
      .ok { vault_authority := 0#u8, vault_token_account := 0#u8 })
    -- Concrete AccountInfo shapes for vault (`a 11`) and destination (`a 12`)
    (hVOwn : (a 11).owner = program_id)
    (hVExec : (a 11).executable = false)
    (hVSig : (a 11).is_signer = false)
    (hVWr : (a 11).is_writable = true)
    (hVEmpty : solana_account_info.AccountInfo.data_is_empty (a 11) = .ok true)
    (hDOwn : (a 12).owner = sysId)
    (hDEmpty : solana_account_info.AccountInfo.data_is_empty (a 12) = .ok true)
    (hDWr : (a 12).is_writable = true)
    (hDExec : (a 12).executable = false)
    -- Opaque SDK evaluations on the concrete accounts
    (hNat : vault.is_native_sol_identity_v1 master.identity = .ok true)
    (hAddr : vault.native_vault_address_ok_v1 program_id (a 0).key (a 11).key
      (some { vault_authority := 0#u8, vault_token_account := 0#u8 }) = .ok true)
    (hSysId : solana_sdk_ids.system_program.id = .ok sysId)
    (hRent : solana_rent.Rent.minimum_balance rent 0#usize = .ok 890880#u64)
    (hVLam : solana_account_info.AccountInfo.impl.lamports (a 11) = .ok 5890880#u64)
    (hDLam : solana_account_info.AccountInfo.impl.lamports (a 12) = .ok 1000000#u64)
    (hTrW : account_write.transfer_lamports_v1 (a 11) (a 12) 2000000#u64 = .ok (.Ok ())) :
    let wplan : vault.NativeWithdrawalTransferPlanV1 := {
      vault := (a 11).key, destination := (a 12).key,
      amount := 2000000#u64, vault_before := 5890880#u64, vault_after := 3890880#u64,
      destination_before := 1000000#u64, destination_after := 3000000#u64
    }
    vault.plan_native_withdrawal_transfer_from_identity_v1
      program_id (a 0).key master.identity (a 11) (a 12) (a 12).key
      2#u32 (some { vault_authority := 0#u8, vault_token_account := 0#u8 }) rent = .ok (.Ok wplan) ∧
    pair_forest.plan_terminal_withdrawal_v1 program_id (Entry15 a) (a 0) master request
      11#usize hints true rent = .ok (.Ok (some (.Native wplan))) ∧
    pair_forest.plan_terminal_fee_after_withdrawal_v1 program_id (Entry15 a) (a 0) master request
      11#usize hints true false true (some (.Native wplan)) rent = .ok (.Ok none) ∧
    pair_forest.settle_terminal_withdrawal_v1 inst runtime (Entry15 a) (a 0)
      11#usize (some (.Native wplan)) = .ok (.Ok (), runtime) := by
  intro wplan
  have hAt11 : Slice.index_usize (Entry15 a) 11#usize = .ok (a 11) := by
    simp [Entry15, Slice.index_usize]
  have hW11_1 : Std.Usize.wrapping_add 11#usize 1#usize = 12#usize :=
    usize_add_eq _ _ _ (by decide)
  have hAt12 : Slice.index_usize (Entry15 a) (Std.Usize.wrapping_add 11#usize 1#usize) = .ok (a 12) := by
    rw [hW11_1]; simp [Entry15, Slice.index_usize]
  have hTwoNe0 : (2#u32 = 0#u32) = False := by decide
  have hZeroNe0 : ((0#u8 != 0#u8) : Bool) = false := by decide
  have hSubW : U64.checked_sub 5890880#u64 2000000#u64 = some 3890880#u64 := by decide
  have hAddW : U64.checked_add 1000000#u64 2000000#u64 = some 3000000#u64 := by decide
  have hLtW : (3890880#u64 < 890880#u64) = False := by decide
  have hPkNeSelf := pkNeSelf_of_poolPubkeyEq eqRow
  have hPkEqDiff := pkEqDiff_of_poolPubkeyEq eqRow _ _ (Ne.symm hKeysVD)
  have hWPlan : vault.plan_native_withdrawal_transfer_from_identity_v1
      program_id (a 0).key master.identity (a 11) (a 12) (a 12).key
      2#u32 (some { vault_authority := 0#u8, vault_token_account := 0#u8 }) rent = .ok (.Ok wplan) := by
    unfold vault.plan_native_withdrawal_transfer_from_identity_v1
    simp only [hTwoNe0, hZeroNe0, ite_false, ite_true, Bool.false_eq_true,
      hNat, hAddr, hVOwn, hVExec, hVSig, hVWr, hVEmpty, hDOwn, hDEmpty, hDWr, hDExec,
      hSysId, hRent, hVLam, hDLam, hPkNeSelf, hPkEqDiff,
      value_to_base_units_native_two, core.result.Result.Insts.CoreOpsTry.branch,
      lift, bind_ok, hSubW, hAddW, hLtW, wplan]
  have hPlanTermW : pair_forest.plan_terminal_withdrawal_v1 program_id (Entry15 a) (a 0) master
      request 11#usize hints true rent = .ok (.Ok (some (.Native wplan))) := by
    unfold pair_forest.plan_terminal_withdrawal_v1
    rw [hPub]
    simp only [ite_true, hAt11, hW11_1, lift, bind_ok, hDestBytes, hHintsVault, hPubAmt,
      hWPlan, core.result.Result.Insts.CoreOpsTry.branch]
    have hAt12' : Slice.index_usize (Entry15 a) 12#usize = .ok (a 12) := by
      simp [Entry15, Slice.index_usize]
    simp [hAt12', hDestBytes, hHintsVault, hWPlan, core.result.Result.Insts.CoreOpsTry.branch]
  have hPlanFeeNone : pair_forest.plan_terminal_fee_after_withdrawal_v1 program_id (Entry15 a) (a 0)
      master request 11#usize hints true false true (some (.Native wplan)) rent = .ok (.Ok none) := by
    unfold pair_forest.plan_terminal_fee_after_withdrawal_v1
    simp
  have hSettleW : pair_forest.settle_terminal_withdrawal_v1 inst runtime (Entry15 a) (a 0)
      11#usize (some (.Native wplan)) = .ok (.Ok (), runtime) := by
    unfold pair_forest.settle_terminal_withdrawal_v1
    simp only [lift, bind_ok, hAt11, hAt12, wplan, hTrW]
  exact ⟨hWPlan, hPlanTermW, hPlanFeeNone, hSettleW⟩

/-- Forward composition of `prepare_terminal_marker_v1` and `process_pair_forest_terminal_with_host_v1`
for a Native SOL withdrawal with no fee (`has_fee = false`, `fee_plan = none`) on `Entry15 a`. -/
theorem terminal_entry_native_withdraw15
    {R H : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (hostInst : pair_forest.PairForestTerminalHostV1 H)
    (program_id : solana_pubkey.Pubkey)
    (a : Fin 15 → solana_account_info.AccountInfo)
    (wire : Slice U8) (slot : U64) (rent : solana_rent.Rent)
    (runtime runtime1 : R) (host host1 hostOut : H)
    (inputs : pair_forest.TerminalInputsV1)
    (header : history.RootPageHeaderV1)
    (masterBytes : Array U8 32#usize)
    (marker readyMarker : nullifier.PlannedPairForestNullifierMarkerV1)
    (createdLen : Option Usize)
    (wplan : vault.NativeWithdrawalTransferPlanV1)
    (verified : pair_forest.TerminalVerifiedV1)
    (hLoad : pair_forest.load_terminal_inputs_v1 program_id (Entry15 a) wire = .ok (.Ok inputs))
    (hNat : vault.is_native_sol_identity_v1 inputs.master.identity = .ok true)
    (hIsW : inputs.withdrawal = true) (hNoFee : inputs.has_fee = false)
    (hLay : pair_forest.plan_pair_forest_spend_layout_v1 program_id (Entry15 a) inputs.lane
      true false true inputs.hints = .ok (.Ok (LayoutNative15 header)))
    (hPayer : processor.require_payer_and_system_program (a 5) (a 6) = .ok (.Ok ()))
    (hCarrier : pair_forest.require_delivery_carrier_v1 program_id (a 14) inputs.request = .ok (.Ok ()))
    (hMasterBytes : solana_pubkey.Pubkey.to_bytes (a 0).key = .ok masterBytes)
    (hMarkerPlan : ∀ (tk : aspis_statement.pool_v1.historical_anchor.PoolV1TransitionKind)
        (nf : Array aspis_core.field.M31 8#usize),
      aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.transition_kind
        inputs.request.public = .ok tk →
      aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier
        inputs.request.public = .ok nf →
      nullifier.plan_pair_forest_nullifier_marker_consumption_v1 program_id (a 4)
        { transition_kind := tk, pool := masterBytes,
          deployment_domain := inputs.master.identity.deployment_domain,
          nullifier := nf,
          retained_anchor_sequence := inputs.checkpoint.checkpoint_sequence,
          retained_anchor_root := inputs.checkpoint.global_root,
          verifier_profile := inputs.request.verifier_profile,
          verifier_release := inputs.request.verifier_release } = .ok (.Ok marker))
    (hPubW : ∃ pub, inputs.request.public = .Withdrawal pub)
    (hWPlan : pair_forest.plan_terminal_withdrawal_v1 program_id (Entry15 a) (a 0) inputs.master
      inputs.request 11#usize inputs.hints true rent = .ok (.Ok (some (.Native wplan))))
    (hFPlan : pair_forest.plan_terminal_fee_after_withdrawal_v1 program_id (Entry15 a) (a 0) inputs.master
      inputs.request 11#usize inputs.hints true false true (some (.Native wplan)) rent = .ok (.Ok none))
    (hMarkerCreate : processor.create_pair_forest_nullifier_marker_if_needed_v1 inst runtime
      program_id (a 0)
      (Array.to_slice (Array.make 3#usize [
        pair_forest.POOL_V1_PAIR_FOREST_MASTER_SEED,
        Array.to_slice inputs.master.identity.asset_mint,
        Array.to_slice (Array.make 1#usize [inputs.master.bump])]))
      (a 4) (a 5) (a 6) marker rent = .ok (.Ok (readyMarker, createdLen), runtime1))
    (hVerify : pair_forest.verify_terminal_v1 hostInst program_id (Entry15 a) inputs
      (LayoutNative15 header) slot host = .ok (.Ok verified, host1))
    (hSettleW : pair_forest.settle_terminal_withdrawal_v1 inst runtime1 (Entry15 a) (a 0)
      11#usize (some (.Native wplan)) = .ok (.Ok (), runtime1))
    (hWrite : pair_forest.write_terminal_accounts_v1 (Entry15 a) (LayoutNative15 header)
      inputs.lane verified readyMarker.encoded_marker createdLen = .ok (.Ok ()))
    (hSetRet : hostInst.set_return_data host1 (Array.to_slice verified.result_bytes) = .ok hostOut) :
    pair_forest.process_pair_forest_terminal_with_host_v1 inst hostInst program_id (Entry15 a)
      wire slot rent runtime host = .ok (.Ok (), runtime1, hostOut) := by
  obtain ⟨pub, hPub⟩ := hPubW
  have hAt0 : Slice.index_usize (Entry15 a) 0#usize = .ok (a 0) := by simp [Entry15, Slice.index_usize]
  have hAt4 : Slice.index_usize (Entry15 a) 4#usize = .ok (a 4) := by simp [Entry15, Slice.index_usize]
  have hAt5 : Slice.index_usize (Entry15 a) 5#usize = .ok (a 5) := by simp [Entry15, Slice.index_usize]
  have hAt6 : Slice.index_usize (Entry15 a) 6#usize = .ok (a 6) := by simp [Entry15, Slice.index_usize]
  have hAt14 : Slice.index_usize (Entry15 a) 14#usize = .ok (a 14) := by simp [Entry15, Slice.index_usize]
  have hTk : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.transition_kind
      inputs.request.public = .ok .Withdrawal := by
    rw [hPub]; rfl
  have hNf : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier
      inputs.request.public = .ok pub.nullifier := by
    rw [hPub]; rfl
  have hMarker := hMarkerPlan .Withdrawal pub.nullifier hTk hNf
  have hPrep : pair_forest.prepare_terminal_marker_v1 inst program_id (Entry15 a) inputs rent runtime =
      .ok (.Ok (LayoutNative15 header, readyMarker, some (.Native wplan), none, createdLen), runtime1) := by
    unfold pair_forest.prepare_terminal_marker_v1
    simp [hAt0, hNat, hIsW, hNoFee, hLay, LayoutNative15,
      hAt4, hAt5, hAt6, hAt14, hPayer, hCarrier, hTk, hMasterBytes, hNf, hMarker,
      hWPlan, hFPlan, hMarkerCreate, core.result.Result.Insts.CoreOpsTry.branch, lift, bind_tc_eq]
  unfold pair_forest.process_pair_forest_terminal_with_host_v1
  simp only [hLoad, bind_ok, hPrep, uncurry_apply_pair]
  rw [hVerify]
  simp only [bind_ok, uncurry_apply_pair, hAt0]
  simp only [LayoutNative15] at hWrite ⊢
  simp [hSettleW, nullifier.PlannedPairForestNullifierMarkerV1.impl.encoded_marker,
    hWrite, hSetRet, lift, bind_tc_eq]

/-! ## 5. Main Non-Vacuity Theorem (a): Real-Shaped 15-Account `VaultProjectedNativeTxClass.nativeWithdraw` -/

/-- **Main Non-Vacuity Theorem (a) for the Repaired Vault-Projected Withdrawal Class**:
On a real-shaped 15-account Native SOL withdrawal (`Entry15 a` with all 15 account keys pairwise
distinct; `a 11 = native vault` starting at `5_890_880` lamports, `a 12 = destination` starting at
`1_000_000` lamports, `a 5 = payer` starting at `10_000_000` lamports and paying a `5_000`-lamport
transaction fee; `wit = 2` note units = `2_000_000` lamports; `rentMin = 890_880`):

1. **Repaired constructor inhabited**: EVERY premise of `VaultProjectedNativeTxClass.nativeWithdraw`
   holds simultaneously at `(dep = 0, wit = 2)` (with `hRow` proved unconditionally for
   `concreteNativePost` and `hBeforeSync` proved from key-injectivity `unique`!);
2. **Solvency instantiated**: `vault_projected_sequence_solvency_additive` holds on `[t]`, yielding
   `vault_after = 3_890_880 ≥ 890_880` and `dest_after = 3_000_000`;
3. **Finding 1a contrast on the EXACT SAME `t`**: whole-state `t.1.after = concreteNativePost ... t.1.before`
   is **provably FALSE** because `payer` (`a 5`) was debited by 5,000 lamports;
4. **Finding 1b contrast on the EXACT SAME `Entry15 a`**: the old `NativeObservedTxClass.nativeWithdraw`
   `hAfter` is **provably FALSE** on `Entry15 a` via `nativeObserved_withdraw_hAfter_unsatisfiable`. -/
theorem vault_projected_nativeWithdraw_nonvacuous_real15
    {R H : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (hostInst : pair_forest.PairForestTerminalHostV1 H)
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes)
    (program_id sysId : solana_pubkey.Pubkey)
    (a : Fin 15 → solana_account_info.AccountInfo)
    (unique : Function.Injective (fun i => (a i).key))
    (wire : Slice U8) (slot : U64) (rent : solana_rent.Rent)
    (runtime runtime1 : R) (host host1 hostOut : H)
    (inputs : pair_forest.TerminalInputsV1)
    (pub : aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1)
    (header : history.RootPageHeaderV1)
    (masterBytes : Array U8 32#usize)
    (marker readyMarker : nullifier.PlannedPairForestNullifierMarkerV1)
    (createdLen : Option Usize)
    (verified : pair_forest.TerminalVerifiedV1)
    (emptyVec : alloc.vec.Vec U8) (hEmptyVec : emptyVec.deref.val = [])
    (lam0 : Fin 15 → U64)
    (hLamAll : ∀ i : Fin 15, solana_account_info.AccountInfo.impl.lamports (a i) = .ok (lam0 i))
    (hLam11 : lam0 11 = 5890880#u64)
    (hLam12 : lam0 12 = 1000000#u64)
    (hLam5 : lam0 5 = 10000000#u64)
    -- Concrete withdrawal request / lane / account shapes
    (hPub : inputs.request.public = .Withdrawal pub)
    (hPubAmt : pub.amount = 2#u32)
    (hIsW : inputs.withdrawal = true) (hNoFee : inputs.has_fee = false)
    (hIndexOne : inputs.lane.tree.next_leaf_index = 1#u64)
    (hNextZero : inputs.hints.next_page = 0#u8)
    (hDestBytes : solana_pubkey.Pubkey.new_from_array pub.destination_token_account = .ok (a 12).key)
    (hHintsVault : pair_forest.PoolV1PairForestTerminalBumpHintsV1.vault inputs.hints =
      .ok { vault_authority := 0#u8, vault_token_account := 0#u8 })
    (hVOwn : (a 11).owner = program_id)
    (hVExec : (a 11).executable = false)
    (hVSig : (a 11).is_signer = false)
    (hVWr : (a 11).is_writable = true)
    (hVEmpty : solana_account_info.AccountInfo.data_is_empty (a 11) = .ok true)
    (hDOwn : (a 12).owner = sysId)
    (hDEmpty : solana_account_info.AccountInfo.data_is_empty (a 12) = .ok true)
    (hDWr : (a 12).is_writable = true)
    (hDExec : (a 12).executable = false)
    -- Opaque SDK evaluations
    (hNat : vault.is_native_sol_identity_v1 inputs.master.identity = .ok true)
    (hAddr : vault.native_vault_address_ok_v1 program_id (a 0).key (a 11).key
      (some { vault_authority := 0#u8, vault_token_account := 0#u8 }) = .ok true)
    (hSysId : solana_sdk_ids.system_program.id = .ok sysId)
    (hRent : solana_rent.Rent.minimum_balance rent 0#usize = .ok 890880#u64)
    (hTrW : account_write.transfer_lamports_v1 (a 11) (a 12) 2000000#u64 = .ok (.Ok ()))
    (hMasterBytes : solana_pubkey.Pubkey.to_bytes (a 0).key = .ok masterBytes)
    -- Non-custody terminal stages (opaque borrow/hash/CPI/write syscalls)
    (hLoad : pair_forest.load_terminal_inputs_v1 program_id (Entry15 a) wire = .ok (.Ok inputs))
    (hPage : pair_forest.validate_lane_current_page program_id (a 2) (a 3) inputs.lane true
      (some inputs.hints.current_page) = .ok (.Ok header))
    (hPayer : processor.require_payer_and_system_program (a 5) (a 6) = .ok (.Ok ()))
    (hCarrier : pair_forest.require_delivery_carrier_v1 program_id (a 14) inputs.request = .ok (.Ok ()))
    (hMarkerPlan : ∀ (tk : aspis_statement.pool_v1.historical_anchor.PoolV1TransitionKind)
        (nf : Array aspis_core.field.M31 8#usize),
      aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.transition_kind
        inputs.request.public = .ok tk →
      aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier
        inputs.request.public = .ok nf →
      nullifier.plan_pair_forest_nullifier_marker_consumption_v1 program_id (a 4)
        { transition_kind := tk, pool := masterBytes,
          deployment_domain := inputs.master.identity.deployment_domain,
          nullifier := nf,
          retained_anchor_sequence := inputs.checkpoint.checkpoint_sequence,
          retained_anchor_root := inputs.checkpoint.global_root,
          verifier_profile := inputs.request.verifier_profile,
          verifier_release := inputs.request.verifier_release } = .ok (.Ok marker))
    (hMarkerCreate : processor.create_pair_forest_nullifier_marker_if_needed_v1 inst runtime
      program_id (a 0)
      (Array.to_slice (Array.make 3#usize [
        pair_forest.POOL_V1_PAIR_FOREST_MASTER_SEED,
        Array.to_slice inputs.master.identity.asset_mint,
        Array.to_slice (Array.make 1#usize [inputs.master.bump])]))
      (a 4) (a 5) (a 6) marker rent = .ok (.Ok (readyMarker, createdLen), runtime1))
    (hVerify : pair_forest.verify_terminal_v1 hostInst program_id (Entry15 a) inputs
      (LayoutNative15 header) slot host = .ok (.Ok verified, host1))
    (hWrite : pair_forest.write_terminal_accounts_v1 (Entry15 a) (LayoutNative15 header)
      inputs.lane verified readyMarker.encoded_marker createdLen = .ok (.Ok ()))
    (hSetRet : hostInst.set_return_data host1 (Array.to_slice verified.result_bytes) = .ok hostOut) :
    let before : PhysicalAccountState := fun k =>
      if h : ∃ i : Fin 15, (a i).key = k then
        let i := Classical.choose h
        { copied_owner := if i = 11 then program_id else sysId
          copied_lamports := lam0 i
          copied_data := emptyVec }
      else
        { copied_owner := sysId, copied_lamports := 0#u64, copied_data := emptyVec }
    -- Realistic post-state: applies concreteNativePost at vault/dest AND debits payer (`a 5`) by 5,000 lamports
    let after : PhysicalAccountState := fun k =>
      if k = (a 5).key then
        { before k with copied_lamports := 9995000#u64 }
      else
        concreteNativePost (a 11) (a 12) 2000000#u64 before k
    let tx : ObservedTransaction13 :=
      ({ instructions := [], before := before, entry := before,
         tentative := after, rolledBack := before, committed := true }, [])
    -- (1) Repaired `VaultProjectedNativeTxClass.nativeWithdraw` is inhabited at (dep = 0, wit = 2):
    VaultProjectedNativeTxClass program_id (a 11).key 890880 tx 0 2 ∧
    -- (2) Additive solvency holds on `[tx]` with exact post-state balances:
    NativeVaultShape program_id (after (a 11).key) ∧
    890880 ≤ (after (a 11).key).copied_lamports.val ∧
    NativeAdditiveSolvencyConclusion (a 11).key [(0, 2)] before after ∧
    (after (a 11).key).copied_lamports.val = 3890880 ∧
    (after (a 12).key).copied_lamports.val = 3000000 ∧
    -- (3) Finding 1a contrast: whole-state equality FAILS on `tx` (payer was debited):
    after ≠ concreteNativePost (a 11) (a 12) 2000000#u64 before ∧
    -- (4) Finding 1b contrast: old `NativeObservedTxClass.nativeWithdraw` `hAfter` is FALSE on `Entry15 a`:
    ∀ post : TransferLamportsPostState,
      ¬ (∀ (vault_account dest_account : solana_account_info.AccountInfo)
            (layout : pair_forest.PairForestSpendLayoutV1)
            (wplan : vault.NativeWithdrawalTransferPlanV1),
          Slice.index_usize (Entry15 a) layout.token_start = .ok vault_account →
          Slice.index_usize (Entry15 a) (Std.Usize.wrapping_add layout.token_start 1#usize) = .ok dest_account →
          wplan.amount.val = 2 * NATIVE_SOL_UNIT →
          vault_account.key = (a 11).key ∧
          tx.1.after = post vault_account dest_account wplan.amount tx.1.before) := by
  intro before after tx
  have pkNe := pkNe_of_poolPubkeyEq eqRow
  have pkEq := pkEq_of_poolPubkeyEq eqRow
  have hKeysVD : (a 11).key ≠ (a 12).key := fun h => by
    have := unique h; simp [Fin.ext_iff] at this
  have hKeys01 : (a 0).key ≠ (a 1).key := fun h => by
    have := unique h; simp [Fin.ext_iff] at this
  have hKeys11_5 : (a 11).key ≠ (a 5).key := fun h => by
    have := unique h; simp [Fin.ext_iff] at this
  have hKeys12_5 : (a 12).key ≠ (a 5).key := fun h => by
    have := unique h; simp [Fin.ext_iff] at this
  have hBeforeAt : ∀ i : Fin 15,
      before (a i).key =
        { copied_owner := if i = 11 then program_id else sysId
          copied_lamports := lam0 i
          copied_data := emptyVec } := by
    intro i
    have hex : ∃ j : Fin 15, (a j).key = (a i).key := ⟨i, rfl⟩
    dsimp only [before]
    rw [dif_pos hex]
    have hj : Classical.choose hex = i := unique (Classical.choose_spec hex)
    rw [hj]
  have hBeforeSync : ∀ (idx : Usize) (acc : solana_account_info.AccountInfo) (lam : U64),
      Slice.index_usize (Entry15 a) idx = .ok acc →
      solana_account_info.AccountInfo.impl.lamports acc = .ok lam →
      (tx.1.before acc.key).copied_lamports = lam := by
    intro idx acc lam hIdx hL
    have hAccMem : ∃ i : Fin 15, acc = a i := by
      unfold Slice.index_usize at hIdx
      simp only [Slice.getElem?_Usize_eq] at hIdx
      cases hG : (Entry15 a).val[idx.val]? with
      | none => rw [hG] at hIdx; simp at hIdx
      | some x =>
        rw [hG] at hIdx
        have hx : x = acc := ok_inj hIdx
        subst hx
        have hMem : x ∈ (Entry15 a).val := List.mem_of_getElem? hG
        have hVal : (Entry15 a).val =
            [a 0, a 1, a 2, a 3, a 4, a 5, a 6, a 7, a 8, a 9, a 10, a 11, a 12, a 13, a 14] := rfl
        rw [hVal] at hMem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
        rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
        · exact ⟨4, rfl⟩
        · exact ⟨5, rfl⟩
        · exact ⟨6, rfl⟩
        · exact ⟨7, rfl⟩
        · exact ⟨8, rfl⟩
        · exact ⟨9, rfl⟩
        · exact ⟨10, rfl⟩
        · exact ⟨11, rfl⟩
        · exact ⟨12, rfl⟩
        · exact ⟨13, rfl⟩
        · exact ⟨14, rfl⟩
    obtain ⟨i, rfl⟩ := hAccMem
    have hEqLam : lam = lam0 i := ok_inj (hL.symm.trans (hLamAll i))
    rw [hEqLam]
    change (before (a i).key).copied_lamports = lam0 i
    rw [hBeforeAt i]
  have hLay := layout_native_withdraw15 eqRow bytesRow program_id a inputs.lane inputs.hints
    header unique hIndexOne hNextZero hPage
  have hVLam : solana_account_info.AccountInfo.impl.lamports (a 11) = .ok 5890880#u64 := by
    rw [hLamAll 11, hLam11]
  have hDLam : solana_account_info.AccountInfo.impl.lamports (a 12) = .ok 1000000#u64 := by
    rw [hLamAll 12, hLam12]
  obtain ⟨_, hPlanW, hPlanF, hSettleW⟩ :=
    native_withdraw15_plan_and_settle inst eqRow program_id sysId a inputs.master inputs.request
      pub inputs.hints rent runtime1 hKeysVD hPub hPubAmt hDestBytes hHintsVault
      hVOwn hVExec hVSig hVWr hVEmpty hDOwn hDEmpty hDWr hDExec
      hNat hAddr hSysId hRent hVLam hDLam hTrW
  let wplan : vault.NativeWithdrawalTransferPlanV1 := {
    vault := (a 11).key, destination := (a 12).key,
    amount := 2000000#u64, vault_before := 5890880#u64, vault_after := 3890880#u64,
    destination_before := 1000000#u64, destination_after := 3000000#u64
  }
  have hEntry := terminal_entry_native_withdraw15 inst hostInst program_id a wire slot rent
    runtime runtime1 host host1 hostOut inputs header masterBytes marker readyMarker createdLen
    wplan verified hLoad hNat hIsW hNoFee hLay hPayer hCarrier hMasterBytes hMarkerPlan
    ⟨pub, hPub⟩ hPlanW hPlanF hMarkerCreate hVerify hSettleW hWrite hSetRet
  have hAt0 : Slice.index_usize (Entry15 a) 0#usize = .ok (a 0) := by simp [Entry15, Slice.index_usize]
  have hAt11 : Slice.index_usize (Entry15 a) (LayoutNative15 header).token_start = .ok (a 11) := by
    simp [LayoutNative15, Entry15, Slice.index_usize]
  have hW11_1 : Std.Usize.wrapping_add 11#usize 1#usize = 12#usize :=
    usize_add_eq _ _ _ (by decide)
  have hAt12 : Slice.index_usize (Entry15 a)
      (Std.Usize.wrapping_add (LayoutNative15 header).token_start 1#usize) = .ok (a 12) := by
    simp only [LayoutNative15, hW11_1]; simp [Entry15, Slice.index_usize]
  have hAfterVault : tx.1.after (a 11).key =
      concreteNativePost (a 11) (a 12) wplan.amount tx.1.before (a 11).key := by
    change after (a 11).key = concreteNativePost (a 11) (a 12) 2000000#u64 before (a 11).key
    dsimp only [after]
    rw [if_neg hKeys11_5]
  have hLay' : pair_forest.plan_pair_forest_spend_layout_v1 program_id (Entry15 a) inputs.lane
      inputs.withdrawal inputs.has_fee true inputs.hints = .ok (.Ok (LayoutNative15 header)) := by
    rw [hIsW, hNoFee]; exact hLay
  have hCls : VaultProjectedNativeTxClass program_id (a 11).key 890880 tx 0 2 :=
    VaultProjectedNativeTxClass.nativeWithdraw inst hostInst pkNe pkEq (Entry15 a) wire slot rent
      runtime runtime1 host hostOut concreteNativePost inputs pub (a 0) (a 11) (a 12)
      (LayoutNative15 header) wplan rfl concreteNativePost_satisfies_transferLamportsPoolFnV2
      ⟨890880#u64, hRent, Nat.le_refl _⟩ hBeforeSync hEntry hLoad hAt0 hNat hPub hNoFee hLay'
      hPlanW hAt11 hAt12 rfl rfl (by rw [hPubAmt]; rfl) hAfterVault
  have hInitShape : NativeVaultShape program_id (before (a 11).key) := by
    rw [hBeforeAt 11]; exact ⟨by simp, hEmptyVec⟩
  have hInitRent : 890880 ≤ (before (a 11).key).copied_lamports.val := by
    rw [hBeforeAt 11]; dsimp only; rw [hLam11]; decide
  have hThread : Transactions13 [tx] before after := ⟨rfl, rfl⟩
  have hSolv := vault_projected_sequence_solvency_additive program_id (a 11).key 890880
    [tx] [(0, 2)] before after (by decide : 0 < 890880) hInitShape hInitRent hThread
    (List.Forall₂.cons hCls List.Forall₂.nil)
  have hAfterVaultLam : (after (a 11).key).copied_lamports.val = 3890880 := by
    dsimp only [after, concreteNativePost]
    rw [if_neg hKeys11_5, if_pos rfl, hBeforeAt 11]
    dsimp only; rw [hLam11]; decide
  have hAfterDestLam : (after (a 12).key).copied_lamports.val = 3000000 := by
    dsimp only [after, concreteNativePost]
    rw [if_neg hKeys12_5, if_neg (Ne.symm hKeysVD), if_pos rfl, hBeforeAt 12]
    dsimp only; rw [hLam12]; decide
  have hRefute1a : after ≠ concreteNativePost (a 11) (a 12) 2000000#u64 before := by
    intro hEq
    have hAt5 := congrArg (fun s => (s (a 5).key).copied_lamports) hEq
    dsimp only [after, concreteNativePost] at hAt5
    rw [if_pos rfl, if_neg (Ne.symm hKeys11_5), if_neg (Ne.symm hKeys12_5), hBeforeAt 5] at hAt5
    dsimp only at hAt5
    rw [hLam5] at hAt5
    have hVal := congrArg UScalar.val hAt5
    revert hVal; decide
  have hRefute1b : ∀ post : TransferLamportsPostState,
      ¬ (∀ (vault_account dest_account : solana_account_info.AccountInfo)
            (layout : pair_forest.PairForestSpendLayoutV1)
            (wplan : vault.NativeWithdrawalTransferPlanV1),
          Slice.index_usize (Entry15 a) layout.token_start = .ok vault_account →
          Slice.index_usize (Entry15 a) (Std.Usize.wrapping_add layout.token_start 1#usize) = .ok dest_account →
          wplan.amount.val = 2 * NATIVE_SOL_UNIT →
          vault_account.key = (a 11).key ∧
          tx.1.after = post vault_account dest_account wplan.amount tx.1.before) := by
    intro post hBad
    have hAt1 : Slice.index_usize (Entry15 a) 1#usize = .ok (a 1) := by simp [Entry15, Slice.index_usize]
    have hAt2 : Slice.index_usize (Entry15 a) 2#usize = .ok (a 2) := by simp [Entry15, Slice.index_usize]
    exact nativeObserved_withdraw_hAfter_unsatisfiable (a 11).key 2 tx post (Entry15 a)
      (a 0) (a 1) (a 2) hAt0 hAt1 hAt2 hKeys01 2000000#u64 (by decide) hBad
  exact ⟨hCls, hSolv.1, hSolv.2.1, hSolv.2.2, hAfterVaultLam, hAfterDestLam, hRefute1a, hRefute1b⟩

/-! ## 6. Whole-Premise-Set Non-Vacuity: `RuntimeTxExecutionModel` (R1–R4) and `native_debits_backed_unaided_exhausted` -/

/-- `VecIsEmptyContract` is proved unconditionally from Aeneas's concrete `alloc.vec.Vec.is_empty`. -/
theorem vecEmpty_of_stdlib : VecIsEmptyContract := by
  intro v h
  cases hv : v.val with
  | nil => simpa [alloc.vec.Vec.deref, Slice.from_val] using hv
  | cons x xs =>
    unfold alloc.vec.Vec.is_empty at h
    have h' := ok_inj h
    simp [alloc.vec.Vec.length, hv] at h'

/-- Forward evaluation of `AspisX2.processor.process_instruction` (`AspisX2/Funs.lean:32634-32668`)
on an `ASQ8` terminal withdrawal (`Entry15 a`, `wire` with 4-byte magic `"ASQ8"`). -/
theorem process_instruction_native_withdraw15
    (program_id : solana_pubkey.Pubkey)
    (a : Fin 15 → solana_account_info.AccountInfo)
    (wire : Slice U8) (stackH : Usize)
    (clock : solana_clock.Clock) (rent : solana_rent.Rent)
    (hSetRetClear : solana_program.program.set_return_data (Array.to_slice (Std.Array.empty U8)) = .ok ())
    (hStackH : processor.runtime_stack_height_v1 = .ok stackH)
    (hTxLevel : solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok stackH)
    (hWireLen : ¬ Slice.len wire < 4#usize)
    (hMagic : HasPoolMagic wire 65#u8 83#u8 81#u8 56#u8)
    (hClockGet : solana_clock.Clock.Insts.Solana_sysvarSysvar.get = .ok (.Ok clock))
    (hRentGet : solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok rent))
    (hTermWith : pair_forest.process_pair_forest_terminal_with_host_v1
      processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
      pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1
      program_id (Entry15 a) wire clock.slot rent () () = .ok (.Ok (), (), ())) :
    processor.process_instruction program_id (Entry15 a) wire = .ok (.Ok ()) := by
  have hReqTx : processor.require_transaction_level_invocation_v1 stackH = .ok (.Ok ()) := by
    unfold processor.require_transaction_level_invocation_v1
    simp [hTxLevel]
  have hTermV1 : pair_forest.process_pair_forest_terminal_v1
      processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
      program_id (Entry15 a) wire clock.slot rent () = .ok (.Ok (), ()) := by
    unfold pair_forest.process_pair_forest_terminal_v1
    simp [hTermWith]
  obtain ⟨magic, hIdx, hMagicVal⟩ := hMagic
  have hArr : ∀ m0 m1 m2 m3 : U8,
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice U8))
        (Array.make 4#usize [m0, m1, m2, m3]) () =
        .ok (Array.to_slice (Array.make 4#usize [m0, m1, m2, m3])) := by
    intro m0 m1 m2 m3
    simp only [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
      core.slice.index.SliceIndexRangeFullSlice, core.slice.index.SliceIndexRangeFullSlice.index]
  have hNe0 : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 magic
      (Array.to_slice (Array.make 4#usize [65#u8, 83#u8, 56#u8, 73#u8])) = .ok false := by
    rw [slice_u8_eq_decide, hMagicVal]
    simp only [Array.val_to_slice, Array.make_val]
    congr 1
  have hNe1 : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 magic
      (Array.to_slice (Array.make 4#usize [65#u8, 83#u8, 56#u8, 67#u8])) = .ok false := by
    rw [slice_u8_eq_decide, hMagicVal]
    simp only [Array.val_to_slice, Array.make_val]
    congr 1
  have hNe2 : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 magic
      (Array.to_slice (Array.make 4#usize [65#u8, 83#u8, 56#u8, 68#u8])) = .ok false := by
    rw [slice_u8_eq_decide, hMagicVal]
    simp only [Array.val_to_slice, Array.make_val]
    congr 1
  have hEq3 : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 magic
      (Array.to_slice (Array.make 4#usize [65#u8, 83#u8, 81#u8, 56#u8])) = .ok true := by
    rw [slice_u8_eq_decide, hMagicVal]
    simp only [Array.val_to_slice, Array.make_val]
    congr 1
  have hDisp : processor.dispatch_pool_instruction_v1 program_id (Entry15 a) wire =
      .ok (.Ok (.Ok ())) := by
    unfold processor.dispatch_pool_instruction_v1
    simp only [hIdx, hArr, hNe0, hNe1, hNe2, hEq3, hClockGet, hRentGet, hTermV1,
      core.result.Result.Insts.CoreOpsTry.branch, bind_ok, Bool.false_eq_true, ↓reduceIte]
    rfl
  unfold processor.process_instruction
  simp only [lift, bind_ok, hSetRetClear, hStackH, hReqTx,
    core.result.Result.Insts.CoreOpsTry.branch, hWireLen, ↓reduceIte, hDisp]

/-- **Whole-Premise Non-Vacuity for `RuntimeTxExecutionModel` (R1–R4 + SDK rows)**:
Extends the real-shaped 15-account withdrawal (`Entry15 a`, `wit = 2`, `vault: 5_890_880 → 3_890_880`,
`dest: 1_000_000 → 3_000_000`, `payer: 10_000_000 → 9_995_000`) with a concrete Pool invocation
`eWithdraw = Execution21.call poolIx (Entry15 a) ...` (`poolIx.program_id = program_id`), proving:
1. `¬ txNoCallTo program_id tx.1` (the Pool-call branch is genuinely exercised, NOT `outsideDonation`);
2. `processor.process_instruction program_id (Entry15 a) wire = .ok (.Ok ())`;
3. Repaired R4 (`RuntimePoolVaultEffectWith concreteNativePost`) holds on `(tx, Entry15 a, wire)`
   WITHOUT placing ANY restriction on `transfer_lamports_v1` for other amounts or neighbours;
4. The entire `RuntimeTxExecutionModel program_id (a 11).key 890880 tx` (R1–R4 + all 3 SDK rows)
   holds, with `VecIsEmptyContract` proved unconditionally via `vecEmpty_of_stdlib`. -/
theorem runtime_tx_model_nativeWithdraw_nonvacuous_real15
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes)
    (program_id sysId : solana_pubkey.Pubkey)
    (a : Fin 15 → solana_account_info.AccountInfo)
    (unique : Function.Injective (fun i => (a i).key))
    (wire : Slice U8) (stackH : Usize)
    (clock : solana_clock.Clock) (rent : solana_rent.Rent)
    (inputs : pair_forest.TerminalInputsV1)
    (pub : aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1)
    (header : history.RootPageHeaderV1)
    (masterBytes : Array U8 32#usize)
    (marker readyMarker : nullifier.PlannedPairForestNullifierMarkerV1)
    (createdLen : Option Usize)
    (verified : pair_forest.TerminalVerifiedV1)
    (emptyVec : alloc.vec.Vec U8) (hEmptyVec : emptyVec.deref.val = [])
    (lam0 : Fin 15 → U64)
    (hLamAll : ∀ i : Fin 15, solana_account_info.AccountInfo.impl.lamports (a i) = .ok (lam0 i))
    (hLam11 : lam0 11 = 5890880#u64)
    (hLam12 : lam0 12 = 1000000#u64)
    (hLam5 : lam0 5 = 10000000#u64)
    -- Entrypoint dispatch & sysvar syscall evaluations
    (hSetRetClear : solana_program.program.set_return_data (Array.to_slice (Std.Array.empty U8)) = .ok ())
    (hStackH : processor.runtime_stack_height_v1 = .ok stackH)
    (hTxLevel : solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok stackH)
    (hWireLen : ¬ Slice.len wire < 4#usize)
    (hMagic : HasPoolMagic wire 65#u8 83#u8 81#u8 56#u8)
    (hClockGet : solana_clock.Clock.Insts.Solana_sysvarSysvar.get = .ok (.Ok clock))
    (hRentGet : solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok rent))
    -- Concrete withdrawal request / lane / account shapes
    (hPub : inputs.request.public = .Withdrawal pub)
    (hPubAmt : pub.amount = 2#u32)
    (hIsW : inputs.withdrawal = true) (hNoFee : inputs.has_fee = false)
    (hIndexOne : inputs.lane.tree.next_leaf_index = 1#u64)
    (hNextZero : inputs.hints.next_page = 0#u8)
    (hDestBytes : solana_pubkey.Pubkey.new_from_array pub.destination_token_account = .ok (a 12).key)
    (hHintsVault : pair_forest.PoolV1PairForestTerminalBumpHintsV1.vault inputs.hints =
      .ok { vault_authority := 0#u8, vault_token_account := 0#u8 })
    (hVOwn : (a 11).owner = program_id)
    (hVExec : (a 11).executable = false)
    (hVSig : (a 11).is_signer = false)
    (hVWr : (a 11).is_writable = true)
    (hVEmpty : solana_account_info.AccountInfo.data_is_empty (a 11) = .ok true)
    (hDOwn : (a 12).owner = sysId)
    (hDEmpty : solana_account_info.AccountInfo.data_is_empty (a 12) = .ok true)
    (hDWr : (a 12).is_writable = true)
    (hDExec : (a 12).executable = false)
    -- Opaque SDK evaluations (NOTE: `hTrW` ONLY touches the forward-run triple `(a 11, a 12, 2000000)`)
    (hNat : vault.is_native_sol_identity_v1 inputs.master.identity = .ok true)
    (hAddr : vault.native_vault_address_ok_v1 program_id (a 0).key (a 11).key
      (some { vault_authority := 0#u8, vault_token_account := 0#u8 }) = .ok true)
    (hSysId : solana_sdk_ids.system_program.id = .ok sysId)
    (hRent : solana_rent.Rent.minimum_balance rent 0#usize = .ok 890880#u64)
    (hTrW : account_write.transfer_lamports_v1 (a 11) (a 12) 2000000#u64 = .ok (.Ok ()))
    (hMasterBytes : solana_pubkey.Pubkey.to_bytes (a 0).key = .ok masterBytes)
    -- Non-custody terminal stages at SolanaPoolCpiRuntimeV1 / SolanaPairForestTerminalHostV1
    (hLoad : pair_forest.load_terminal_inputs_v1 program_id (Entry15 a) wire = .ok (.Ok inputs))
    (hPage : pair_forest.validate_lane_current_page program_id (a 2) (a 3) inputs.lane true
      (some inputs.hints.current_page) = .ok (.Ok header))
    (hPayer : processor.require_payer_and_system_program (a 5) (a 6) = .ok (.Ok ()))
    (hCarrier : pair_forest.require_delivery_carrier_v1 program_id (a 14) inputs.request = .ok (.Ok ()))
    (hMarkerPlan : ∀ (tk : aspis_statement.pool_v1.historical_anchor.PoolV1TransitionKind)
        (nf : Array aspis_core.field.M31 8#usize),
      aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.transition_kind
        inputs.request.public = .ok tk →
      aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier
        inputs.request.public = .ok nf →
      nullifier.plan_pair_forest_nullifier_marker_consumption_v1 program_id (a 4)
        { transition_kind := tk, pool := masterBytes,
          deployment_domain := inputs.master.identity.deployment_domain,
          nullifier := nf,
          retained_anchor_sequence := inputs.checkpoint.checkpoint_sequence,
          retained_anchor_root := inputs.checkpoint.global_root,
          verifier_profile := inputs.request.verifier_profile,
          verifier_release := inputs.request.verifier_release } = .ok (.Ok marker))
    (hMarkerCreate : processor.create_pair_forest_nullifier_marker_if_needed_v1
      processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1 ()
      program_id (a 0)
      (Array.to_slice (Array.make 3#usize [
        pair_forest.POOL_V1_PAIR_FOREST_MASTER_SEED,
        Array.to_slice inputs.master.identity.asset_mint,
        Array.to_slice (Array.make 1#usize [inputs.master.bump])]))
      (a 4) (a 5) (a 6) marker rent = .ok (.Ok (readyMarker, createdLen), ()))
    (hVerify : pair_forest.verify_terminal_v1
      pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1
      program_id (Entry15 a) inputs (LayoutNative15 header) clock.slot () = .ok (.Ok verified, ()))
    (hWrite : pair_forest.write_terminal_accounts_v1 (Entry15 a) (LayoutNative15 header)
      inputs.lane verified readyMarker.encoded_marker createdLen = .ok (.Ok ()))
    (hSetRet : pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1.set_return_data
      () (Array.to_slice verified.result_bytes) = .ok ()) :
    let before : PhysicalAccountState := fun k =>
      if h : ∃ i : Fin 15, (a i).key = k then
        let i := Classical.choose h
        { copied_owner := if i = 11 then program_id else sysId
          copied_lamports := lam0 i
          copied_data := emptyVec }
      else
        { copied_owner := sysId, copied_lamports := 0#u64, copied_data := emptyVec }
    let after : PhysicalAccountState := fun k =>
      if k = (a 5).key then
        { before k with copied_lamports := 9995000#u64 }
      else
        concreteNativePost (a 11) (a 12) 2000000#u64 before k
    let poolIx : solana_instruction.Instruction :=
      { program_id := program_id
        accounts := alloc.vec.Vec.new _
        data := alloc.vec.Vec.new _ }
    let eWithdraw : AspisRefine.Payment.Execution21 :=
      .call poolIx (Entry15 a) [] before after true (.atom before after)
    let tx : ObservedTransaction13 :=
      ({ instructions := [eWithdraw], before := before, entry := before,
         tentative := after, rolledBack := before, committed := true }, [])
    ¬ txNoCallTo program_id tx.1 ∧
    processor.process_instruction program_id (Entry15 a) wire = .ok (.Ok ()) ∧
    RuntimePoolVaultEffectWith concreteNativePost program_id (a 11).key 890880 tx (Entry15 a) wire ∧
    RuntimeTxExecutionModel program_id (a 11).key 890880 tx := by
  intro before after poolIx eWithdraw tx
  have pkNe := pkNe_of_poolPubkeyEq eqRow
  have pkEq := pkEq_of_poolPubkeyEq eqRow
  have hKeysVD : (a 11).key ≠ (a 12).key := fun h => by
    have := unique h; simp [Fin.ext_iff] at this
  have hKeys11_5 : (a 11).key ≠ (a 5).key := fun h => by
    have := unique h; simp [Fin.ext_iff] at this
  have hBeforeAt : ∀ i : Fin 15,
      before (a i).key =
        { copied_owner := if i = 11 then program_id else sysId
          copied_lamports := lam0 i
          copied_data := emptyVec } := by
    intro i
    have hex : ∃ j : Fin 15, (a j).key = (a i).key := ⟨i, rfl⟩
    dsimp only [before]
    rw [dif_pos hex]
    have hj : Classical.choose hex = i := unique (Classical.choose_spec hex)
    rw [hj]
  have hBeforeSync : ∀ (idx : Usize) (acc : solana_account_info.AccountInfo) (lam : U64),
      Slice.index_usize (Entry15 a) idx = .ok acc →
      solana_account_info.AccountInfo.impl.lamports acc = .ok lam →
      (tx.1.before acc.key).copied_lamports = lam := by
    intro idx acc lam hIdx hL
    have hAccMem : ∃ i : Fin 15, acc = a i := by
      unfold Slice.index_usize at hIdx
      simp only [Slice.getElem?_Usize_eq] at hIdx
      cases hG : (Entry15 a).val[idx.val]? with
      | none => rw [hG] at hIdx; simp at hIdx
      | some x =>
        rw [hG] at hIdx
        have hx : x = acc := ok_inj hIdx
        subst hx
        have hMem : x ∈ (Entry15 a).val := List.mem_of_getElem? hG
        have hVal : (Entry15 a).val =
            [a 0, a 1, a 2, a 3, a 4, a 5, a 6, a 7, a 8, a 9, a 10, a 11, a 12, a 13, a 14] := rfl
        rw [hVal] at hMem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
        rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
        · exact ⟨4, rfl⟩
        · exact ⟨5, rfl⟩
        · exact ⟨6, rfl⟩
        · exact ⟨7, rfl⟩
        · exact ⟨8, rfl⟩
        · exact ⟨9, rfl⟩
        · exact ⟨10, rfl⟩
        · exact ⟨11, rfl⟩
        · exact ⟨12, rfl⟩
        · exact ⟨13, rfl⟩
        · exact ⟨14, rfl⟩
    obtain ⟨i, rfl⟩ := hAccMem
    have hEqLam : lam = lam0 i := ok_inj (hL.symm.trans (hLamAll i))
    rw [hEqLam]
    change (before (a i).key).copied_lamports = lam0 i
    rw [hBeforeAt i]
  have hLay := layout_native_withdraw15 eqRow bytesRow program_id a inputs.lane inputs.hints
    header unique hIndexOne hNextZero hPage
  have hVLam : solana_account_info.AccountInfo.impl.lamports (a 11) = .ok 5890880#u64 := by
    rw [hLamAll 11, hLam11]
  have hDLam : solana_account_info.AccountInfo.impl.lamports (a 12) = .ok 1000000#u64 := by
    rw [hLamAll 12, hLam12]
  obtain ⟨_, hPlanW, hPlanF, hSettleW⟩ :=
    native_withdraw15_plan_and_settle
      processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
      eqRow program_id sysId a inputs.master inputs.request pub inputs.hints rent ()
      hKeysVD hPub hPubAmt hDestBytes hHintsVault
      hVOwn hVExec hVSig hVWr hVEmpty hDOwn hDEmpty hDWr hDExec
      hNat hAddr hSysId hRent hVLam hDLam hTrW
  let wplan : vault.NativeWithdrawalTransferPlanV1 := {
    vault := (a 11).key, destination := (a 12).key,
    amount := 2000000#u64, vault_before := 5890880#u64, vault_after := 3890880#u64,
    destination_before := 1000000#u64, destination_after := 3000000#u64
  }
  have hTermWith := terminal_entry_native_withdraw15
    processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
    pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1
    program_id a wire clock.slot rent () () () () () inputs header masterBytes marker readyMarker
    createdLen wplan verified hLoad hNat hIsW hNoFee hLay hPayer hCarrier hMasterBytes hMarkerPlan
    ⟨pub, hPub⟩ hPlanW hPlanF hMarkerCreate hVerify hSettleW hWrite hSetRet
  have hProcOk := process_instruction_native_withdraw15 program_id a wire stackH clock rent
    hSetRetClear hStackH hTxLevel hWireLen hMagic hClockGet hRentGet hTermWith
  have hAt0 : Slice.index_usize (Entry15 a) 0#usize = .ok (a 0) := by simp [Entry15, Slice.index_usize]
  have hAt11 : Slice.index_usize (Entry15 a) (LayoutNative15 header).token_start = .ok (a 11) := by
    simp [LayoutNative15, Entry15, Slice.index_usize]
  have hW11_1 : Std.Usize.wrapping_add 11#usize 1#usize = 12#usize :=
    usize_add_eq _ _ _ (by decide)
  have hAt12 : Slice.index_usize (Entry15 a)
      (Std.Usize.wrapping_add (LayoutNative15 header).token_start 1#usize) = .ok (a 12) := by
    simp only [LayoutNative15, hW11_1]; simp [Entry15, Slice.index_usize]
  have hAfterVault : tx.1.after (a 11).key =
      concreteNativePost (a 11) (a 12) wplan.amount tx.1.before (a 11).key := by
    change after (a 11).key = concreteNativePost (a 11) (a 12) 2000000#u64 before (a 11).key
    dsimp only [after]
    rw [if_neg hKeys11_5]
  have hNotNoCall : ¬ txNoCallTo program_id tx.1 := by
    intro hNo
    have hE : executionNoCallTo program_id eWithdraw := hNo eWithdraw (by simp [tx])
    exact hE.1 rfl
  have hEffWith : RuntimePoolVaultEffectWith concreteNativePost program_id (a 11).key 890880
      tx (Entry15 a) wire := {
    hRow := concreteNativePost_satisfies_transferLamportsPoolFnV2
    hRentEq := fun rent' hRG => by
      have hR : rent' = rent := core.result.Result.Ok.inj (ok_inj (hRG.symm.trans hRentGet))
      subst rent'
      exact ⟨890880#u64, hRent, Nat.le_refl _⟩
    hBeforeSync := hBeforeSync
    hDepositSync := fun _ _ _ _ _ _ hMagD _ _ _ => by
      have hEq := hasPoolMagic_eq hMagic hMagD
      exact False.elim (by revert hEq; decide)
    hWithdrawSync := fun rent' inputs' ma' va' da' lay' wp' _ hRG hL' hM0' _ _ _ hLay' hWP' hV' hD' _ _ => by
      have hR : rent' = rent := core.result.Result.Ok.inj (ok_inj (hRG.symm.trans hRentGet))
      subst rent'
      have hInEq : inputs' = inputs := core.result.Result.Ok.inj (ok_inj (hL'.symm.trans hLoad))
      subst inputs'
      have hMaEq : ma' = a 0 := ok_inj (hM0'.symm.trans hAt0)
      subst ma'
      have hLayEq : lay' = LayoutNative15 header := by
        rw [hIsW, hNoFee] at hLay'
        exact core.result.Result.Ok.inj (ok_inj (hLay'.symm.trans hLay))
      subst lay'
      have hWpEq : wp' = wplan := by
        have hSome := core.result.Result.Ok.inj (ok_inj (hWP'.symm.trans hPlanW))
        cases hSome; rfl
      subst wp'
      have hVaEq : va' = a 11 := ok_inj (hV'.symm.trans hAt11)
      subst va'
      have hDaEq : da' = a 12 := ok_inj (hD'.symm.trans hAt12)
      subst da'
      exact hAfterVault
    hTransferFeeSync := fun _ inputs' _ _ _ _ _ _ _ hL' _ _ hNotW _ _ _ _ _ _ _ => by
      have hInEq : inputs' = inputs := core.result.Result.Ok.inj (ok_inj (hL'.symm.trans hLoad))
      subst inputs'
      rw [hIsW] at hNotW; cases hNotW
    hWithdrawFeeSync := fun _ inputs' _ _ _ _ _ _ _ _ _ hL' _ _ _ hFee _ _ _ _ _ _ _ _ _ => by
      have hInEq : inputs' = inputs := core.result.Result.Ok.inj (ok_inj (hL'.symm.trans hLoad))
      subst inputs'
      rw [hNoFee] at hFee; cases hFee
    hDisjointPreserves := fun hDisj => by
      cases hDisj with
      | initNativePostInit _ _ _ _ _ hM _ _ _ _ _ =>
        exact False.elim (by have hEq := hasPoolMagic_eq hMagic hM; revert hEq; decide)
      | initSpl _ hM _ _ =>
        exact False.elim (by have hEq := hasPoolMagic_eq hMagic hM; revert hEq; decide)
      | checkpoint _ _ _ _ hM _ _ _ =>
        exact False.elim (by have hEq := hasPoolMagic_eq hMagic hM; revert hEq; decide)
      | depositOtherNativeVault _ _ _ _ _ hM _ _ _ _ _ =>
        exact False.elim (by have hEq := hasPoolMagic_eq hMagic hM; revert hEq; decide)
      | depositSpl _ _ hM _ _ =>
        exact False.elim (by have hEq := hasPoolMagic_eq hMagic hM; revert hEq; decide)
      | terminalNoFeeTransfer _ _ inputs' _ _ hL' _ hPub' _ =>
        have hInEq : inputs' = inputs := core.result.Result.Ok.inj (ok_inj (hL'.symm.trans hLoad))
        subst inputs'; rw [hPub] at hPub'; cases hPub'
      | terminalOtherNativeVault _ _ inputs' lay' va' _ hL' _ hLay' hV' hVNe =>
        have hInEq : inputs' = inputs := core.result.Result.Ok.inj (ok_inj (hL'.symm.trans hLoad))
        subst inputs'
        have hLayEq : lay' = LayoutNative15 header := by
          rw [hIsW, hNoFee] at hLay'
          exact core.result.Result.Ok.inj (ok_inj (hLay'.symm.trans hLay))
        subst lay'
        have hVaEq : va' = a 11 := ok_inj (hV'.symm.trans hAt11)
        subst va'
        exact False.elim (hVNe rfl)
      | terminalSpl _ _ inputs' _ _ _ hL' hNotNat _ _ =>
        have hInEq : inputs' = inputs := core.result.Result.Ok.inj (ok_inj (hL'.symm.trans hLoad))
        subst inputs'
        have hTF := ok_inj (hNat.symm.trans hNotNat); cases hTF
  }
  have hRtModel : RuntimeTxExecutionModel program_id (a 11).key 890880 tx := {
    pkNe := pkNe
    pkEq := pkEq
    vecEmpty := vecEmpty_of_stdlib
    hRollback := fun h => (by cases h)
    hOutside := fun _ hNo => False.elim (hNotNoCall hNo)
    hPoolCall := fun _ _ => ⟨Entry15 a, wire, hProcOk, ⟨concreteNativePost, hEffWith⟩⟩
  }
  exact ⟨hNotNoCall, hProcOk, hEffWith, hRtModel⟩

section WholePremiseCampaign

open AspisRefine AspisR1 OraclePortStoredExperimentC4 FS FS2
open AspisV8R19.MemoizedProgramLaw AspisV8R19.CausalFirstHitUnionBound
open AspisBlitzRustCampW2 AspisBlitzRustConv AspisBlitzRustConvW2 AspisBlitzRustConvW5
open AspisBlitzRustEmb AspisBlitzRustFinal AspisBlitzRustAlloc AspisBlitzRustClean

/-- **Whole-Premise Non-Vacuity for `native_debits_backed_unaided_exhausted` (`ts = [tx_of H]`, `k = 1, Q = 0`)**:
Exhibits ONE transaction family `ts H = [tx_of H]` (committing the real-shaped 15-account
withdrawal `tx_commit` on every oracle `H` where `Stage2.entry (Stage2.finish (dig H))` accepts
`c0`, and rolling back to `tx_abort` when rejected) and ONE runtime model meeting **EVERY SINGLE
PREMISE** of `native_debits_backed_unaided_exhausted` (and `_with_kappa`) simultaneously:
- R1–R4 + all 3 SDK rows (`VecIsEmptyContract` proved unconditionally) on `tx_commit`,
- R5 (`RuntimePoolVerifierCpi`) tied to the exact Pool-encoded `requestBytes` of `inputs.request`,
- `hInitShape`, `hInitRent`, `hThread`, `hRentPos`, `hk`, `budget`.

At any accepting oracle `H0` (`hAcceptH0`), proves that:
1. `ts H0 = [tx_commit]` (the committed 15-account withdrawal is genuinely taken, NOT aborted);
2. `native_debits_backed_unaided_exhausted` produces `deltas` with `deltas H0 = [(d0, w0)]` and
   strictly positive debit `2 ≤ w0` (non-trivial debit backed by the verifier);
3. Exact post-state balances `(afterFn H0 (a 11).key).copied_lamports.val = 3890880` and
   `(afterFn H0 (a 12).key).copied_lamports.val = 3000000`, while `payer` (`a 5`) paid 5,000 lamports;
4. Soundness failure mass `≤ ((0 : ℚ) + (1 : ℚ)) / (2 : ℚ) ^ 100` (and `_with_kappa`). -/
theorem native_debits_backed_unaided_exhausted_nonvacuous_real15
    (D : LiteralByteProtocol.Decoder)
    (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes)
    (program_id sysId : solana_pubkey.Pubkey)
    (a : Fin 15 → solana_account_info.AccountInfo)
    (unique : Function.Injective (fun i => (a i).key))
    (wire : Slice U8) (stackH : Usize)
    (clock : solana_clock.Clock) (rent : solana_rent.Rent)
    (inputs : pair_forest.TerminalInputsV1)
    (pub : aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1)
    (header : history.RootPageHeaderV1)
    (masterBytes : Array U8 32#usize)
    (marker readyMarker : nullifier.PlannedPairForestNullifierMarkerV1)
    (createdLen : Option Usize)
    (verified : pair_forest.TerminalVerifiedV1)
    (emptyVec : alloc.vec.Vec U8) (hEmptyVec : emptyVec.deref.val = [])
    (lam0 : Fin 15 → U64)
    (hLamAll : ∀ i : Fin 15, solana_account_info.AccountInfo.impl.lamports (a i) = .ok (lam0 i))
    (hLam11 : lam0 11 = 5890880#u64)
    (hLam12 : lam0 12 = 1000000#u64)
    (hLam5 : lam0 5 = 10000000#u64)
    -- Entrypoint dispatch & sysvar syscall evaluations
    (hSetRetClear : solana_program.program.set_return_data (Array.to_slice (Std.Array.empty U8)) = .ok ())
    (hStackH : processor.runtime_stack_height_v1 = .ok stackH)
    (hTxLevel : solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok stackH)
    (hWireLen : ¬ Slice.len wire < 4#usize)
    (hMagic : HasPoolMagic wire 65#u8 83#u8 81#u8 56#u8)
    (hClockGet : solana_clock.Clock.Insts.Solana_sysvarSysvar.get = .ok (.Ok clock))
    (hRentGet : solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok rent))
    -- Concrete withdrawal request / lane / account shapes
    (hPub : inputs.request.public = .Withdrawal pub)
    (hPubAmt : pub.amount = 2#u32)
    (hIsW : inputs.withdrawal = true) (hNoFee : inputs.has_fee = false)
    (hIndexOne : inputs.lane.tree.next_leaf_index = 1#u64)
    (hNextZero : inputs.hints.next_page = 0#u8)
    (hDestBytes : solana_pubkey.Pubkey.new_from_array pub.destination_token_account = .ok (a 12).key)
    (hHintsVault : pair_forest.PoolV1PairForestTerminalBumpHintsV1.vault inputs.hints =
      .ok { vault_authority := 0#u8, vault_token_account := 0#u8 })
    (hVOwn : (a 11).owner = program_id)
    (hVExec : (a 11).executable = false)
    (hVSig : (a 11).is_signer = false)
    (hVWr : (a 11).is_writable = true)
    (hVEmpty : solana_account_info.AccountInfo.data_is_empty (a 11) = .ok true)
    (hDOwn : (a 12).owner = sysId)
    (hDEmpty : solana_account_info.AccountInfo.data_is_empty (a 12) = .ok true)
    (hDWr : (a 12).is_writable = true)
    (hDExec : (a 12).executable = false)
    -- Opaque SDK evaluations
    (hNat : vault.is_native_sol_identity_v1 inputs.master.identity = .ok true)
    (hAddr : vault.native_vault_address_ok_v1 program_id (a 0).key (a 11).key
      (some { vault_authority := 0#u8, vault_token_account := 0#u8 }) = .ok true)
    (hSysId : solana_sdk_ids.system_program.id = .ok sysId)
    (hRent : solana_rent.Rent.minimum_balance rent 0#usize = .ok 890880#u64)
    (hTrW : account_write.transfer_lamports_v1 (a 11) (a 12) 2000000#u64 = .ok (.Ok ()))
    (hMasterBytes : solana_pubkey.Pubkey.to_bytes (a 0).key = .ok masterBytes)
    -- Non-custody terminal stages
    (hLoad : pair_forest.load_terminal_inputs_v1 program_id (Entry15 a) wire = .ok (.Ok inputs))
    (hPage : pair_forest.validate_lane_current_page program_id (a 2) (a 3) inputs.lane true
      (some inputs.hints.current_page) = .ok (.Ok header))
    (hPayer : processor.require_payer_and_system_program (a 5) (a 6) = .ok (.Ok ()))
    (hCarrier : pair_forest.require_delivery_carrier_v1 program_id (a 14) inputs.request = .ok (.Ok ()))
    (hMarkerPlan : ∀ (tk : aspis_statement.pool_v1.historical_anchor.PoolV1TransitionKind)
        (nf : Array aspis_core.field.M31 8#usize),
      aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.transition_kind
        inputs.request.public = .ok tk →
      aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier
        inputs.request.public = .ok nf →
      nullifier.plan_pair_forest_nullifier_marker_consumption_v1 program_id (a 4)
        { transition_kind := tk, pool := masterBytes,
          deployment_domain := inputs.master.identity.deployment_domain,
          nullifier := nf,
          retained_anchor_sequence := inputs.checkpoint.checkpoint_sequence,
          retained_anchor_root := inputs.checkpoint.global_root,
          verifier_profile := inputs.request.verifier_profile,
          verifier_release := inputs.request.verifier_release } = .ok (.Ok marker))
    (hMarkerCreate : processor.create_pair_forest_nullifier_marker_if_needed_v1
      processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1 ()
      program_id (a 0)
      (Array.to_slice (Array.make 3#usize [
        pair_forest.POOL_V1_PAIR_FOREST_MASTER_SEED,
        Array.to_slice inputs.master.identity.asset_mint,
        Array.to_slice (Array.make 1#usize [inputs.master.bump])]))
      (a 4) (a 5) (a 6) marker rent = .ok (.Ok (readyMarker, createdLen), ()))
    (hVerify : pair_forest.verify_terminal_v1
      pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1
      program_id (Entry15 a) inputs (LayoutNative15 header) clock.slot () = .ok (.Ok verified, ()))
    (hWrite : pair_forest.write_terminal_accounts_v1 (Entry15 a) (LayoutNative15 header)
      inputs.lane verified readyMarker.encoded_marker createdLen = .ok (.Ok ()))
    (hSetRet : pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1.set_return_data
      () (Array.to_slice verified.result_bytes) = .ok ())
    -- Pool-to-Verifier request encoding & accepting oracle witness `H0`
    (requestBytes : Array U8 388#usize)
    (hEncode : aspis_statement.pool_v1.pair_forest_terminal.encode_pool_v1_pair_forest_terminal_request_v1
      inputs.request = .ok (.Ok requestBytes))
    (c0 : AspisRefine.Stage2.EntryContext)
    (hC0Data : c0.data.val = requestBytes.val)
    (H0 : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State)
    (bytes0 : AspisRefine.Stage2.ResultBytes)
    (hAcceptH0 : AspisRefine.Stage2.entry (AspisRefine.Stage2.finish (AspisRefine.dig H0))
      c0.program_id c0.accounts c0.data c0.current_slot = .ok (.Ok bytes0))
    (g : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) :
    let before : PhysicalAccountState := fun k =>
      if h : ∃ i : Fin 15, (a i).key = k then
        let i := Classical.choose h
        { copied_owner := if i = 11 then program_id else sysId
          copied_lamports := lam0 i
          copied_data := emptyVec }
      else
        { copied_owner := sysId, copied_lamports := 0#u64, copied_data := emptyVec }
    let after : PhysicalAccountState := fun k =>
      if k = (a 5).key then
        { before k with copied_lamports := 9995000#u64 }
      else
        concreteNativePost (a 11) (a 12) 2000000#u64 before k
    let poolIx : solana_instruction.Instruction :=
      { program_id := program_id
        accounts := alloc.vec.Vec.new _
        data := alloc.vec.Vec.new _ }
    let eWithdraw : AspisRefine.Payment.Execution21 :=
      .call poolIx (Entry15 a) [] before after true (.atom before after)
    let tx_commit : ObservedTransaction13 :=
      ({ instructions := [eWithdraw], before := before, entry := before,
         tentative := after, rolledBack := before, committed := true }, [])
    let tx_abort : ObservedTransaction13 :=
      ({ instructions := [eWithdraw], before := before, entry := before,
         tentative := after, rolledBack := before, committed := false }, [])
    let tx_of : (AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) →
        ObservedTransaction13 := fun H =>
      if ∃ bytes, AspisRefine.Stage2.entry (AspisRefine.Stage2.finish (AspisRefine.dig H))
          c0.program_id c0.accounts c0.data c0.current_slot = .ok (.Ok bytes)
      then tx_commit else tx_abort
    let adv : Adversary AspisV8R19.DuplexFrames.Bytes AspisV8R19.SourceDuplexStep.State
        AspisRefine.Stage2.EntryContext := fun _ _ => .done c0
    tx_of H0 = tx_commit ∧
    (∃ deltas : (AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) → List (Nat × Nat),
      (∃ d0 w0, deltas H0 = [(d0, w0)] ∧ 2 ≤ w0) ∧
      ((tx_of H0).1.after (a 11).key).copied_lamports.val = 3890880 ∧
      ((tx_of H0).1.after (a 12).key).copied_lamports.val = 3000000 ∧
      AspisE2E.NativeJoin.e2eNativeDebitsFailureMass D d program_id (a 11).key 890880 adv 1 deltas
        (fun _ => before) (fun H => (tx_of H).1.after) g ≤
        ((0 : ℚ) + (1 : ℚ)) / (2 : ℚ) ^ 100) ∧
    (∃ deltas : (AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) → List (Nat × Nat),
      AspisE2E.NativeJoin.e2eNativeDebitsFailureMass D d program_id (a 11).key 890880 adv 1 deltas
        (fun _ => before) (fun H => (tx_of H).1.after) g ≤
        ((0 : ℚ) + (1 : ℚ)) / (2 : ℚ) ^ 100 + BinCombinedMerkleCollision.kappa (0 + 1 * 1111)) := by
  intro before after poolIx eWithdraw tx_commit tx_abort tx_of adv
  obtain ⟨_, hProcOk, hEffWith, hRtModel⟩ :=
    runtime_tx_model_nativeWithdraw_nonvacuous_real15 eqRow bytesRow program_id sysId a unique
      wire stackH clock rent inputs pub header masterBytes marker readyMarker createdLen verified
      emptyVec hEmptyVec lam0 hLamAll hLam11 hLam12 hLam5 hSetRetClear hStackH hTxLevel hWireLen
      hMagic hClockGet hRentGet hPub hPubAmt hIsW hNoFee hIndexOne hNextZero hDestBytes hHintsVault
      hVOwn hVExec hVSig hVWr hVEmpty hDOwn hDEmpty hDWr hDExec
      hNat hAddr hSysId hRent hTrW hMasterBytes hLoad hPage hPayer hCarrier hMarkerPlan
      hMarkerCreate hVerify hWrite hSetRet
  have hKeysVD : (a 11).key ≠ (a 12).key := fun h => by
    have := unique h; simp [Fin.ext_iff] at this
  have hKeys11_5 : (a 11).key ≠ (a 5).key := fun h => by
    have := unique h; simp [Fin.ext_iff] at this
  have hKeys12_5 : (a 12).key ≠ (a 5).key := fun h => by
    have := unique h; simp [Fin.ext_iff] at this
  have hBeforeAt : ∀ i : Fin 15,
      before (a i).key =
        { copied_owner := if i = 11 then program_id else sysId
          copied_lamports := lam0 i
          copied_data := emptyVec } := by
    intro i
    have hex : ∃ j : Fin 15, (a j).key = (a i).key := ⟨i, rfl⟩
    dsimp only [before]
    rw [dif_pos hex]
    have hj : Classical.choose hex = i := unique (Classical.choose_spec hex)
    rw [hj]
  have hTxH0 : tx_of H0 = tx_commit := by
    dsimp only [tx_of]
    rw [if_pos ⟨bytes0, hAcceptH0⟩]
  have hRentPos : 0 < 890880 := by decide
  have hk : 1 ≤ 1 := Nat.le_refl 1
  have hBudget : ∀ (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State)
      (V : AspisRefine.Stage2.EntryContext →
        AspisV8R19.MemoizedProgramLaw.Program AspisV8R19.DuplexFrames.Bytes
          AspisV8R19.SourceDuplexStep.State Bool),
      ownReads V id adv H 1 [] [] ≤ 0 := by
    intro H V
    simp [ownReads, adv, AspisV8R19.MemoizedProgramLaw.eval]
  have hInitShape : ∀ _ : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State,
      NativeVaultShape program_id (before (a 11).key) := fun _ => by
    rw [hBeforeAt 11]; exact ⟨by simp, hEmptyVec⟩
  have hInitRent : ∀ _ : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State,
      890880 ≤ (before (a 11).key).copied_lamports.val := fun _ => by
    rw [hBeforeAt 11]; dsimp only; rw [hLam11]; decide
  have hThread : ∀ H, Transactions13 [tx_of H] before (tx_of H).1.after := fun H => by
    by_cases hAcc : ∃ bytes, AspisRefine.Stage2.entry (AspisRefine.Stage2.finish (AspisRefine.dig H))
        c0.program_id c0.accounts c0.data c0.current_slot = .ok (.Ok bytes)
    · dsimp only [tx_of]; rw [if_pos hAcc]; exact ⟨rfl, rfl⟩
    · dsimp only [tx_of]; rw [if_neg hAcc]; exact ⟨rfl, rfl⟩
  have hRuntime : ∀ H, RuntimeCampaignModel H program_id (a 11).key 890880
      [tx_of H] (AspisE2E.NativeJoin.campaignRuns D d adv 1 H) := by
    intro H
    unfold RuntimeCampaignModel AspisE2E.NativeJoin.campaignRuns shadow
    refine List.Forall₂.cons ?_ List.Forall₂.nil
    by_cases hAcc : ∃ bytes, AspisRefine.Stage2.entry (AspisRefine.Stage2.finish (AspisRefine.dig H))
        c0.program_id c0.accounts c0.data c0.current_slot = .ok (.Ok bytes)
    · dsimp only [tx_of]; rw [if_pos hAcc]
      obtain ⟨bytes, hStage⟩ := hAcc
      exact {
        pkNe := hRtModel.pkNe
        pkEq := hRtModel.pkEq
        vecEmpty := hRtModel.vecEmpty
        hRollback := hRtModel.hRollback
        hOutside := hRtModel.hOutside
        hPoolCall := fun _ _ =>
          ⟨Entry15 a, wire, hProcOk, ⟨concreteNativePost, hEffWith⟩, fun _ _ _ =>
            ⟨inputs, requestBytes, bytes, hLoad, hEncode, hC0Data, hStage⟩⟩
      }
    · dsimp only [tx_of]; rw [if_neg hAcc]
      exact {
        pkNe := hRtModel.pkNe
        pkEq := hRtModel.pkEq
        vecEmpty := hRtModel.vecEmpty
        hRollback := fun _ => rfl
        hOutside := fun h => (by cases h)
        hPoolCall := fun h _ => (by cases h)
      }
  obtain ⟨deltas1, hSpec1, hDet1, hBound1⟩ := native_debits_backed_unaided_exhausted
    D d ContractAny ContractReserve program_id (a 11).key 890880 hRentPos adv 1 0 hk hBudget
    (fun H => [tx_of H]) (fun _ => before) (fun H => (tx_of H).1.after)
    hInitShape hInitRent hThread hRuntime g
  obtain ⟨deltas2, _, _, hBound2⟩ := native_debits_backed_unaided_exhausted_with_kappa
    D d ContractAny ContractReserve program_id (a 11).key 890880 hRentPos adv 1 0 hk hBudget
    (fun H => [tx_of H]) (fun _ => before) (fun H => (tx_of H).1.after)
    hInitShape hInitRent hThread hRuntime g
  have hAfterVaultLam : ((tx_of H0).1.after (a 11).key).copied_lamports.val = 3890880 := by
    rw [hTxH0]
    change (after (a 11).key).copied_lamports.val = 3890880
    dsimp only [after, concreteNativePost]
    rw [if_neg hKeys11_5, if_pos rfl, hBeforeAt 11]
    dsimp only; rw [hLam11]; decide
  have hAfterDestLam : ((tx_of H0).1.after (a 12).key).copied_lamports.val = 3000000 := by
    rw [hTxH0]
    change (after (a 12).key).copied_lamports.val = 3000000
    dsimp only [after, concreteNativePost]
    rw [if_neg hKeys12_5, if_neg (Ne.symm hKeysVD), if_pos rfl, hBeforeAt 12]
    dsimp only; rw [hLam12]; decide
  have hDeltaNonTriv : ∃ d0 w0, deltas1 H0 = [(d0, w0)] ∧ 2 ≤ w0 := by
    have hLen1 : (deltas1 H0).length = 1 := (hSpec1 H0).1
    cases hD : deltas1 H0 with
    | nil => simp [hD] at hLen1
    | cons p rest =>
      cases rest with
      | cons _ _ => simp [hD] at hLen1
      | nil =>
        rcases p with ⟨d0, w0⟩
        have hSolv := (hDet1 H0).2.2
        unfold NativeAdditiveSolvencyConclusion at hSolv
        rw [hD] at hSolv
        simp only [sumDeposited, sumWithdrawn, Nat.add_zero] at hSolv
        have hBefLam : (before (a 11).key).copied_lamports.val = 5890880 := by
          rw [hBeforeAt 11]; dsimp only; rw [hLam11]; decide
        rw [hBefLam, hAfterVaultLam] at hSolv
        exact ⟨d0, w0, rfl, by unfold NATIVE_SOL_UNIT at hSolv; omega⟩
  exact ⟨hTxH0, ⟨deltas1, hDeltaNonTriv, hAfterVaultLam, hAfterDestLam, hBound1⟩, ⟨deltas2, hBound2⟩⟩

end WholePremiseCampaign

end AspisE2E.Exhaustiveness
end
