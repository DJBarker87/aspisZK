import AspisNativeDepositLayer1
import AspisNativeWithdrawLayer1

/-! Top-level entrypoint connections for native-SOL deposits and terminal operations
against the NEW Pool emission (`pool-native-sol-20261202`):
- `native_deposit_entrypoint_layer1`: connects `pair_forest.process_pair_forest_deposit_with_runtime_v1`
  (when `vault.is_native_sol_identity_v1 inputs.master.identity = .ok true`) to the native deposit
  Layer-1 solvency invariant.
- `native_terminal_entrypoint_stages`: extracts the native planning and settlement stages directly
  from `pair_forest.process_pair_forest_terminal_with_host_v1` when `is_native = true`. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace AspisRefine.NativeSol
open Aeneas Aeneas.Std Result AspisX2

private theorem err_into_ne_ok_ep {α : Type} {e : error.PoolV1ProgramError} {x : α}
    (h : (do
      let pe ← core.convert.IntoFrom.into
        solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError e
      ok (core.result.Result.Err pe)) = Result.ok (core.result.Result.Ok x)) : False := by
  obtain ⟨pe, _, hEq⟩ := bind_ok_inv _ _ _ h
  cases ok_inj hEq

/-- Unpack `pair_forest.plan_deposit_transfer_v1` when `is_native = true`. -/
theorem plan_deposit_transfer_native_spec
    (program_id : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (inputs : pair_forest.DepositInputsV1)
    (token_start expected_accounts : Usize) (rent : solana_rent.Rent)
    (plan : pair_forest.DepositTransferPlanV1)
    (h : pair_forest.plan_deposit_transfer_v1 program_id accounts inputs
      token_start expected_accounts true rent = .ok (.Ok plan)) :
    ∃ (master : solana_account_info.AccountInfo)
      (native_accounts : Slice solana_account_info.AccountInfo)
      (p : vault.NativeDepositTransferPlanV1),
      plan = .Native p ∧
      Slice.index_usize accounts pair_forest.FOREST_DEPOSIT_MASTER_ACCOUNT_INDEX = .ok master ∧
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        solana_account_info.AccountInfo) accounts
        { start := token_start, «end» := Std.Usize.wrapping_add token_start 3#usize } = .ok native_accounts ∧
      vault.plan_native_deposit_transfer_from_identity_v1
        program_id master.key inputs.master.identity native_accounts inputs.amount rent = .ok (.Ok p) := by
  unfold pair_forest.plan_deposit_transfer_v1 at h
  simp only [ite_true] at h
  obtain ⟨r0, _, h⟩ := bind_ok_inv _ _ _ h
  cases r0 with
  | Err _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame, core.convert.FromSame.from] at h
    obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
    cases ok_inj h
  | Ok _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    obtain ⟨r1, _, h⟩ := bind_ok_inv _ _ _ h
    cases r1 with
    | Err _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, core.convert.FromSame.from] at h
      obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
      cases ok_inj h
    | Ok _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
      obtain ⟨e, he, h⟩ := bind_ok_inv _ _ _ h
      have heEq : e = Std.Usize.wrapping_add token_start 3#usize := (ok_inj he).symm
      subst heEq
      obtain ⟨native_accounts, hSlice, h⟩ := bind_ok_inv _ _ _ h
      obtain ⟨master, hMaster, h⟩ := bind_ok_inv _ _ _ h
      obtain ⟨r2, hPlan, h⟩ := bind_ok_inv _ _ _ h
      cases r2 with
      | Err _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame, core.convert.FromSame.from] at h
        obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
        cases ok_inj h
      | Ok p =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
        have hEq := core.result.Result.Ok.inj (ok_inj h)
        exact ⟨master, native_accounts, p, hEq.symm, hMaster, hSlice, hPlan⟩

/-- Unpack `pair_forest.adjust_deposit_transfer_plan_v1` on a `.Native` plan:
preserves `source`, `vault`, `amount`, `vault_before`, `vault_after`, `instruction`,
and maintains `source_after + amount = source_before`. -/
theorem adjust_native_deposit_spec
    (p : vault.NativeDepositTransferPlanV1) (upd : Option U64)
    (plan1 : pair_forest.DepositTransferPlanV1)
    (hSub0 : p.source_after.val + p.amount.val = p.source_before.val)
    (h : pair_forest.adjust_deposit_transfer_plan_v1 (.Native p) upd = .ok (.Ok plan1)) :
    ∃ p1 : vault.NativeDepositTransferPlanV1,
      plan1 = .Native p1 ∧
      p1.source = p.source ∧ p1.vault = p.vault ∧ p1.amount = p.amount ∧
      p1.vault_before = p.vault_before ∧ p1.vault_after = p.vault_after ∧
      p1.instruction = p.instruction ∧
      p1.source_after.val + p1.amount.val = p1.source_before.val := by
  unfold pair_forest.adjust_deposit_transfer_plan_v1 at h
  cases upd with
  | none =>
    have he := core.result.Result.Ok.inj (ok_inj h)
    exact ⟨p, he.symm, rfl, rfl, rfl, rfl, rfl, rfl, hSub0⟩
  | some postLam =>
    obtain ⟨o, ho, h⟩ := bind_ok_inv _ _ _ h
    have hoEq : U64.checked_sub postLam p.amount = o := ok_inj ho
    cases o with
    | none => exact False.elim (err_into_ne_ok_ep h)
    | some val =>
      have he := core.result.Result.Ok.inj (ok_inj h)
      have hSub : val.val + p.amount.val = postLam.val := by
        have hEq := u64_checked_sub_spec_val postLam p.amount val hoEq
        omega
      exact ⟨{ p with source_before := postLam, source_after := val },
        he.symm, rfl, rfl, rfl, rfl, rfl, rfl, hSub⟩

/-- Top-level Layer-1 theorem for a native-SOL deposit directly from
`pair_forest.process_pair_forest_deposit_with_runtime_v1`:
whenever the deposit entrypoint accepts a native-SOL identity (`is_native = true`),
it executes the System transfer CPI of `inputs.amount * 10^6` lamports into the
canonical Pool-owned 0-byte vault PDA, verifies exact lamport deltas, and preserves
`NativeVaultSolvency` from `outstanding` to `outstanding + inputs.amount.val`. -/
theorem native_deposit_entrypoint_layer1
    {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (pkNe : PubkeyNeContract) (vecEmpty : VecIsEmptyContract)
    (program_id : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (instruction_data : Slice U8) (rent : solana_rent.Rent)
    (runtime runtimeOut : R)
    (hEntry : pair_forest.process_pair_forest_deposit_with_runtime_v1
      inst program_id accounts instruction_data rent runtime = .ok (.Ok (), runtimeOut))
    (hNative : ∀ inputs,
      pair_forest.load_deposit_inputs_v1 program_id accounts instruction_data = .ok (.Ok inputs) →
      vault.is_native_sol_identity_v1 inputs.master.identity = .ok true) :
    ∃ (inputs : pair_forest.DepositInputsV1)
      (master : solana_account_info.AccountInfo)
      (plan1 : vault.NativeDepositTransferPlanV1)
      (runtime1 : R)
      (source_after vault_after : account_write.AccountCopyV1)
      (infos : Array solana_account_info.AccountInfo 3#usize)
      (bump : U8) (rentMinU64 : U64),
      pair_forest.load_deposit_inputs_v1 program_id accounts instruction_data = .ok (.Ok inputs) ∧
      Slice.index_usize accounts pair_forest.FOREST_DEPOSIT_MASTER_ACCOUNT_INDEX = .ok master ∧
      vault.pool_v1_native_vault_address program_id master.key = .ok (plan1.vault, bump) ∧
      solana_rent.Rent.minimum_balance rent 0#usize = .ok rentMinU64 ∧
      rentMinU64.val ≤ plan1.vault_before.val ∧
      plan1.amount.val = inputs.amount.val * NATIVE_SOL_UNIT ∧
      solana_system_interface.instruction.transfer plan1.source plan1.vault plan1.amount = .ok plan1.instruction ∧
      inst.invoke_copy_two_v1 runtime1 plan1.instruction (Array.to_slice infos) 0#usize 1#usize =
        .ok (.Ok (source_after, vault_after), runtimeOut) ∧
      source_after.copied_lamports.val + inputs.amount.val * NATIVE_SOL_UNIT = plan1.source_before.val ∧
      vault_after.copied_lamports.val = plan1.vault_before.val + inputs.amount.val * NATIVE_SOL_UNIT ∧
      NativeVaultShape program_id vault_after ∧
      (∀ (rentMin outstanding : Nat) (vault_before_copy : account_write.AccountCopyV1),
        vault_before_copy.copied_lamports = plan1.vault_before →
        NativeVaultSolvency program_id rentMin outstanding vault_before_copy →
        NativeVaultSolvency program_id rentMin (outstanding + inputs.amount.val) vault_after) := by
  unfold pair_forest.process_pair_forest_deposit_with_runtime_v1 at hEntry
  obtain ⟨rLoad, hLoad, hEntry⟩ := bind_ok_inv _ _ _ hEntry
  cases rLoad with
  | Err _ => cases (Prod.mk.inj (ok_inj hEntry)).1
  | Ok inputs =>
    obtain ⟨ai, _, hEntry⟩ := bind_ok_inv _ _ _ hEntry
    obtain ⟨ai1, _, hEntry⟩ := bind_ok_inv _ _ _ hEntry
    obtain ⟨is_native, hNat, hEntry⟩ := bind_ok_inv _ _ _ hEntry
    have hNatTrue : is_native = true := ok_inj (hNat.symm.trans (hNative inputs hLoad))
    subst hNatTrue
    obtain ⟨rSel, _, hEntry⟩ := bind_ok_inv _ _ _ hEntry
    cases rSel with
    | Err _ => cases (Prod.mk.inj (ok_inj hEntry)).1
    | Ok selected =>
      rcases selected with ⟨mode, token_start, expected_accounts⟩
      obtain ⟨rPlan, hPlanAll, hEntry⟩ := bind_ok_inv _ _ _ hEntry
      cases rPlan with
      | Err _ => cases (Prod.mk.inj (ok_inj hEntry)).1
      | Ok plan0 =>
        obtain ⟨master, native_accounts, p0, rfl, hMaster, hSlice, hPlan0⟩ :=
          plan_deposit_transfer_native_spec program_id accounts inputs token_start expected_accounts rent plan0 hPlanAll
        obtain ⟨⟨rPrep, runtime1⟩, _, hEntry⟩ := bind_ok_inv _ _ _ hEntry
        cases rPrep with
        | Err _ => cases (Prod.mk.inj (ok_inj hEntry)).1
        | Ok prepared =>
          rcases prepared with ⟨wIdx, createdLen, updLam⟩
          obtain ⟨rAdj, hAdj, hEntry⟩ := bind_ok_inv _ _ _ hEntry
          cases rAdj with
          | Err _ => cases (Prod.mk.inj (ok_inj hEntry)).1
          | Ok plan1 =>
            obtain ⟨⟨rSettle, runtime2⟩, hSettle, hEntry⟩ := bind_ok_inv _ _ _ hEntry
            cases rSettle with
            | Err _ => cases (Prod.mk.inj (ok_inj hEntry)).1
            | Ok u =>
              cases u
              obtain ⟨rWrite, _, hDone⟩ := bind_ok_inv _ _ _ hEntry
              rcases Prod.mk.inj (ok_inj hDone) with ⟨_, hRtEq⟩
              subst hRtEq
              obtain ⟨three, _, _, _, _, bump, rentMinU64, _, _, _, _, _, _, _,
                _, _, _, _, hPda, _, _, _, _, _, hRentMin, hRentLe, _, _, hSrc, hVlt,
                hAmt, hSub0, hAdd0, hIx⟩ :=
                plan_native_deposit_spec pkNe program_id master.key inputs.master.identity
                  native_accounts inputs.amount rent p0 hPlan0
              obtain ⟨p1, rfl, hSrc1, hVlt1, hAmt1, hVB1, hVA1, hIx1, hSub1⟩ :=
                adjust_native_deposit_spec p0 updLam plan1 hSub0 hAdj
              obtain ⟨natAccs', infos, source_after, vault_after, hSlice', _, hInvoke, hDelta⟩ :=
                settle_native_deposit_spec inst program_id runtime1 runtime2 accounts token_start p1 hSettle
              have hNatEq : natAccs' = native_accounts := ok_inj (hSlice'.symm.trans hSlice)
              rw [hNatEq] at hDelta
              obtain ⟨hSLa, hVLa, hShape⟩ :=
                validate_native_deposit_delta_spec pkNe vecEmpty program_id native_accounts p1
                  source_after vault_after hDelta
              refine ⟨inputs, master, p1, runtime1, source_after, vault_after, infos, bump, rentMinU64,
                hLoad, hMaster, ?_, hRentMin, ?_, ?_, ?_, hInvoke, ?_, ?_, hShape, ?_⟩
              · rw [hVlt1, hVlt]; exact hPda
              · rw [hVB1]; exact hRentLe
              · rw [hAmt1]; exact hAmt
              · rw [hSrc1, hVlt1, hAmt1, hIx1, hSrc, hVlt]; exact hIx
              · rw [hSLa, ← hAmt, ← hAmt1]; exact hSub1
              · rw [hVLa, hVA1, hVB1, ← hAmt]; exact hAdd0
              · intro rentMin outstanding vault_before_copy hCopyLa hInv
                exact native_vault_deposit_solvent program_id rentMin outstanding inputs.amount.val
                  vault_before_copy vault_after hInv hShape
                  (by rw [hCopyLa, hVLa, hVA1, hVB1, ← hAmt]; exact hAdd0)

/-- Extract the planning calls (`plan_terminal_withdrawal_v1` and
`plan_terminal_fee_after_withdrawal_v1`) from `pair_forest.prepare_terminal_marker_v1`. -/
theorem prepare_terminal_marker_plans_spec
    {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program_id : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (inputs : pair_forest.TerminalInputsV1) (rent : solana_rent.Rent)
    (runtime runtime1 : R)
    (layout : pair_forest.PairForestSpendLayoutV1)
    (ready_marker : nullifier.PlannedPairForestNullifierMarkerV1)
    (wplan fplan : Option pair_forest.TerminalWithdrawalPlanV1)
    (created_len : Option Usize)
    (h : pair_forest.prepare_terminal_marker_v1 inst program_id accounts inputs rent runtime =
      .ok (.Ok (layout, ready_marker, wplan, fplan, created_len), runtime1)) :
    ∃ (master_account : solana_account_info.AccountInfo) (is_native : Bool),
      Slice.index_usize accounts 0#usize = .ok master_account ∧
      vault.is_native_sol_identity_v1 inputs.master.identity = .ok is_native ∧
      pair_forest.plan_terminal_withdrawal_v1 program_id accounts master_account
        inputs.master inputs.request layout.token_start inputs.hints is_native rent = .ok (.Ok wplan) ∧
      pair_forest.plan_terminal_fee_after_withdrawal_v1 program_id accounts master_account
        inputs.master inputs.request layout.token_start inputs.hints inputs.withdrawal
        inputs.has_fee is_native wplan rent = .ok (.Ok fplan) := by
  unfold pair_forest.prepare_terminal_marker_v1 at h
  obtain ⟨master_account, hMaster, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨is_native, hNat, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨r0, _, h⟩ := bind_ok_inv _ _ _ h
  cases r0 with
  | Err _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    obtain ⟨rRes, hRes, h⟩ := bind_ok_inv _ _ _ h
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame, core.convert.FromSame.from] at hRes
    obtain ⟨_, _, hRes⟩ := bind_ok_inv _ _ _ hRes
    have := ok_inj hRes; subst this
    cases (Prod.mk.inj (ok_inj h)).1
  | Ok lay =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨r1, _, h⟩ := bind_ok_inv _ _ _ h
    cases r1 with
    | Err _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
      obtain ⟨rRes, hRes, h⟩ := bind_ok_inv _ _ _ h
      simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, core.convert.FromSame.from] at hRes
      obtain ⟨_, _, hRes⟩ := bind_ok_inv _ _ _ hRes
      have := ok_inj hRes; subst this
      cases (Prod.mk.inj (ok_inj h)).1
    | Ok _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
      obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
      obtain ⟨r2, _, h⟩ := bind_ok_inv _ _ _ h
      cases r2 with
      | Err _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
        obtain ⟨rRes, hRes, h⟩ := bind_ok_inv _ _ _ h
        simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame, core.convert.FromSame.from] at hRes
        obtain ⟨_, _, hRes⟩ := bind_ok_inv _ _ _ hRes
        have := ok_inj hRes; subst this
        cases (Prod.mk.inj (ok_inj h)).1
      | Ok _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
        obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
        obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
        obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
        obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
        obtain ⟨r3, _, h⟩ := bind_ok_inv _ _ _ h
        cases r3 with
        | Err _ =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
          obtain ⟨rRes, hRes, h⟩ := bind_ok_inv _ _ _ h
          simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame, core.convert.FromSame.from] at hRes
          obtain ⟨_, _, hRes⟩ := bind_ok_inv _ _ _ hRes
          have := ok_inj hRes; subst this
          cases (Prod.mk.inj (ok_inj h)).1
        | Ok val1 =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
          obtain ⟨r4, hWPlan, h⟩ := bind_ok_inv _ _ _ h
          cases r4 with
          | Err _ =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
            obtain ⟨rRes, hRes, h⟩ := bind_ok_inv _ _ _ h
            simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame, core.convert.FromSame.from] at hRes
            obtain ⟨_, _, hRes⟩ := bind_ok_inv _ _ _ hRes
            have := ok_inj hRes; subst this
            cases (Prod.mk.inj (ok_inj h)).1
          | Ok val2 =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
            obtain ⟨r5, hFPlan, h⟩ := bind_ok_inv _ _ _ h
            cases r5 with
            | Err _ =>
              simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
              obtain ⟨rRes, hRes, h⟩ := bind_ok_inv _ _ _ h
              simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame, core.convert.FromSame.from] at hRes
              obtain ⟨_, _, hRes⟩ := bind_ok_inv _ _ _ hRes
              have := ok_inj hRes; subst this
              cases (Prod.mk.inj (ok_inj h)).1
            | Ok val3 =>
              simp only [core.result.Result.Insts.CoreOpsTry.branch, lift, bind_ok] at h
              obtain ⟨⟨r6, rt6⟩, _, h⟩ := bind_ok_inv _ _ _ h
              obtain ⟨cf6, hCf6, h⟩ := bind_ok_inv _ _ _ h
              cases r6 with
              | Err _ =>
                simp only [core.result.Result.Insts.CoreOpsTry.branch] at hCf6
                have := ok_inj hCf6; subst this
                obtain ⟨rRes, hRes, h⟩ := bind_ok_inv _ _ _ h
                simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                  core.convert.FromSame, core.convert.FromSame.from] at hRes
                obtain ⟨_, _, hRes⟩ := bind_ok_inv _ _ _ hRes
                have := ok_inj hRes; subst this
                cases (Prod.mk.inj (ok_inj h)).1
              | Ok val4 =>
                simp only [core.result.Result.Insts.CoreOpsTry.branch] at hCf6
                have := ok_inj hCf6; subst this
                have hEq := ok_inj h
                simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at hEq
                rcases hEq with ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
                exact ⟨master_account, is_native, hMaster, hNat, hWPlan, hFPlan⟩

/-- Top-level entrypoint decomposition for `pair_forest.process_pair_forest_terminal_with_host_v1`:
extracts the master account, native-SOL flag, withdrawal and fee plans, and settlement calls
directly from a successful terminal execution. -/
theorem terminal_entrypoint_stages
    {R H : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (hostInst : pair_forest.PairForestTerminalHostV1 H)
    (program_id : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (instruction_data : Slice U8) (current_slot : U64) (rent : solana_rent.Rent)
    (runtime runtimeOut : R) (host hostOut : H)
    (hEntry : pair_forest.process_pair_forest_terminal_with_host_v1
      inst hostInst program_id accounts instruction_data current_slot rent runtime host =
      .ok (.Ok (), runtimeOut, hostOut)) :
    ∃ (inputs : pair_forest.TerminalInputsV1)
      (master_account : solana_account_info.AccountInfo)
      (is_native : Bool)
      (layout : pair_forest.PairForestSpendLayoutV1)
      (wplan fplan : Option pair_forest.TerminalWithdrawalPlanV1)
      (runtime1 runtime2 : R),
      pair_forest.load_terminal_inputs_v1 program_id accounts instruction_data = .ok (.Ok inputs) ∧
      Slice.index_usize accounts 0#usize = .ok master_account ∧
      vault.is_native_sol_identity_v1 inputs.master.identity = .ok is_native ∧
      pair_forest.plan_terminal_withdrawal_v1 program_id accounts master_account
        inputs.master inputs.request layout.token_start inputs.hints is_native rent = .ok (.Ok wplan) ∧
      pair_forest.plan_terminal_fee_after_withdrawal_v1 program_id accounts master_account
        inputs.master inputs.request layout.token_start inputs.hints inputs.withdrawal
        inputs.has_fee is_native wplan rent = .ok (.Ok fplan) ∧
      pair_forest.settle_terminal_withdrawal_v1 inst runtime1 accounts master_account
        layout.token_start wplan = .ok (.Ok (), runtime2) ∧
      (match fplan with
        | none => runtime2 = runtimeOut
        | some fp =>
          pair_forest.settle_terminal_fee_v1 inst runtime2 accounts master_account
            layout.token_start inputs.withdrawal fp = .ok (.Ok (), runtimeOut)) := by
  unfold pair_forest.process_pair_forest_terminal_with_host_v1 at hEntry
  obtain ⟨rLoad, hLoad, hEntry⟩ := bind_ok_inv _ _ _ hEntry
  cases rLoad with
  | Err _ => cases (Prod.mk.inj (ok_inj hEntry)).1
  | Ok inputs =>
    obtain ⟨⟨rPrep, runtime1⟩, hPrep, hEntry⟩ := bind_ok_inv _ _ _ hEntry
    cases rPrep with
    | Err _ => cases (Prod.mk.inj (ok_inj hEntry)).1
    | Ok prepared =>
      rcases prepared with ⟨layout, ready_marker, wplan, fplan, created_len⟩
      obtain ⟨master_account, is_native, hMaster0, hNat, hWPlan, hFPlan⟩ :=
        prepare_terminal_marker_plans_spec inst program_id accounts inputs rent runtime runtime1
          layout ready_marker wplan fplan created_len hPrep
      obtain ⟨⟨rVer, host1⟩, _, hEntry⟩ := bind_ok_inv _ _ _ hEntry
      cases rVer with
      | Err _ => cases (Prod.mk.inj (ok_inj hEntry)).1
      | Ok verified =>
        obtain ⟨ai, hMaster1, hEntry⟩ := bind_ok_inv _ _ _ hEntry
        have hAiEq : ai = master_account := ok_inj (hMaster1.symm.trans hMaster0)
        subst hAiEq
        obtain ⟨⟨rSetW, runtime2⟩, hSetW, hEntry⟩ := bind_ok_inv _ _ _ hEntry
        cases rSetW with
        | Err _ => cases (Prod.mk.inj (ok_inj hEntry)).1
        | Ok u =>
          cases u
          cases fplan with
          | none =>
            obtain ⟨_, _, hEntry⟩ := bind_ok_inv _ _ _ hEntry
            obtain ⟨rWr, _, hEntry⟩ := bind_ok_inv _ _ _ hEntry
            cases rWr with
            | Err _ => cases (Prod.mk.inj (ok_inj hEntry)).1
            | Ok _ =>
              obtain ⟨_, _, hEntry⟩ := bind_ok_inv _ _ _ hEntry
              obtain ⟨_, _, hEntry⟩ := bind_ok_inv _ _ _ hEntry
              have hRt : runtime2 = runtimeOut := (Prod.mk.inj (Prod.mk.inj (ok_inj hEntry)).2).1
              exact ⟨inputs, ai, is_native, layout, wplan, none, runtime1, runtime2,
                hLoad, hMaster0, hNat, hWPlan, hFPlan, hSetW, hRt⟩
          | some fp =>
            obtain ⟨⟨rSetF, runtime3⟩, hSetF, hEntry⟩ := bind_ok_inv _ _ _ hEntry
            obtain ⟨cfF, hCfF, hEntry⟩ := bind_ok_inv _ _ _ hEntry
            cases rSetF with
            | Err _ =>
              simp only [core.result.Result.Insts.CoreOpsTry.branch] at hCfF
              have := ok_inj hCfF; subst this
              obtain ⟨rRes, hRes, hEntry⟩ := bind_ok_inv _ _ _ hEntry
              simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame, core.convert.FromSame.from] at hRes
              obtain ⟨_, _, hRes⟩ := bind_ok_inv _ _ _ hRes
              have := ok_inj hRes; subst this
              cases (Prod.mk.inj (ok_inj hEntry)).1
            | Ok uF =>
              cases uF
              simp only [core.result.Result.Insts.CoreOpsTry.branch] at hCfF
              have := ok_inj hCfF; subst this
              obtain ⟨_, _, hEntry⟩ := bind_ok_inv _ _ _ hEntry
              obtain ⟨rWr, _, hEntry⟩ := bind_ok_inv _ _ _ hEntry
              cases rWr with
              | Err _ => cases (Prod.mk.inj (ok_inj hEntry)).1
              | Ok _ =>
                obtain ⟨_, _, hEntry⟩ := bind_ok_inv _ _ _ hEntry
                obtain ⟨_, _, hEntry⟩ := bind_ok_inv _ _ _ hEntry
                have hRt : runtime3 = runtimeOut := (Prod.mk.inj (Prod.mk.inj (ok_inj hEntry)).2).1
                subst hRt
                exact ⟨inputs, ai, is_native, layout, wplan, some fp, runtime1, runtime2,
                  hLoad, hMaster0, hNat, hWPlan, hFPlan, hSetW, hSetF⟩

#print axioms plan_deposit_transfer_native_spec
#print axioms adjust_native_deposit_spec
#print axioms native_deposit_entrypoint_layer1
#print axioms prepare_terminal_marker_plans_spec
#print axioms terminal_entrypoint_stages
end AspisRefine.NativeSol
