import AspisNativeVaultInvariant

/-! Layer-1 fund-safety proof for a native-SOL deposit against the NEW Pool emission
(`pool-native-sol-20261202`):
- `vault.plan_native_deposit_transfer_from_identity_v1`
- `vault.validate_exact_native_deposit_delta_v1`
- `pair_forest.settle_deposit_transfer_v1` (Native branch)

Proves that any accepted native-SOL deposit:
1. uses the native-SOL identity and canonical 0-byte Pool-owned vault PDA;
2. computes `plan.amount = amount * 10^6` lamports (`NATIVE_SOL_DECIMALS = 9`);
3. requires `vault_before ≥ rent.minimum_balance(0)` and checked arithmetic;
4. settles via a System `transfer` CPI (`invoke_copy_two_v1`) whose post-state
   `(source_after, vault_after)` satisfies exact lamport deltas (`vault_after = vault_before + amount * 10^6`,
   `source_after + amount * 10^6 = source_before`), `vault_after.copied_owner = pool`, and empty vault data;
5. preserves `NativeVaultSolvency pool rentMin outstanding -> outstanding + amount.val`. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace AspisRefine.NativeSol
open Aeneas Aeneas.Std Result AspisX2

/-- Helper: any `Err` branch returning `let pe ← IntoFrom.into ...; ok (Err pe)` cannot equal `ok (Ok x)`. -/
private theorem err_into_ne_ok {α : Type} {e : error.PoolV1ProgramError} {x : α}
    (h : (do
      let pe ← core.convert.IntoFrom.into
        solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError e
      ok (core.result.Result.Err pe)) = Result.ok (core.result.Result.Ok x)) : False := by
  obtain ⟨pe, _, hEq⟩ := bind_ok_inv _ _ _ h
  cases ok_inj hEq

/-- Specification of `vault.plan_native_deposit_transfer_from_identity_v1` on success. -/
theorem plan_native_deposit_spec
    (pkNe : PubkeyNeContract)
    (program_id pool : solana_pubkey.Pubkey)
    (identity : aspis_statement.pool_v1.format.PoolIdentityV1)
    (accounts : Slice solana_account_info.AccountInfo)
    (amount : U32) (rent : solana_rent.Rent)
    (plan : vault.NativeDepositTransferPlanV1)
    (hPlan : vault.plan_native_deposit_transfer_from_identity_v1
      program_id pool identity accounts amount rent = .ok (.Ok plan)) :
    ∃ (three : Array solana_account_info.AccountInfo 3#usize)
      (ai ai1 ai2 : solana_account_info.AccountInfo)
      (sysId : solana_pubkey.Pubkey) (bump : U8) (rentMinU64 : U64),
      (∃ s, vault.exact_three_native_deposit_accounts accounts = .ok (.Ok three, s)) ∧
      Array.index_usize three 0#usize = .ok ai ∧
      Array.index_usize three 1#usize = .ok ai1 ∧
      Array.index_usize three 2#usize = .ok ai2 ∧
      vault.is_native_sol_identity_v1 identity = .ok true ∧
      solana_sdk_ids.system_program.id = .ok sysId ∧
      ai2.key = sysId ∧
      ai.owner = sysId ∧ ai.is_signer = true ∧ ai.is_writable = true ∧ ai.executable = false ∧
      vault.pool_v1_native_vault_address program_id pool = .ok (ai1.key, bump) ∧
      ai1.owner = program_id ∧ ai1.executable = false ∧ ai1.is_signer = false ∧ ai1.is_writable = true ∧
      solana_account_info.AccountInfo.data_is_empty ai1 = .ok true ∧
      solana_rent.Rent.minimum_balance rent 0#usize = .ok rentMinU64 ∧
      rentMinU64.val ≤ plan.vault_before.val ∧
      solana_account_info.AccountInfo.impl.lamports ai1 = .ok plan.vault_before ∧
      solana_account_info.AccountInfo.impl.lamports ai = .ok plan.source_before ∧
      plan.source = ai.key ∧ plan.vault = ai1.key ∧
      plan.amount.val = amount.val * NATIVE_SOL_UNIT ∧
      plan.source_after.val + plan.amount.val = plan.source_before.val ∧
      plan.vault_after.val = plan.vault_before.val + plan.amount.val ∧
      solana_system_interface.instruction.transfer ai.key ai1.key plan.amount = .ok plan.instruction := by
  unfold vault.plan_native_deposit_transfer_from_identity_v1 at hPlan
  obtain ⟨⟨r, s⟩, hExact, hPlan⟩ := bind_ok_inv _ _ _ hPlan
  cases r with
  | Err err => cases ok_inj hPlan
  | Ok three =>
    obtain ⟨ai, hAi, hPlan⟩ := bind_ok_inv _ _ _ hPlan
    obtain ⟨ai1, hAi1, hPlan⟩ := bind_ok_inv _ _ _ hPlan
    obtain ⟨ai2, hAi2, hPlan⟩ := bind_ok_inv _ _ _ hPlan
    obtain ⟨b, hNat, hPlan⟩ := bind_ok_inv _ _ _ hPlan
    cases b with
    | false => exact False.elim (err_into_ne_ok hPlan)
    | true =>
      obtain ⟨sysId, hSysId, hPlan⟩ := bind_ok_inv _ _ _ hPlan
      obtain ⟨b1, hB1, hPlan⟩ := bind_ok_inv _ _ _ hPlan
      cases b1 with
      | true => exact False.elim (err_into_ne_ok hPlan)
      | false =>
        have hAi2Key := pkNe _ _ hB1
        cases hAi2Exec : ai2.executable with
        | false => simp only [hAi2Exec] at hPlan; exact False.elim (err_into_ne_ok hPlan)
        | true =>
          simp only [hAi2Exec] at hPlan
          cases hAi2Sig : ai2.is_signer with
          | true => simp only [hAi2Sig] at hPlan; exact False.elim (err_into_ne_ok hPlan)
          | false =>
            simp only [hAi2Sig] at hPlan
            cases hAi2Wr : ai2.is_writable with
            | true => simp only [hAi2Wr] at hPlan; exact False.elim (err_into_ne_ok hPlan)
            | false =>
              simp only [hAi2Wr] at hPlan
              obtain ⟨b2, hB2, hPlan⟩ := bind_ok_inv _ _ _ hPlan
              cases b2 with
              | true => exact False.elim (err_into_ne_ok hPlan)
              | false =>
                have hAiOwn := pkNe _ _ hB2
                cases hAiSig : ai.is_signer with
                | false => simp only [hAiSig] at hPlan; exact False.elim (err_into_ne_ok hPlan)
                | true =>
                  simp only [hAiSig] at hPlan
                  cases hAiWr : ai.is_writable with
                  | false => simp only [hAiWr] at hPlan; exact False.elim (err_into_ne_ok hPlan)
                  | true =>
                    simp only [hAiWr] at hPlan
                    cases hAiExec : ai.executable with
                    | true => simp only [hAiExec] at hPlan; exact False.elim (err_into_ne_ok hPlan)
                    | false =>
                      simp only [hAiExec] at hPlan
                      obtain ⟨⟨expVault, bump⟩, hPda, hPlan⟩ := bind_ok_inv _ _ _ hPlan
                      obtain ⟨b3, hB3, hPlan⟩ := bind_ok_inv _ _ _ hPlan
                      cases b3 with
                      | true => exact False.elim (err_into_ne_ok hPlan)
                      | false =>
                        have hAi1Key := pkNe _ _ hB3
                        obtain ⟨b4, hB4, hPlan⟩ := bind_ok_inv _ _ _ hPlan
                        cases b4 with
                        | true => exact False.elim (err_into_ne_ok hPlan)
                        | false =>
                          have hAi1Own := pkNe _ _ hB4
                          cases hAi1Exec : ai1.executable with
                          | true => simp only [hAi1Exec] at hPlan; exact False.elim (err_into_ne_ok hPlan)
                          | false =>
                            simp only [hAi1Exec] at hPlan
                            cases hAi1Sig : ai1.is_signer with
                            | true => simp only [hAi1Sig] at hPlan; exact False.elim (err_into_ne_ok hPlan)
                            | false =>
                              simp only [hAi1Sig] at hPlan
                              cases hAi1Wr : ai1.is_writable with
                              | false => simp only [hAi1Wr] at hPlan; exact False.elim (err_into_ne_ok hPlan)
                              | true =>
                                simp only [hAi1Wr] at hPlan
                                obtain ⟨b5, hEmpty, hPlan⟩ := bind_ok_inv _ _ _ hPlan
                                cases b5 with
                                | false => exact False.elim (err_into_ne_ok hPlan)
                                | true =>
                                  obtain ⟨vBefore, hVBefore, hPlan⟩ := bind_ok_inv _ _ _ hPlan
                                  obtain ⟨rentMinU64, hRentMin, hPlan⟩ := bind_ok_inv _ _ _ hPlan
                                  by_cases hLt : vBefore < rentMinU64
                                  · simp only [if_pos hLt] at hPlan
                                    exact False.elim (err_into_ne_ok hPlan)
                                  · simp only [if_neg hLt] at hPlan
                                    obtain ⟨r1, hBase, hPlan⟩ := bind_ok_inv _ _ _ hPlan
                                    cases r1 with
                                    | Err err =>
                                      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
                                        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hPlan
                                      obtain ⟨pe, _, hErr⟩ := bind_ok_inv _ _ _ hPlan
                                      cases ok_inj hErr
                                    | Ok val =>
                                      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hPlan
                                      obtain ⟨sBefore, hSBefore, hPlan⟩ := bind_ok_inv _ _ _ hPlan
                                      simp only [Aeneas.Std.lift, bind_ok] at hPlan
                                      cases hSub : U64.checked_sub sBefore val with
                                      | none => simp only [hSub] at hPlan; exact False.elim (err_into_ne_ok hPlan)
                                      | some sAfter =>
                                        simp only [hSub] at hPlan
                                        cases hAdd : U64.checked_add vBefore val with
                                        | none => simp only [hAdd] at hPlan; exact False.elim (err_into_ne_ok hPlan)
                                        | some vAfter =>
                                          simp only [hAdd] at hPlan
                                          obtain ⟨ix, hIx, hPlan⟩ := bind_ok_inv _ _ _ hPlan
                                          have hEq := core.result.Result.Ok.inj (ok_inj hPlan)
                                          subst hEq
                                          have hRentLe : rentMinU64.val ≤ vBefore.val := by
                                            change ¬ (vBefore.val < rentMinU64.val) at hLt
                                            omega
                                          have hVal := value_to_base_units_native_sol amount val hBase
                                          have hSubV := (u64_checked_sub_spec_val sBefore val sAfter hSub).1
                                          have hAddV := (u64_checked_add_spec_val vBefore val vAfter hAdd).1
                                          rw [← hAi1Key] at hPda
                                          exact ⟨three, ai, ai1, ai2, sysId, bump, rentMinU64,
                                            ⟨s, hExact⟩, hAi, hAi1, hAi2, hNat, hSysId, hAi2Key,
                                            hAiOwn, hAiSig, hAiWr, hAiExec, hPda, hAi1Own,
                                            hAi1Exec, hAi1Sig, hAi1Wr, hEmpty, hRentMin, hRentLe,
                                            hVBefore, hSBefore, rfl, rfl, hVal, hSubV, hAddV, hIx⟩

/-- Specification of `vault.validate_exact_native_deposit_delta_v1` on success. -/
theorem validate_native_deposit_delta_spec
    (pkNe : PubkeyNeContract) (vecEmpty : VecIsEmptyContract)
    (program_id : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (plan : vault.NativeDepositTransferPlanV1)
    (source_after vault_after : account_write.AccountCopyV1)
    (hVal : vault.validate_exact_native_deposit_delta_v1
      program_id accounts plan source_after vault_after = .ok (.Ok ())) :
    source_after.copied_lamports = plan.source_after ∧
    vault_after.copied_lamports = plan.vault_after ∧
    NativeVaultShape program_id vault_after := by
  unfold vault.validate_exact_native_deposit_delta_v1 at hVal
  obtain ⟨⟨r, _⟩, _, hVal⟩ := bind_ok_inv _ _ _ hVal
  cases r with
  | Err err => cases ok_inj hVal
  | Ok three =>
    obtain ⟨ai, _, hVal⟩ := bind_ok_inv _ _ _ hVal
    obtain ⟨ai1, _, hVal⟩ := bind_ok_inv _ _ _ hVal
    obtain ⟨ai2, _, hVal⟩ := bind_ok_inv _ _ _ hVal
    obtain ⟨b, _, hVal⟩ := bind_ok_inv _ _ _ hVal
    cases b with
    | true => exact False.elim (err_into_ne_ok hVal)
    | false =>
      obtain ⟨b1, _, hVal⟩ := bind_ok_inv _ _ _ hVal
      cases b1 with
      | true => exact False.elim (err_into_ne_ok hVal)
      | false =>
        obtain ⟨_, _, hVal⟩ := bind_ok_inv _ _ _ hVal
        obtain ⟨b2, _, hVal⟩ := bind_ok_inv _ _ _ hVal
        cases b2 with
        | true => exact False.elim (err_into_ne_ok hVal)
        | false =>
          by_cases hS : source_after.copied_lamports != plan.source_after
          · simp only [if_pos hS] at hVal; exact False.elim (err_into_ne_ok hVal)
          · simp only [if_neg hS] at hVal
            by_cases hV : vault_after.copied_lamports != plan.vault_after
            · simp only [if_pos hV] at hVal; exact False.elim (err_into_ne_ok hVal)
            · simp only [if_neg hV] at hVal
              obtain ⟨b3, hB3, hVal⟩ := bind_ok_inv _ _ _ hVal
              cases b3 with
              | true => exact False.elim (err_into_ne_ok hVal)
              | false =>
                obtain ⟨b4, hB4, hVal⟩ := bind_ok_inv _ _ _ hVal
                cases b4 with
                | false => exact False.elim (err_into_ne_ok hVal)
                | true =>
                  have hSEq : source_after.copied_lamports = plan.source_after := by
                    simp only [bne_iff_ne, ne_eq, not_not] at hS; exact hS
                  have hVEq : vault_after.copied_lamports = plan.vault_after := by
                    simp only [bne_iff_ne, ne_eq, not_not] at hV; exact hV
                  exact ⟨hSEq, hVEq, pkNe _ _ hB3, vecEmpty _ hB4⟩

/-- Specification of the Native branch of `pair_forest.settle_deposit_transfer_v1` on success. -/
theorem settle_native_deposit_spec
    {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program_id : solana_pubkey.Pubkey) (runtime runtimeOut : R)
    (accounts : Slice solana_account_info.AccountInfo) (token_start : Usize)
    (plan : vault.NativeDepositTransferPlanV1)
    (hSettle : pair_forest.settle_deposit_transfer_v1 inst program_id runtime accounts token_start
      (.Native plan) = .ok (.Ok (), runtimeOut)) :
    ∃ (native_accounts : Slice solana_account_info.AccountInfo)
      (infos : Array solana_account_info.AccountInfo 3#usize)
      (source_after vault_after : account_write.AccountCopyV1),
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        solana_account_info.AccountInfo) accounts
        { start := token_start, «end» := Std.Usize.wrapping_add token_start 3#usize } =
        .ok native_accounts ∧
      (∃ s, vault.exact_native_deposit_transfer_account_infos_v1 native_accounts = .ok (.Ok infos, s)) ∧
      inst.invoke_copy_two_v1 runtime plan.instruction (Array.to_slice infos) 0#usize 1#usize =
        .ok (.Ok (source_after, vault_after), runtimeOut) ∧
      vault.validate_exact_native_deposit_delta_v1 program_id native_accounts plan source_after vault_after =
        .ok (.Ok ()) := by
  unfold pair_forest.settle_deposit_transfer_v1 at hSettle
  simp only [Aeneas.Std.lift, bind_ok] at hSettle
  obtain ⟨natAccs, hSlice, hSettle⟩ := bind_ok_inv _ _ _ hSettle
  obtain ⟨⟨r, s⟩, hInfos, hSettle⟩ := bind_ok_inv _ _ _ hSettle
  cases r with
  | Err err =>
    cases (Prod.mk.inj (ok_inj hSettle)).1
  | Ok infos =>
    obtain ⟨⟨r1, rt1⟩, hInvoke, hSettle⟩ := bind_ok_inv _ _ _ hSettle
    obtain ⟨cf, hCf, hSettle⟩ := bind_ok_inv _ _ _ hSettle
    cases r1 with
    | Err err =>
      have hCf' : cf = core.ops.control_flow.ControlFlow.Break (core.result.Result.Err err) :=
        (ok_inj hCf).symm
      subst hCf'
      obtain ⟨r2, hr2, hEq⟩ := bind_ok_inv _ _ _ hSettle
      have hr2' : ∃ v, r2 = core.result.Result.Err v := by
        unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at hr2
        obtain ⟨v, _, hr2⟩ := bind_ok_inv _ _ _ hr2
        exact ⟨v, (ok_inj hr2).symm⟩
      obtain ⟨v, hv⟩ := hr2'
      have h1 := (Prod.mk.inj (ok_inj hEq)).1
      rw [hv] at h1; cases h1
    | Ok pair =>
      rcases pair with ⟨source_after, vault_after⟩
      have hCf' : cf = core.ops.control_flow.ControlFlow.Continue (source_after, vault_after) :=
        (ok_inj hCf).symm
      subst hCf'
      obtain ⟨r2, hDelta, hEq⟩ := bind_ok_inv _ _ _ hSettle
      rcases Prod.mk.inj (ok_inj hEq) with ⟨hR2, hRt⟩
      subst hR2; subst hRt
      exact ⟨natAccs, infos, source_after, vault_after, hSlice, ⟨s, hInfos⟩, hInvoke, hDelta⟩

/-- Layer-1 theorem for a native-SOL deposit against the NEW Pool emission:
any accepted `plan_native_deposit_transfer_from_identity_v1` + `settle_deposit_transfer_v1 (.Native plan)`
executes a System transfer CPI of `amount * 10^6` lamports into the canonical Pool-owned 0-byte vault PDA,
verifies exact pre/post lamport deltas, and preserves `NativeVaultSolvency` from `outstanding` to
`outstanding + amount.val`. -/
theorem native_deposit_layer1
    {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (pkNe : PubkeyNeContract) (vecEmpty : VecIsEmptyContract)
    (program_id pool : solana_pubkey.Pubkey)
    (identity : aspis_statement.pool_v1.format.PoolIdentityV1)
    (accounts : Slice solana_account_info.AccountInfo) (token_start : Usize)
    (amount : U32) (rent : solana_rent.Rent)
    (runtime runtimeOut : R)
    (plan : vault.NativeDepositTransferPlanV1)
    (native_accounts : Slice solana_account_info.AccountInfo)
    (hSlice : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      solana_account_info.AccountInfo) accounts
      { start := token_start, «end» := Std.Usize.wrapping_add token_start 3#usize } = .ok native_accounts)
    (hPlan : vault.plan_native_deposit_transfer_from_identity_v1
      program_id pool identity native_accounts amount rent = .ok (.Ok plan))
    (hSettle : pair_forest.settle_deposit_transfer_v1 inst program_id runtime accounts token_start
      (.Native plan) = .ok (.Ok (), runtimeOut)) :
    ∃ (source_after vault_after : account_write.AccountCopyV1)
      (infos : Array solana_account_info.AccountInfo 3#usize)
      (bump : U8) (rentMinU64 : U64),
      vault.is_native_sol_identity_v1 identity = .ok true ∧
      vault.pool_v1_native_vault_address program_id pool = .ok (plan.vault, bump) ∧
      solana_rent.Rent.minimum_balance rent 0#usize = .ok rentMinU64 ∧
      rentMinU64.val ≤ plan.vault_before.val ∧
      plan.amount.val = amount.val * NATIVE_SOL_UNIT ∧
      solana_system_interface.instruction.transfer plan.source plan.vault plan.amount = .ok plan.instruction ∧
      inst.invoke_copy_two_v1 runtime plan.instruction (Array.to_slice infos) 0#usize 1#usize =
        .ok (.Ok (source_after, vault_after), runtimeOut) ∧
      source_after.copied_lamports.val + amount.val * NATIVE_SOL_UNIT = plan.source_before.val ∧
      vault_after.copied_lamports.val = plan.vault_before.val + amount.val * NATIVE_SOL_UNIT ∧
      NativeVaultShape program_id vault_after ∧
      (∀ (rentMin outstanding : Nat) (vault_before_copy : account_write.AccountCopyV1),
        vault_before_copy.copied_lamports = plan.vault_before →
        NativeVaultSolvency program_id rentMin outstanding vault_before_copy →
        NativeVaultSolvency program_id rentMin (outstanding + amount.val) vault_after) := by
  obtain ⟨three, ai, ai1, ai2, sysId, bump, rentMinU64, _, _, _, _, hNat, _, _,
    _, _, _, _, hPda, _, _, _, _, _, hRentMin, hRentLe, _, _, hSrc, hVlt,
    hAmt, hSubV, hAddV, hIx⟩ :=
    plan_native_deposit_spec pkNe program_id pool identity native_accounts amount rent plan hPlan
  obtain ⟨natAccs', infos, source_after, vault_after, hSlice', _, hInvoke, hDelta⟩ :=
    settle_native_deposit_spec inst program_id runtime runtimeOut accounts token_start plan hSettle
  have hNatEq : natAccs' = native_accounts := ok_inj (hSlice'.symm.trans hSlice)
  rw [hNatEq] at hDelta
  obtain ⟨hSLa, hVLa, hShape⟩ :=
    validate_native_deposit_delta_spec pkNe vecEmpty program_id native_accounts plan source_after vault_after hDelta
  refine ⟨source_after, vault_after, infos, bump, rentMinU64, hNat, ?_, hRentMin, hRentLe,
    hAmt, ?_, hInvoke, ?_, ?_, hShape, ?_⟩
  · rw [hVlt]; exact hPda
  · rw [hSrc, hVlt]; exact hIx
  · rw [hSLa, ← hAmt]; exact hSubV
  · rw [hVLa, ← hAmt]; exact hAddV
  · intro rentMin outstanding vault_before_copy hCopyLa hInv
    exact native_vault_deposit_solvent program_id rentMin outstanding amount.val
      vault_before_copy vault_after hInv hShape (by rw [hCopyLa, hVLa, ← hAmt]; exact hAddV)

#print axioms plan_native_deposit_spec
#print axioms validate_native_deposit_delta_spec
#print axioms settle_native_deposit_spec
#print axioms native_deposit_layer1
end AspisRefine.NativeSol
