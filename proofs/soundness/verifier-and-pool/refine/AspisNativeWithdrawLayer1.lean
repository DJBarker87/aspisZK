import AspisNativeVaultInvariant

/-! Layer-1 fund-safety proofs for native-SOL withdrawal and native-SOL fee payout
against the NEW Pool emission (`pool-native-sol-20261202`):
- `vault.plan_native_withdrawal_transfer_from_identity_v1`
- `pair_forest.plan_terminal_fee_after_withdrawal_v1` (Native branch)
- `pair_forest.settle_terminal_withdrawal_v1` (Native branch)
- `pair_forest.settle_terminal_fee_v1` (Native branch)
- Named Pool-function boundary row `AspisContracts.AccountWriteBoundary.transferLamportsPoolFnV2`

Covers:
1. `native_withdraw_layer1`: native-SOL withdrawal (no fee),
2. `native_withdraw_fee_layer1`: native-SOL withdrawal + native-SOL fee payout,
3. `native_transfer_fee_layer1`: native-SOL private transfer + native-SOL fee payout. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace AspisRefine.NativeSol
open Aeneas Aeneas.Std Result AspisX2

/-- Named SDK equality contract for `Pubkey::eq` returning `false` on distinct keys. -/
def PubkeyEqContract : Prop :=
  ∀ x y : solana_pubkey.Pubkey,
    solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq x y = .ok false → x ≠ y

private theorem err_into_ne_ok_w {α : Type} {e : error.PoolV1ProgramError} {x : α}
    (h : (do
      let pe ← core.convert.IntoFrom.into
        solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError e
      ok (core.result.Result.Err pe)) = Result.ok (core.result.Result.Ok x)) : False := by
  obtain ⟨pe, _, hEq⟩ := bind_ok_inv _ _ _ h
  cases ok_inj hEq

/-- Shared body inversion for `vault.plan_native_withdrawal_transfer_from_identity_v1`
after the `bump_hints` branch has validated `native_vault_address_ok_v1`. -/
private theorem plan_native_withdrawal_body_spec
    (pkNe : PubkeyNeContract) (pkEq : PubkeyEqContract)
    (program_id pool : solana_pubkey.Pubkey)
    (vault_account destination_account : solana_account_info.AccountInfo)
    (destination : solana_pubkey.Pubkey) (amount : U32)
    (bump_hints : Option vault.VaultBumpHintsV1) (rent : solana_rent.Rent)
    (plan : vault.NativeWithdrawalTransferPlanV1)
    (hBody :
      (do
        let b1 ← vault.native_vault_address_ok_v1 program_id pool vault_account.key bump_hints
        if b1 then
          let b2 ← core.cmp.PartialEq.ne.trait_default
            solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey vault_account.owner program_id
          if b2 then
            let pe ← core.convert.IntoFrom.into
              solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError
              error.PoolV1ProgramError.InvalidVaultTokenAddress
            ok (core.result.Result.Err pe)
          else if vault_account.executable then
            let pe ← core.convert.IntoFrom.into
              solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError
              error.PoolV1ProgramError.InvalidVaultTokenAddress
            ok (core.result.Result.Err pe)
          else if vault_account.is_signer then
            let pe ← core.convert.IntoFrom.into
              solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError
              error.PoolV1ProgramError.InvalidVaultTokenAddress
            ok (core.result.Result.Err pe)
          else if vault_account.is_writable then
            let b3 ← solana_account_info.AccountInfo.data_is_empty vault_account
            if b3 then
              let b4 ← core.cmp.PartialEq.ne.trait_default
                solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey destination_account.key destination
              if b4 then
                let pe ← core.convert.IntoFrom.into
                  solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError
                  error.PoolV1ProgramError.InvalidDestinationTokenAccount
                ok (core.result.Result.Err pe)
              else
                let b5 ← solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq
                  destination_account.key vault_account.key
                if b5 then
                  let pe ← core.convert.IntoFrom.into
                    solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError
                    error.PoolV1ProgramError.InvalidDestinationTokenAccount
                  ok (core.result.Result.Err pe)
                else
                  let p ← solana_sdk_ids.system_program.id
                  let b6 ← core.cmp.PartialEq.ne.trait_default
                    solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey destination_account.owner p
                  if b6 then
                    let pe ← core.convert.IntoFrom.into
                      solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError
                      error.PoolV1ProgramError.InvalidDestinationTokenAccount
                    ok (core.result.Result.Err pe)
                  else
                    let b7 ← solana_account_info.AccountInfo.data_is_empty destination_account
                    if b7 then
                      if destination_account.is_writable then
                        if destination_account.executable then
                          let pe ← core.convert.IntoFrom.into
                            solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError
                            error.PoolV1ProgramError.InvalidDestinationTokenAccount
                          ok (core.result.Result.Err pe)
                        else
                          let r ← vault.value_to_base_units_v1 amount vault.NATIVE_SOL_DECIMALS
                          let cf ← core.result.Result.Insts.CoreOpsTry.branch r
                          match cf with
                          | core.ops.control_flow.ControlFlow.Continue val =>
                            let rent_min ← solana_rent.Rent.minimum_balance rent 0#usize
                            let vault_before ← solana_account_info.AccountInfo.impl.lamports vault_account
                            let o ← lift (U64.checked_sub vault_before val)
                            match o with
                            | none =>
                              let pe ← core.convert.IntoFrom.into
                                solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError
                                error.PoolV1ProgramError.InsufficientVaultFunds
                              ok (core.result.Result.Err pe)
                            | some value =>
                              if value < rent_min then
                                let pe ← core.convert.IntoFrom.into
                                  solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError
                                  error.PoolV1ProgramError.InsufficientVaultFunds
                                ok (core.result.Result.Err pe)
                              else
                                let destination_before ←
                                  solana_account_info.AccountInfo.impl.lamports destination_account
                                let o1 ← lift (U64.checked_add destination_before val)
                                match o1 with
                                | none =>
                                  let pe ← core.convert.IntoFrom.into
                                    solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError
                                    error.PoolV1ProgramError.ArithmeticOverflow
                                  ok (core.result.Result.Err pe)
                                | some value1 =>
                                  ok (core.result.Result.Ok
                                    ({ vault := vault_account.key,
                                       destination := destination_account.key,
                                       amount := val,
                                       vault_before,
                                       vault_after := value,
                                       destination_before,
                                       destination_after := value1 } : vault.NativeWithdrawalTransferPlanV1))
                          | core.ops.control_flow.ControlFlow.Break residual =>
                            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                              vault.NativeWithdrawalTransferPlanV1
                              (core.convert.FromSame solana_program_error.ProgramError) residual
                      else
                        let pe ← core.convert.IntoFrom.into
                          solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError
                          error.PoolV1ProgramError.InvalidDestinationTokenAccount
                        ok (core.result.Result.Err pe)
                    else
                      let pe ← core.convert.IntoFrom.into
                        solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError
                        error.PoolV1ProgramError.InvalidDestinationTokenAccount
                      ok (core.result.Result.Err pe)
            else
              let pe ← core.convert.IntoFrom.into
                solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError
                error.PoolV1ProgramError.InvalidVaultTokenAddress
              ok (core.result.Result.Err pe)
          else
            let pe ← core.convert.IntoFrom.into
              solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError
              error.PoolV1ProgramError.InvalidVaultTokenAddress
            ok (core.result.Result.Err pe)
        else
          let pe ← core.convert.IntoFrom.into
            solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError
            error.PoolV1ProgramError.InvalidVaultTokenAddress
          ok (core.result.Result.Err pe)) = .ok (.Ok plan)) :
    ∃ (sysId : solana_pubkey.Pubkey) (rentMinU64 : U64),
      vault.native_vault_address_ok_v1 program_id pool vault_account.key bump_hints = .ok true ∧
      vault_account.owner = program_id ∧
      vault_account.executable = false ∧ vault_account.is_signer = false ∧ vault_account.is_writable = true ∧
      solana_account_info.AccountInfo.data_is_empty vault_account = .ok true ∧
      destination_account.key = destination ∧
      vault_account.key ≠ destination_account.key ∧
      solana_sdk_ids.system_program.id = .ok sysId ∧
      destination_account.owner = sysId ∧
      solana_account_info.AccountInfo.data_is_empty destination_account = .ok true ∧
      destination_account.is_writable = true ∧ destination_account.executable = false ∧
      solana_rent.Rent.minimum_balance rent 0#usize = .ok rentMinU64 ∧
      rentMinU64.val ≤ plan.vault_after.val ∧
      solana_account_info.AccountInfo.impl.lamports vault_account = .ok plan.vault_before ∧
      solana_account_info.AccountInfo.impl.lamports destination_account = .ok plan.destination_before ∧
      plan.vault = vault_account.key ∧ plan.destination = destination_account.key ∧
      plan.amount.val = amount.val * NATIVE_SOL_UNIT ∧
      plan.vault_after.val + plan.amount.val = plan.vault_before.val ∧
      plan.destination_after.val = plan.destination_before.val + plan.amount.val ∧
      plan.destination_before.val + plan.amount.val < 2 ^ 64 := by
  obtain ⟨b1, hAddr, hBody⟩ := bind_ok_inv _ _ _ hBody
  cases b1 with
  | false => exact False.elim (err_into_ne_ok_w hBody)
  | true =>
    obtain ⟨b2, hB2, hBody⟩ := bind_ok_inv _ _ _ hBody
    cases b2 with
    | true => exact False.elim (err_into_ne_ok_w hBody)
    | false =>
      have hVOwn := pkNe _ _ hB2
      cases hVExec : vault_account.executable with
      | true => simp only [hVExec] at hBody; exact False.elim (err_into_ne_ok_w hBody)
      | false =>
        simp only [hVExec] at hBody
        cases hVSig : vault_account.is_signer with
        | true => simp only [hVSig] at hBody; exact False.elim (err_into_ne_ok_w hBody)
        | false =>
          simp only [hVSig] at hBody
          cases hVWr : vault_account.is_writable with
          | false => simp only [hVWr] at hBody; exact False.elim (err_into_ne_ok_w hBody)
          | true =>
            simp only [hVWr] at hBody
            obtain ⟨b3, hVEmpty, hBody⟩ := bind_ok_inv _ _ _ hBody
            cases b3 with
            | false => exact False.elim (err_into_ne_ok_w hBody)
            | true =>
              obtain ⟨b4, hB4, hBody⟩ := bind_ok_inv _ _ _ hBody
              cases b4 with
              | true => exact False.elim (err_into_ne_ok_w hBody)
              | false =>
                have hDestKey := pkNe _ _ hB4
                obtain ⟨b5, hB5, hBody⟩ := bind_ok_inv _ _ _ hBody
                cases b5 with
                | true => exact False.elim (err_into_ne_ok_w hBody)
                | false =>
                  have hNeq : vault_account.key ≠ destination_account.key :=
                    Ne.symm (pkEq _ _ hB5)
                  obtain ⟨sysId, hSysId, hBody⟩ := bind_ok_inv _ _ _ hBody
                  obtain ⟨b6, hB6, hBody⟩ := bind_ok_inv _ _ _ hBody
                  cases b6 with
                  | true => exact False.elim (err_into_ne_ok_w hBody)
                  | false =>
                    have hDOwn := pkNe _ _ hB6
                    obtain ⟨b7, hDEmpty, hBody⟩ := bind_ok_inv _ _ _ hBody
                    cases b7 with
                    | false => exact False.elim (err_into_ne_ok_w hBody)
                    | true =>
                      cases hDWr : destination_account.is_writable with
                      | false => simp only [hDWr] at hBody; exact False.elim (err_into_ne_ok_w hBody)
                      | true =>
                        simp only [hDWr] at hBody
                        cases hDExec : destination_account.executable with
                        | true => simp only [hDExec] at hBody; exact False.elim (err_into_ne_ok_w hBody)
                        | false =>
                          simp only [hDExec] at hBody
                          obtain ⟨r, hBase, hBody⟩ := bind_ok_inv _ _ _ hBody
                          obtain ⟨cf, hCf, hBody⟩ := bind_ok_inv _ _ _ hBody
                          cases r with
                          | Err err =>
                            have hCf' : cf = core.ops.control_flow.ControlFlow.Break (core.result.Result.Err err) :=
                              (ok_inj hCf).symm
                            subst hCf'
                            unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at hBody
                            obtain ⟨pe, _, hErr⟩ := bind_ok_inv _ _ _ hBody
                            cases ok_inj hErr
                          | Ok val =>
                            have hCf' : cf = core.ops.control_flow.ControlFlow.Continue val :=
                              (ok_inj hCf).symm
                            subst hCf'
                            obtain ⟨rentMinU64, hRentMin, hBody⟩ := bind_ok_inv _ _ _ hBody
                            obtain ⟨vBefore, hVBefore, hBody⟩ := bind_ok_inv _ _ _ hBody
                            obtain ⟨o, hO, hBody⟩ := bind_ok_inv _ _ _ hBody
                            have hO' : o = U64.checked_sub vBefore val := (ok_inj hO).symm
                            subst hO'
                            cases hSub : U64.checked_sub vBefore val with
                            | none => simp only [hSub] at hBody; exact False.elim (err_into_ne_ok_w hBody)
                            | some vAfter =>
                              simp only [hSub] at hBody
                              by_cases hLt : vAfter < rentMinU64
                              · simp only [if_pos hLt] at hBody
                                exact False.elim (err_into_ne_ok_w hBody)
                              · simp only [if_neg hLt] at hBody
                                obtain ⟨dBefore, hDBefore, hBody⟩ := bind_ok_inv _ _ _ hBody
                                obtain ⟨o1, hO1, hBody⟩ := bind_ok_inv _ _ _ hBody
                                have hO1' : o1 = U64.checked_add dBefore val := (ok_inj hO1).symm
                                subst hO1'
                                cases hAdd : U64.checked_add dBefore val with
                                | none => simp only [hAdd] at hBody; exact False.elim (err_into_ne_ok_w hBody)
                                | some dAfter =>
                                  simp only [hAdd] at hBody
                                  have hEq := core.result.Result.Ok.inj (ok_inj hBody)
                                  subst hEq
                                  have hRentLe : rentMinU64.val ≤ vAfter.val := by
                                    change ¬ (vAfter.val < rentMinU64.val) at hLt
                                    omega
                                  have hVal := value_to_base_units_native_sol amount val hBase
                                  have hSubV := (u64_checked_sub_spec_val vBefore val vAfter hSub).1
                                  have hAddV := u64_checked_add_spec_val dBefore val dAfter hAdd
                                  exact ⟨sysId, rentMinU64, hAddr, hVOwn, rfl, rfl, rfl,
                                    hVEmpty, hDestKey, hNeq, hSysId, hDOwn, hDEmpty, rfl, rfl,
                                    hRentMin, hRentLe, hVBefore, hDBefore, rfl, rfl, hVal, hSubV,
                                    hAddV.1, hAddV.2⟩

/-- Specification of `vault.plan_native_withdrawal_transfer_from_identity_v1` on success
(covering both `bump_hints = none` and `bump_hints = some hints`). -/
theorem plan_native_withdrawal_spec
    (pkNe : PubkeyNeContract) (pkEq : PubkeyEqContract)
    (program_id pool : solana_pubkey.Pubkey)
    (identity : aspis_statement.pool_v1.format.PoolIdentityV1)
    (vault_account destination_account : solana_account_info.AccountInfo)
    (destination : solana_pubkey.Pubkey) (amount : U32)
    (bump_hints : Option vault.VaultBumpHintsV1) (rent : solana_rent.Rent)
    (plan : vault.NativeWithdrawalTransferPlanV1)
    (hPlan : vault.plan_native_withdrawal_transfer_from_identity_v1
      program_id pool identity vault_account destination_account destination amount bump_hints rent =
      .ok (.Ok plan)) :
    ∃ (sysId : solana_pubkey.Pubkey) (rentMinU64 : U64),
      0 < amount.val ∧
      vault.is_native_sol_identity_v1 identity = .ok true ∧
      vault.native_vault_address_ok_v1 program_id pool vault_account.key bump_hints = .ok true ∧
      vault_account.owner = program_id ∧
      vault_account.executable = false ∧ vault_account.is_signer = false ∧ vault_account.is_writable = true ∧
      solana_account_info.AccountInfo.data_is_empty vault_account = .ok true ∧
      destination_account.key = destination ∧
      vault_account.key ≠ destination_account.key ∧
      solana_sdk_ids.system_program.id = .ok sysId ∧
      destination_account.owner = sysId ∧
      solana_account_info.AccountInfo.data_is_empty destination_account = .ok true ∧
      destination_account.is_writable = true ∧ destination_account.executable = false ∧
      solana_rent.Rent.minimum_balance rent 0#usize = .ok rentMinU64 ∧
      rentMinU64.val ≤ plan.vault_after.val ∧
      solana_account_info.AccountInfo.impl.lamports vault_account = .ok plan.vault_before ∧
      solana_account_info.AccountInfo.impl.lamports destination_account = .ok plan.destination_before ∧
      plan.vault = vault_account.key ∧ plan.destination = destination_account.key ∧
      plan.amount.val = amount.val * NATIVE_SOL_UNIT ∧
      plan.vault_after.val + plan.amount.val = plan.vault_before.val ∧
      plan.destination_after.val = plan.destination_before.val + plan.amount.val ∧
      plan.destination_before.val + plan.amount.val < 2 ^ 64 := by
  unfold vault.plan_native_withdrawal_transfer_from_identity_v1 at hPlan
  by_cases hZero : amount = 0#u32
  · simp only [if_pos hZero] at hPlan; exact False.elim (err_into_ne_ok_w hPlan)
  · simp only [if_neg hZero] at hPlan
    have hPos : 0 < amount.val := by
      have hne : amount.val ≠ 0 := fun hz => hZero (by apply UScalar.eq_of_val_eq; exact hz)
      omega
    obtain ⟨b, hNat, hPlan⟩ := bind_ok_inv _ _ _ hPlan
    cases b with
    | false => exact False.elim (err_into_ne_ok_w hPlan)
    | true =>
      cases bump_hints with
      | none =>
        obtain ⟨sysId, rentMinU64, rest⟩ :=
          plan_native_withdrawal_body_spec pkNe pkEq program_id pool vault_account
            destination_account destination amount none rent plan hPlan
        exact ⟨sysId, rentMinU64, hPos, hNat, rest⟩
      | some hints =>
        by_cases hAuth : hints.vault_authority != 0#u8
        · simp only [if_pos hAuth] at hPlan; exact False.elim (err_into_ne_ok_w hPlan)
        · simp only [if_neg hAuth] at hPlan
          obtain ⟨sysId, rentMinU64, rest⟩ :=
            plan_native_withdrawal_body_spec pkNe pkEq program_id pool vault_account
              destination_account destination amount (some hints) rent plan hPlan
          exact ⟨sysId, rentMinU64, hPos, hNat, rest⟩

/-- Specification of the Native branch of `pair_forest.settle_terminal_withdrawal_v1`. -/
theorem settle_native_withdrawal_spec
    {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (runtime runtimeOut : R)
    (accounts : Slice solana_account_info.AccountInfo)
    (master_account : solana_account_info.AccountInfo)
    (token_start : Usize) (plan : vault.NativeWithdrawalTransferPlanV1)
    (hSettle : pair_forest.settle_terminal_withdrawal_v1 inst runtime accounts master_account
      token_start (some (.Native plan)) = .ok (.Ok (), runtimeOut)) :
    ∃ (vault_acc dest_acc : solana_account_info.AccountInfo),
      Slice.index_usize accounts token_start = .ok vault_acc ∧
      Slice.index_usize accounts (Std.Usize.wrapping_add token_start 1#usize) = .ok dest_acc ∧
      account_write.transfer_lamports_v1 vault_acc dest_acc plan.amount = .ok (.Ok ()) ∧
      runtimeOut = runtime := by
  unfold pair_forest.settle_terminal_withdrawal_v1 at hSettle
  obtain ⟨ai, hAi, hSettle⟩ := bind_ok_inv _ _ _ hSettle
  simp only [Aeneas.Std.lift, bind_ok] at hSettle
  obtain ⟨ai1, hAi1, hSettle⟩ := bind_ok_inv _ _ _ hSettle
  obtain ⟨r, hTr, hSettle⟩ := bind_ok_inv _ _ _ hSettle
  have hEq := Prod.mk.inj (ok_inj hSettle)
  rcases hEq with ⟨hR, hRt⟩
  subst hR; subst hRt
  exact ⟨ai, ai1, hAi, hAi1, hTr, rfl⟩

/-- Specification of the Native branch of `pair_forest.settle_terminal_fee_v1`. -/
theorem settle_native_fee_spec
    {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (runtime runtimeOut : R)
    (accounts : Slice solana_account_info.AccountInfo)
    (master_account : solana_account_info.AccountInfo)
    (token_start : Usize) (withdrawal : Bool) (plan : vault.NativeWithdrawalTransferPlanV1)
    (hSettle : pair_forest.settle_terminal_fee_v1 inst runtime accounts master_account
      token_start withdrawal (.Native plan) = .ok (.Ok (), runtimeOut)) :
    ∃ (vault_acc payout_acc : solana_account_info.AccountInfo),
      Slice.index_usize accounts token_start = .ok vault_acc ∧
      Slice.index_usize accounts
        (Std.Usize.wrapping_add token_start (if withdrawal then 2#usize else 1#usize)) = .ok payout_acc ∧
      account_write.transfer_lamports_v1 vault_acc payout_acc plan.amount = .ok (.Ok ()) ∧
      runtimeOut = runtime := by
  unfold pair_forest.settle_terminal_fee_v1 at hSettle
  obtain ⟨ai, hAi, hSettle⟩ := bind_ok_inv _ _ _ hSettle
  cases withdrawal with
  | true =>
    simp only [Aeneas.Std.lift, bind_ok] at hSettle
    obtain ⟨ai1, hAi1, hSettle⟩ := bind_ok_inv _ _ _ hSettle
    obtain ⟨r, hTr, hSettle⟩ := bind_ok_inv _ _ _ hSettle
    have hEq := Prod.mk.inj (ok_inj hSettle)
    rcases hEq with ⟨hR, hRt⟩
    subst hR; subst hRt
    exact ⟨ai, ai1, hAi, hAi1, hTr, rfl⟩
  | false =>
    simp only [Aeneas.Std.lift, bind_ok] at hSettle
    obtain ⟨ai1, hAi1, hSettle⟩ := bind_ok_inv _ _ _ hSettle
    obtain ⟨r, hTr, hSettle⟩ := bind_ok_inv _ _ _ hSettle
    have hEq := Prod.mk.inj (ok_inj hSettle)
    rcases hEq with ⟨hR, hRt⟩
    subst hR; subst hRt
    exact ⟨ai, ai1, hAi, hAi1, hTr, rfl⟩

/-- Specification of the Native+Native adjustment inside `pair_forest.plan_terminal_fee_after_withdrawal_v1`:
checks `vault_before - w.amount - fee.amount ≥ rent.minimum_balance(0)`. -/
theorem plan_terminal_fee_after_withdrawal_native_spec
    (program_id : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (master_account : solana_account_info.AccountInfo)
    (master : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1)
    (request : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
    (token_start : Usize)
    (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (wplan fplan : vault.NativeWithdrawalTransferPlanV1)
    (rent : solana_rent.Rent)
    (hPlan : pair_forest.plan_terminal_fee_after_withdrawal_v1
      program_id accounts master_account master request token_start hints true true true
      (some (.Native wplan)) rent = .ok (.Ok (some (.Native fplan)))) :
    ∃ (rawFee : vault.NativeWithdrawalTransferPlanV1) (rentMinU64 : U64),
      pair_forest.plan_terminal_fee_v1 program_id accounts master_account master request
        token_start hints true true rent = .ok (.Ok (.Native rawFee)) ∧
      solana_rent.Rent.minimum_balance rent 0#usize = .ok rentMinU64 ∧
      fplan.vault = rawFee.vault ∧
      fplan.destination = rawFee.destination ∧
      fplan.amount = rawFee.amount ∧
      fplan.destination_before = rawFee.destination_before ∧
      fplan.destination_after = rawFee.destination_after ∧
      fplan.vault_before.val + wplan.amount.val = rawFee.vault_before.val ∧
      fplan.vault_after.val + fplan.amount.val = fplan.vault_before.val ∧
      rentMinU64.val ≤ fplan.vault_after.val := by
  unfold pair_forest.plan_terminal_fee_after_withdrawal_v1 at hPlan
  simp only [ite_true] at hPlan
  obtain ⟨r, hFeePlan, hPlan⟩ := bind_ok_inv _ _ _ hPlan
  cases r with
  | Err err =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hPlan
    obtain ⟨pe, _, hErr⟩ := bind_ok_inv _ _ _ hPlan
    cases ok_inj hErr
  | Ok raw =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hPlan
    cases raw with
    | Spl _ =>
      have hEq := core.result.Result.Ok.inj (ok_inj hPlan)
      cases Option.some.inj hEq
    | Native rawFee =>
      simp only [Aeneas.Std.lift, bind_ok] at hPlan
      cases hSub1 : U64.checked_sub rawFee.vault_before wplan.amount with
      | none => simp only [hSub1] at hPlan; exact False.elim (err_into_ne_ok_w hPlan)
      | some vMid =>
        simp only [hSub1] at hPlan
        cases hSub2 : U64.checked_sub vMid rawFee.amount with
        | none => simp only [hSub2] at hPlan; exact False.elim (err_into_ne_ok_w hPlan)
        | some vFinal =>
          simp only [hSub2] at hPlan
          obtain ⟨rentMinU64, hRentMin, hPlan⟩ := bind_ok_inv _ _ _ hPlan
          by_cases hLt : vFinal < rentMinU64
          · simp only [if_pos hLt] at hPlan; exact False.elim (err_into_ne_ok_w hPlan)
          · simp only [if_neg hLt] at hPlan
            have hEq := Option.some.inj (core.result.Result.Ok.inj (ok_inj hPlan))
            cases hEq
            have hRentLe : rentMinU64.val ≤ vFinal.val := by
              change ¬ (vFinal.val < rentMinU64.val) at hLt
              omega
            exact ⟨rawFee, rentMinU64, hFeePlan, hRentMin, rfl, rfl, rfl, rfl, rfl,
              (u64_checked_sub_spec_val rawFee.vault_before wplan.amount vMid hSub1).1,
              (u64_checked_sub_spec_val vMid rawFee.amount vFinal hSub2).1, hRentLe⟩

/-- Layer-1 theorem for a native-SOL withdrawal (no fee) against the NEW Pool emission
and the named Pool-function boundary row `transferLamportsPoolFnV2`. -/
theorem native_withdraw_layer1
    {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (pkNe : PubkeyNeContract) (pkEq : PubkeyEqContract)
    (program_id pool : solana_pubkey.Pubkey)
    (identity : aspis_statement.pool_v1.format.PoolIdentityV1)
    (accounts : Slice solana_account_info.AccountInfo)
    (master_account vault_account dest_account : solana_account_info.AccountInfo)
    (token_start : Usize) (destination : solana_pubkey.Pubkey)
    (amount : U32) (bump_hints : Option vault.VaultBumpHintsV1) (rent : solana_rent.Rent)
    (runtime runtimeOut : R)
    (plan : vault.NativeWithdrawalTransferPlanV1)
    (post : TransferLamportsPostState) (before : NativePhysicalState) (rentMin : Nat)
    (hRow : AspisContracts.AccountWriteBoundary.transferLamportsPoolFnV2 post)
    (hRentEq : ∃ rU64 : U64, solana_rent.Rent.minimum_balance rent 0#usize = .ok rU64 ∧ rentMin ≤ rU64.val)
    (hVaultIdx : Slice.index_usize accounts token_start = .ok vault_account)
    (hDestIdx : Slice.index_usize accounts (Std.Usize.wrapping_add token_start 1#usize) = .ok dest_account)
    (hPlan : vault.plan_native_withdrawal_transfer_from_identity_v1
      program_id pool identity vault_account dest_account destination amount bump_hints rent = .ok (.Ok plan))
    (hSettle : pair_forest.settle_terminal_withdrawal_v1 inst runtime accounts master_account
      token_start (some (.Native plan)) = .ok (.Ok (), runtimeOut))
    (hBeforeVault : (before vault_account.key).copied_lamports = plan.vault_before)
    (hBeforeDest : (before dest_account.key).copied_lamports = plan.destination_before) :
    let after := post vault_account dest_account plan.amount before
    0 < amount.val ∧
    plan.amount.val = amount.val * NATIVE_SOL_UNIT ∧
    vault_account.key ≠ dest_account.key ∧
    (after vault_account.key).copied_lamports.val + amount.val * NATIVE_SOL_UNIT =
      (before vault_account.key).copied_lamports.val ∧
    (after dest_account.key).copied_lamports.val =
      (before dest_account.key).copied_lamports.val + amount.val * NATIVE_SOL_UNIT ∧
    (after vault_account.key).copied_owner = (before vault_account.key).copied_owner ∧
    (after vault_account.key).copied_data = (before vault_account.key).copied_data ∧
    (∀ k, k ≠ vault_account.key → k ≠ dest_account.key → after k = before k) ∧
    rentMin ≤ (after vault_account.key).copied_lamports.val ∧
    (∀ (outstanding : Nat),
      amount.val ≤ outstanding →
      NativeVaultSolvency program_id rentMin outstanding (before vault_account.key) →
      NativeVaultSolvency program_id rentMin (outstanding - amount.val) (after vault_account.key)) := by
  obtain ⟨sysId, rentMinU64, hPos, hNat, hAddr, hVOwn, hVExec, hVSig, hVWr, hVEmpty,
    hDestKey, hNeq, hSysId, hDOwn, hDEmpty, hDWr, hDExec, hRentMin, hRentLe,
    hVBefore, hDBefore, hPVlt, hPDest, hAmt, hSubV, hAddV, hAddLt⟩ :=
    plan_native_withdrawal_spec pkNe pkEq program_id pool identity vault_account dest_account
      destination amount bump_hints rent plan hPlan
  obtain ⟨va', da', hVIdx', hDIdx', hTr, _⟩ :=
    settle_native_withdrawal_spec inst runtime runtimeOut accounts master_account token_start plan hSettle
  have hVaEq : va' = vault_account := ok_inj (hVIdx'.symm.trans hVaultIdx)
  have hDaEq : da' = dest_account := ok_inj (hDIdx'.symm.trans hDestIdx)
  rw [hVaEq, hDaEq] at hTr
  obtain ⟨rU64, hr, hle⟩ := hRentEq
  have hREq := ok_inj (hRentMin.symm.trans hr)
  subst hREq
  have hSubLe : plan.amount.val ≤ (before vault_account.key).copied_lamports.val := by
    rw [hBeforeVault]; omega
  have hDestAddLt : (before dest_account.key).copied_lamports.val + plan.amount.val < 2 ^ 64 := by
    rw [hBeforeDest]; exact hAddLt
  have hEff := hRow vault_account dest_account plan.amount before hNeq hSubLe hDestAddLt hTr
  rcases hEff with ⟨hDeb, hCred, hOwnPres, hDataPres, _, _, hFrame⟩
  have hRentAfter : rentMin ≤ (post vault_account dest_account plan.amount before vault_account.key).copied_lamports.val := by
    rw [hBeforeVault] at hDeb; omega
  refine ⟨hPos, hAmt, hNeq, ?_, ?_, hOwnPres, hDataPres, hFrame, hRentAfter, ?_⟩
  · rw [← hAmt]; exact hDeb
  · rw [← hAmt]; exact hCred
  · intro outstanding hLeOut hInv
    have hShapeAfter : NativeVaultShape program_id (post vault_account dest_account plan.amount before vault_account.key) :=
      ⟨hOwnPres.trans hInv.1.1, by rw [hDataPres]; exact hInv.1.2⟩
    exact native_vault_withdraw_solvent program_id rentMin outstanding amount.val
      (before vault_account.key) (post vault_account dest_account plan.amount before vault_account.key)
      hInv hShapeAfter hLeOut (by rw [← hAmt]; exact hDeb)

/-- Layer-1 theorem for a native-SOL private-transfer fee payout (`withdrawal = false`)
against the NEW Pool emission and `transferLamportsPoolFnV2`. -/
theorem native_transfer_fee_layer1
    {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (pkNe : PubkeyNeContract) (pkEq : PubkeyEqContract)
    (program_id pool : solana_pubkey.Pubkey)
    (identity : aspis_statement.pool_v1.format.PoolIdentityV1)
    (accounts : Slice solana_account_info.AccountInfo)
    (master_account vault_account payout_account : solana_account_info.AccountInfo)
    (token_start : Usize) (payout : solana_pubkey.Pubkey)
    (feeAmount : U32) (bump_hints : Option vault.VaultBumpHintsV1) (rent : solana_rent.Rent)
    (runtime runtimeOut : R)
    (fplan : vault.NativeWithdrawalTransferPlanV1)
    (post : TransferLamportsPostState) (before : NativePhysicalState) (rentMin : Nat)
    (hRow : AspisContracts.AccountWriteBoundary.transferLamportsPoolFnV2 post)
    (hRentEq : ∃ rU64 : U64, solana_rent.Rent.minimum_balance rent 0#usize = .ok rU64 ∧ rentMin ≤ rU64.val)
    (hVaultIdx : Slice.index_usize accounts token_start = .ok vault_account)
    (hPayoutIdx : Slice.index_usize accounts (Std.Usize.wrapping_add token_start 1#usize) = .ok payout_account)
    (hPlan : vault.plan_native_withdrawal_transfer_from_identity_v1
      program_id pool identity vault_account payout_account payout feeAmount bump_hints rent = .ok (.Ok fplan))
    (hSettle : pair_forest.settle_terminal_fee_v1 inst runtime accounts master_account
      token_start false (.Native fplan) = .ok (.Ok (), runtimeOut))
    (hBeforeVault : (before vault_account.key).copied_lamports = fplan.vault_before)
    (hBeforePayout : (before payout_account.key).copied_lamports = fplan.destination_before) :
    let after := post vault_account payout_account fplan.amount before
    0 < feeAmount.val ∧
    fplan.amount.val = feeAmount.val * NATIVE_SOL_UNIT ∧
    vault_account.key ≠ payout_account.key ∧
    (after vault_account.key).copied_lamports.val + feeAmount.val * NATIVE_SOL_UNIT =
      (before vault_account.key).copied_lamports.val ∧
    (after payout_account.key).copied_lamports.val =
      (before payout_account.key).copied_lamports.val + feeAmount.val * NATIVE_SOL_UNIT ∧
    (after vault_account.key).copied_owner = (before vault_account.key).copied_owner ∧
    (after vault_account.key).copied_data = (before vault_account.key).copied_data ∧
    rentMin ≤ (after vault_account.key).copied_lamports.val ∧
    (∀ (outstanding : Nat),
      feeAmount.val ≤ outstanding →
      NativeVaultSolvency program_id rentMin outstanding (before vault_account.key) →
      NativeVaultSolvency program_id rentMin (outstanding - feeAmount.val) (after vault_account.key)) := by
  obtain ⟨_, rentMinU64, hPos, _, _, _, _, _, _, _, _, hNeq, _, _, _, _, _, hRentMin, hRentLe,
    _, _, _, _, hAmt, hSubV, _, hAddLt⟩ :=
    plan_native_withdrawal_spec pkNe pkEq program_id pool identity vault_account payout_account
      payout feeAmount bump_hints rent fplan hPlan
  obtain ⟨va', pa', hVIdx', hPIdx', hTr, _⟩ :=
    settle_native_fee_spec inst runtime runtimeOut accounts master_account token_start false fplan hSettle
  have hVaEq : va' = vault_account := ok_inj (hVIdx'.symm.trans hVaultIdx)
  have hPaEq : pa' = payout_account := ok_inj (hPIdx'.symm.trans hPayoutIdx)
  rw [hVaEq, hPaEq] at hTr
  obtain ⟨rU64, hr, hle⟩ := hRentEq
  have hREq := ok_inj (hRentMin.symm.trans hr)
  subst hREq
  have hSubLe : fplan.amount.val ≤ (before vault_account.key).copied_lamports.val := by
    rw [hBeforeVault]; omega
  have hAddLt' : (before payout_account.key).copied_lamports.val + fplan.amount.val < 2 ^ 64 := by
    rw [hBeforePayout]; exact hAddLt
  have hEff := hRow vault_account payout_account fplan.amount before hNeq hSubLe hAddLt' hTr
  rcases hEff with ⟨hDeb, hCred, hOwnPres, hDataPres, _, _, _⟩
  have hRentAfter : rentMin ≤ (post vault_account payout_account fplan.amount before vault_account.key).copied_lamports.val := by
    rw [hBeforeVault] at hDeb; omega
  refine ⟨hPos, hAmt, hNeq, by rw [← hAmt]; exact hDeb, by rw [← hAmt]; exact hCred,
    hOwnPres, hDataPres, hRentAfter, ?_⟩
  intro outstanding hLeOut hInv
  have hShapeAfter : NativeVaultShape program_id (post vault_account payout_account fplan.amount before vault_account.key) :=
    ⟨hOwnPres.trans hInv.1.1, by rw [hDataPres]; exact hInv.1.2⟩
  exact native_vault_withdraw_solvent program_id rentMin outstanding feeAmount.val
    (before vault_account.key) (post vault_account payout_account fplan.amount before vault_account.key)
    hInv hShapeAfter hLeOut (by rw [← hAmt]; exact hDeb)

/-- Layer-1 theorem for a native-SOL withdrawal + native-SOL fee payout (`withdrawal = true`)
against the NEW Pool emission (`plan_terminal_fee_after_withdrawal_v1`,
`settle_terminal_withdrawal_v1`, `settle_terminal_fee_v1`) and `transferLamportsPoolFnV2`. -/
theorem native_withdraw_fee_layer1
    {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (pkNe : PubkeyNeContract) (pkEq : PubkeyEqContract)
    (program_id pool : solana_pubkey.Pubkey)
    (identity : aspis_statement.pool_v1.format.PoolIdentityV1)
    (accounts : Slice solana_account_info.AccountInfo)
    (master_account vault_account dest_account payout_account : solana_account_info.AccountInfo)
    (master : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1)
    (request : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
    (token_start : Usize)
    (destination payout : solana_pubkey.Pubkey)
    (wAmount fAmount : U32)
    (bump_hints : Option vault.VaultBumpHintsV1)
    (thints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (rent : solana_rent.Rent)
    (runtime runtimeMid runtimeOut : R)
    (wplan rawFee fplan : vault.NativeWithdrawalTransferPlanV1)
    (post : TransferLamportsPostState) (before : NativePhysicalState) (rentMin : Nat)
    (hRow : AspisContracts.AccountWriteBoundary.transferLamportsPoolFnV2 post)
    (hRentEq : ∃ rU64 : U64, solana_rent.Rent.minimum_balance rent 0#usize = .ok rU64 ∧ rentMin ≤ rU64.val)
    (hVaultIdx : Slice.index_usize accounts token_start = .ok vault_account)
    (hDestIdx : Slice.index_usize accounts (Std.Usize.wrapping_add token_start 1#usize) = .ok dest_account)
    (hPayoutIdx : Slice.index_usize accounts (Std.Usize.wrapping_add token_start 2#usize) = .ok payout_account)
    (hWPlan : vault.plan_native_withdrawal_transfer_from_identity_v1
      program_id pool identity vault_account dest_account destination wAmount bump_hints rent = .ok (.Ok wplan))
    (hRawFeePlan : vault.plan_native_withdrawal_transfer_from_identity_v1
      program_id pool identity vault_account payout_account payout fAmount bump_hints rent = .ok (.Ok rawFee))
    (hFeeAdj : pair_forest.plan_terminal_fee_after_withdrawal_v1
      program_id accounts master_account master request token_start thints true true true
      (some (.Native wplan)) rent = .ok (.Ok (some (.Native fplan))))
    (hRawFeeLink : pair_forest.plan_terminal_fee_v1 program_id accounts master_account master request
      token_start thints true true rent = .ok (.Ok (.Native rawFee)))
    (hSettleW : pair_forest.settle_terminal_withdrawal_v1 inst runtime accounts master_account
      token_start (some (.Native wplan)) = .ok (.Ok (), runtimeMid))
    (hSettleF : pair_forest.settle_terminal_fee_v1 inst runtimeMid accounts master_account
      token_start true (.Native fplan) = .ok (.Ok (), runtimeOut))
    (hBeforeVault : (before vault_account.key).copied_lamports = wplan.vault_before)
    (hBeforeDest : (before dest_account.key).copied_lamports = wplan.destination_before)
    (hBeforePayout : (before payout_account.key).copied_lamports = rawFee.destination_before)
    (hPayoutNoOverflow : dest_account.key = payout_account.key →
      (before payout_account.key).copied_lamports.val + wplan.amount.val + fplan.amount.val < 2 ^ 64) :
    let mid := post vault_account dest_account wplan.amount before
    let after := post vault_account payout_account fplan.amount mid
    0 < wAmount.val ∧ 0 < fAmount.val ∧
    wplan.amount.val = wAmount.val * NATIVE_SOL_UNIT ∧
    fplan.amount.val = fAmount.val * NATIVE_SOL_UNIT ∧
    (after vault_account.key).copied_lamports.val + (wAmount.val + fAmount.val) * NATIVE_SOL_UNIT =
      (before vault_account.key).copied_lamports.val ∧
    (after vault_account.key).copied_owner = (before vault_account.key).copied_owner ∧
    (after vault_account.key).copied_data = (before vault_account.key).copied_data ∧
    rentMin ≤ (after vault_account.key).copied_lamports.val ∧
    (∀ (outstanding : Nat),
      wAmount.val + fAmount.val ≤ outstanding →
      NativeVaultSolvency program_id rentMin outstanding (before vault_account.key) →
      NativeVaultSolvency program_id rentMin (outstanding - (wAmount.val + fAmount.val)) (after vault_account.key)) := by
  obtain ⟨_, rU64W, hWPos, _, _, _, _, _, _, _, _, hWNeq, _, _, _, _, _, hRentMinW, _hWRentLe,
    hWVBefore, _, _, _, hWAmt, hWSubV, _, hWAddLt⟩ :=
    plan_native_withdrawal_spec pkNe pkEq program_id pool identity vault_account dest_account
      destination wAmount bump_hints rent wplan hWPlan
  obtain ⟨_, _, hFPos, _, _, _, _, _, _, _, _, hFNeq, _, _, _, _, _, _, _,
    hFVBefore, _, _, _, hFAmtRaw, _, _, hFAddLt⟩ :=
    plan_native_withdrawal_spec pkNe pkEq program_id pool identity vault_account payout_account
      payout fAmount bump_hints rent rawFee hRawFeePlan
  obtain ⟨rawFee', rU64F, hFeePlan', hRentMinF, _, _, hFAmtEq, _, _, hAdj1, hAdj2, hFRentLe⟩ :=
    plan_terminal_fee_after_withdrawal_native_spec program_id accounts master_account master request
      token_start thints wplan fplan rent hFeeAdj
  have hRawEq : rawFee' = rawFee := by
    have h1 := core.result.Result.Ok.inj (ok_inj (hFeePlan'.symm.trans hRawFeeLink))
    cases h1; rfl
  rw [hRawEq] at hFAmtEq hAdj1
  have hSameBefore : rawFee.vault_before = wplan.vault_before := ok_inj (hFVBefore.symm.trans hWVBefore)
  obtain ⟨va1, da1, hVIdx1, hDIdx1, hTr1, _⟩ :=
    settle_native_withdrawal_spec inst runtime runtimeMid accounts master_account token_start wplan hSettleW
  have hVa1 : va1 = vault_account := ok_inj (hVIdx1.symm.trans hVaultIdx)
  have hDa1 : da1 = dest_account := ok_inj (hDIdx1.symm.trans hDestIdx)
  rw [hVa1, hDa1] at hTr1
  obtain ⟨va2, pa2, hVIdx2, hPIdx2, hTr2, _⟩ :=
    settle_native_fee_spec inst runtimeMid runtimeOut accounts master_account token_start true fplan hSettleF
  have hVa2 : va2 = vault_account := ok_inj (hVIdx2.symm.trans hVaultIdx)
  have hPa2 : pa2 = payout_account := ok_inj (hPIdx2.symm.trans hPayoutIdx)
  rw [hVa2, hPa2] at hTr2
  obtain ⟨rU64, hr, hle⟩ := hRentEq
  have hRW : rU64W = rU64 := ok_inj (hRentMinW.symm.trans hr)
  have hRF : rU64F = rU64 := ok_inj (hRentMinF.symm.trans hr)
  subst hRW; subst hRF
  -- Step 1: withdrawal transfer (before -> mid)
  have hSubLe1 : wplan.amount.val ≤ (before vault_account.key).copied_lamports.val := by
    rw [hBeforeVault]; omega
  have hAddLt1 : (before dest_account.key).copied_lamports.val + wplan.amount.val < 2 ^ 64 := by
    rw [hBeforeDest]; exact hWAddLt
  have hEff1 := hRow vault_account dest_account wplan.amount before hWNeq hSubLe1 hAddLt1 hTr1
  rcases hEff1 with ⟨hDeb1, hCred1, hOwn1, hData1, _, _, hFrame1⟩
  -- Step 2: fee transfer (mid -> after)
  let mid := post vault_account dest_account wplan.amount before
  have hMidVault : (mid vault_account.key).copied_lamports.val = fplan.vault_before.val := by
    change (post vault_account dest_account wplan.amount before vault_account.key).copied_lamports.val = _
    rw [hSameBefore] at hAdj1
    rw [hBeforeVault] at hDeb1
    omega
  have hSubLe2 : fplan.amount.val ≤ (mid vault_account.key).copied_lamports.val := by
    rw [hMidVault]; omega
  have hAddLt2 : (mid payout_account.key).copied_lamports.val + fplan.amount.val < 2 ^ 64 := by
    by_cases hDP : dest_account.key = payout_account.key
    · have hMidP : (mid payout_account.key).copied_lamports.val =
          (before payout_account.key).copied_lamports.val + wplan.amount.val := by
        rw [← hDP]; exact hCred1
      rw [hMidP]
      exact hPayoutNoOverflow hDP
    · have hMidP : mid payout_account.key = before payout_account.key :=
        hFrame1 payout_account.key (Ne.symm hFNeq) (Ne.symm hDP)
      rw [hMidP, hBeforePayout, hFAmtEq]
      exact hFAddLt
  have hEff2 := hRow vault_account payout_account fplan.amount mid hFNeq hSubLe2 hAddLt2 hTr2
  rcases hEff2 with ⟨hDeb2, _, hOwn2, hData2, _, _, _⟩
  have hFAmt : fplan.amount.val = fAmount.val * NATIVE_SOL_UNIT := by
    rw [hFAmtEq]; exact hFAmtRaw
  have hTotalDeb :
      (post vault_account payout_account fplan.amount mid vault_account.key).copied_lamports.val +
        (wAmount.val + fAmount.val) * NATIVE_SOL_UNIT =
      (before vault_account.key).copied_lamports.val := by
    have hD2 : (post vault_account payout_account fplan.amount mid vault_account.key).copied_lamports.val +
        fplan.amount.val = (post vault_account dest_account wplan.amount before vault_account.key).copied_lamports.val :=
      hDeb2
    rw [Nat.add_mul, ← hWAmt, ← hFAmt]
    omega
  have hRentAfter : rentMin ≤ (post vault_account payout_account fplan.amount mid vault_account.key).copied_lamports.val := by
    have hD2 : (post vault_account payout_account fplan.amount mid vault_account.key).copied_lamports.val +
        fplan.amount.val = (mid vault_account.key).copied_lamports.val := hDeb2
    omega
  refine ⟨hWPos, hFPos, hWAmt, hFAmt, hTotalDeb, hOwn2.trans hOwn1, hData2.trans hData1, hRentAfter, ?_⟩
  intro outstanding hLeOut hInv
  have hShapeAfter : NativeVaultShape program_id
      (post vault_account payout_account fplan.amount mid vault_account.key) :=
    ⟨(hOwn2.trans hOwn1).trans hInv.1.1, by rw [hData2, hData1]; exact hInv.1.2⟩
  exact native_vault_withdraw_fee_solvent program_id rentMin outstanding wAmount.val fAmount.val
    (before vault_account.key) (post vault_account payout_account fplan.amount mid vault_account.key)
    hInv hShapeAfter hLeOut hTotalDeb

#print axioms plan_native_withdrawal_spec
#print axioms settle_native_withdrawal_spec
#print axioms settle_native_fee_spec
#print axioms plan_terminal_fee_after_withdrawal_native_spec
#print axioms native_withdraw_layer1
#print axioms native_transfer_fee_layer1
#print axioms native_withdraw_fee_layer1
end AspisRefine.NativeSol
