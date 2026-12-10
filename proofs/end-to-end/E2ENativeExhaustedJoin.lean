import E2ENativeCounterexample
import E2ENativeDispatchExhaustiveness
import E2ENativeDebitsJoin

/-!
# E2ENativeExhaustedJoin — Runtime-Hypotheses Exhaustiveness & Unaided Native SOL Join Corollary

Replaces the `NativeObservedTxClass` / `OracleNativeTxClass` class-membership hypothesis of
`AspisE2E.NativeJoin.native_debits_backed_unaided` (`E2ENativeDebitsJoin.lean:1145`) with:
1. Our proved Pool-code dispatch exhaustiveness theorem
   `AspisE2E.Exhaustiveness.process_instruction_native_vault_exhaustive`
   (`E2ENativeDispatchExhaustiveness.lean`), over `AspisX2.processor.process_instruction`; AND
2. Separate, named Solana runtime hypotheses (R1–R5, never mentioning any transaction class,
   `(dep, wit)`, or solvency, and NEVER relying on `RuntimeFaithful31`, which is false on native SOL).

Also documents and resolves **Finding 1 (1a & 1b)** (`docs/end-to-end/E2E-EXH.md`):
- **Finding 1a (Whole-State `hAfter`)**: `NativeObservedTxClass.{nativeWithdraw, nativeTransferFee,
  nativeWithdrawFee}` (`AspisNativePhysicalSeq.lean:138,176,217-218`) assert whole-state equality
  `t.1.after = post ... t.1.before`, which fails on real `ASQ8` transactions that also write
  `lane`, `root_history_page`, `nullifier_marker`, and debit `payer`.
- **Finding 1b (Empty-Theorem `∀ layout` Bug)**: `hAfter` universally quantifies over EVERY
  `layout : PairForestSpendLayoutV1` without constraining `layout` to come from
  `plan_pair_forest_spend_layout_v1`, making `NativeObservedTxClass.{nativeWithdraw,
  nativeTransferFee, nativeWithdrawFee}` (and `OracleNativeTxClass`) PROVABLY UNSATISFIABLE on
  every `accounts` slice with `≥ 3` entries and `accounts[0].key ≠ accounts[1].key` (i.e. every
  real `ASQ8` call). We prove this refutation formally in `nativeObserved_withdraw_hAfter_unsatisfiable`.
- **Repair**: `VaultProjectedNativeTxClass` and `VaultProjectedOracleNativeTxClass` pin `layout`,
  `wplan`, and `fplan` to the actual forward run's outputs of `plan_pair_forest_spend_layout_v1`,
  `plan_terminal_withdrawal_v1`, and `plan_terminal_fee_after_withdrawal_v1`, and require ONLY the
  vault-key projection `t.1.after vaultKey = post ... t.1.before vaultKey`.

Main theorems proved:
1. `nativeObserved_withdraw_hAfter_unsatisfiable`: formal refutation of Finding 1b.
2. `vault_projected_layer2_all_kinds_additive` & `vault_projected_sequence_solvency_additive`:
   deterministic physical Native SOL vault conservation directly from upstream Layer-1 theorems.
3. `pool_call_exhaustiveness_vault_projected` & `pool_call_vault_changed_is_active`:
   `processor.process_instruction = .ok (.Ok ())` + runtime vault effect R4 ⟹
   `VaultProjectedNativeTxClass`, and if the vault changes, forces one of the 4 active Pool classes.
4. `tx_exhaustiveness_vault_projected` & `tx_exhaustiveness_oracle_projected`:
   every `t : ObservedTransaction13` obeying R1–R4 (resp. R1–R5) falls in `VaultProjectedNativeTxClass`
   (resp. `VaultProjectedOracleNativeTxClass`).
5. `native_debits_backed_unaided_exhausted` (absorbed bound `((Q : ℚ) + (k : ℚ)) / 2^100`) and
   `native_debits_backed_unaided_exhausted_with_kappa` (unabsorbed bound with `kappa (Q + k * 1111)`):
   the **AFTER** corollaries of `native_debits_backed_unaided`, with NO class-membership hypothesis
   and NO whole-state / unconstrained-`layout` falsehood.

**Explicit scope limits (preserved from `native_debits_backed_unaided`)**:
- Unaided adversary only (no honest-prover oracle and no honest users' proofs; redirect is F2).
- Single-Pool-vault-step transaction scope (Finding 2: multi-instruction transactions with ≥ 2
  vault-touching top-level instructions are out of scope of transaction-level 1-delta classes).
- Does NOT conclude "funds are safe", "no theft", or "no double spend" (M-F1-5 nullifier uniqueness
  and M-F1-6 anchor-root authenticity are owned by other jobs).

Zero `sorry`, zero `native_decide`, zero new axioms, zero edits outside `proofs/end-to-end/`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace AspisE2E.Exhaustiveness

open Aeneas Aeneas.Std Result AspisX2
open AspisRefine AspisRefine.Stage2 AspisRefine.Semantic AspisRefine.Payment
open AspisRefine.Pool AspisRefine.NativeSol AspisRefine.Pool.VaultConfig.Sequence13
open AspisR1 OraclePortStoredExperimentC4 SpendRelation
open FS FS2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling AspisV8R19.CausalFirstHitUnionBound
open AspisRefine.Extension
open AspisBlitzRustCampW2 AspisBlitzRustConv AspisBlitzRustConvW2 AspisBlitzRustConvW5
open AspisBlitzRustEmb AspisBlitzRustFinal AspisBlitzRustAlloc AspisBlitzRustClean
open AspisE2E.Verifier AspisE2E.Custody AspisE2E.NativeJoin

attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean R0C.V3.hitsChain3 GenericNoHit.hitFrom
  LiteralClassifier.bad AspisAcceptance.bad AspisR33.exp AspisR33.transcriptR33

/-! ## 0. Machine-Checked Counterexample for Finding 1b

See `E2ENativeCounterexample.lean` for `nativeObserved_withdraw_hAfter_unsatisfiable` and
`nativeObserved_withdrawFee_hAfter_unsatisfiable`. -/

/-! ## 1. Repaired Vault-Projected Native Transaction Classes (Resolving Findings 1a & 1b) -/

/-- Exact forward-run execution trace of `pair_forest.process_pair_forest_deposit_with_runtime_v1`
(`AspisX2/Funs.lean:21757-21816`) through `inst.invoke_copy_two_v1` on
`(program_id, accounts, instruction_data, rent, runtime)`.
Every value (`inputs`, `plan1`, `infos`, `source_after`, `vault_after`, `runtimeOut`) is uniquely
determined by `(program_id, accounts, instruction_data, rent, runtime)`. -/
def NativeDepositForwardRun
    {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program_id : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (instruction_data : Slice U8) (rent : solana_rent.Rent) (runtime : R)
    (inputs : pair_forest.DepositInputsV1)
    (plan1 : vault.NativeDepositTransferPlanV1)
    (infos : Array solana_account_info.AccountInfo 3#usize)
    (source_after vault_after : account_write.AccountCopyV1) (runtimeOut : R) : Prop :=
  ∃ (laneAcc curPageAcc : solana_account_info.AccountInfo)
    (mode : pair_forest.PairForestDepositPageModeV1) (token_start expected_accounts : Usize)
    (plan0 : vault.NativeDepositTransferPlanV1)
    (wIdx : Usize) (createdLen : Option Usize) (updLam : Option U64) (runtime1 : R)
    (native_accounts : Slice solana_account_info.AccountInfo),
    pair_forest.load_deposit_inputs_v1 program_id accounts instruction_data = .ok (.Ok inputs) ∧
    Slice.index_usize accounts pair_forest.FOREST_DEPOSIT_LANE_ACCOUNT_INDEX = .ok laneAcc ∧
    Slice.index_usize accounts pair_forest.FOREST_DEPOSIT_CURRENT_PAGE_ACCOUNT_INDEX = .ok curPageAcc ∧
    vault.is_native_sol_identity_v1 inputs.master.identity = .ok true ∧
    pair_forest.select_deposit_page_mode_v1 program_id accounts laneAcc curPageAcc
      inputs.lane inputs.append.root_sequence true = .ok (.Ok (mode, token_start, expected_accounts)) ∧
    pair_forest.plan_deposit_transfer_v1 program_id accounts inputs
      token_start expected_accounts true rent = .ok (.Ok (.Native plan0)) ∧
    pair_forest.prepare_deposit_writable_page_v1 inst program_id accounts laneAcc curPageAcc
      mode true token_start rent runtime = .ok (.Ok (wIdx, createdLen, updLam), runtime1) ∧
    pair_forest.adjust_deposit_transfer_plan_v1 (.Native plan0) updLam = .ok (.Ok (.Native plan1)) ∧
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice solana_account_info.AccountInfo)
      accounts { start := token_start, «end» := Std.Usize.wrapping_add token_start 3#usize } =
      .ok native_accounts ∧
    (∃ s, vault.exact_native_deposit_transfer_account_infos_v1 native_accounts = .ok (.Ok infos, s)) ∧
    inst.invoke_copy_two_v1 runtime1 plan1.instruction (Array.to_slice infos) 0#usize 1#usize =
      .ok (.Ok (source_after, vault_after), runtimeOut)

/-- Determinism of `NativeDepositForwardRun`: on a given `(program_id, accounts, instruction_data,
rent, runtime)`, at most one `(inputs, plan1, infos, source_after, vault_after, runtimeOut)` matches
the forward run. -/
theorem deposit_forward_run_unique
    {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program_id : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (instruction_data : Slice U8) (rent : solana_rent.Rent) (runtime : R)
    {inputs1 inputs2 : pair_forest.DepositInputsV1}
    {plan1 plan2 : vault.NativeDepositTransferPlanV1}
    {infos1 infos2 : Array solana_account_info.AccountInfo 3#usize}
    {sa1 sa2 va1 va2 : account_write.AccountCopyV1} {rt1 rt2 : R}
    (h1 : NativeDepositForwardRun inst program_id accounts instruction_data rent runtime
      inputs1 plan1 infos1 sa1 va1 rt1)
    (h2 : NativeDepositForwardRun inst program_id accounts instruction_data rent runtime
      inputs2 plan2 infos2 sa2 va2 rt2) :
    inputs1 = inputs2 ∧ plan1 = plan2 ∧ infos1 = infos2 ∧
    sa1 = sa2 ∧ va1 = va2 ∧ rt1 = rt2 := by
  obtain ⟨l1, c1, m1, ts1, ex1, p01, w1, cl1, u1, r1, na1,
    hLoad1, hL1, hC1, _, hSel1, hP01, hPrep1, hAdj1, hNa1, ⟨s1, hInf1⟩, hInv1⟩ := h1
  obtain ⟨l2, c2, m2, ts2, ex2, p02, w2, cl2, u2, r2, na2,
    hLoad2, hL2, hC2, _, hSel2, hP02, hPrep2, hAdj2, hNa2, ⟨s2, hInf2⟩, hInv2⟩ := h2
  have hI : inputs1 = inputs2 := core.result.Result.Ok.inj (ok_inj (hLoad1.symm.trans hLoad2))
  subst hI
  have hL : l1 = l2 := ok_inj (hL1.symm.trans hL2); subst hL
  have hC : c1 = c2 := ok_inj (hC1.symm.trans hC2); subst hC
  have hSel := core.result.Result.Ok.inj (ok_inj (hSel1.symm.trans hSel2))
  rcases Prod.mk.inj hSel with ⟨rfl, hSel'⟩
  rcases Prod.mk.inj hSel' with ⟨rfl, rfl⟩
  have hP0 := pair_forest.DepositTransferPlanV1.Native.inj
    (core.result.Result.Ok.inj (ok_inj (hP01.symm.trans hP02)))
  subst hP0
  rcases Prod.mk.inj (ok_inj (hPrep1.symm.trans hPrep2)) with ⟨hPrOk, rfl⟩
  rcases Prod.mk.inj (core.result.Result.Ok.inj hPrOk) with ⟨rfl, hPr'⟩
  rcases Prod.mk.inj hPr' with ⟨rfl, rfl⟩
  have hP1 := pair_forest.DepositTransferPlanV1.Native.inj
    (core.result.Result.Ok.inj (ok_inj (hAdj1.symm.trans hAdj2)))
  subst hP1
  have hNa : na1 = na2 := ok_inj (hNa1.symm.trans hNa2); subst hNa
  have hInf := core.result.Result.Ok.inj (congrArg Prod.fst (ok_inj (hInf1.symm.trans hInf2)))
  subst hInf
  rcases Prod.mk.inj (ok_inj (hInv1.symm.trans hInv2)) with ⟨hInvOk, rfl⟩
  rcases Prod.mk.inj (core.result.Result.Ok.inj hInvOk) with ⟨rfl, rfl⟩
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Layer-1 extraction of the exact `NativeDepositForwardRun` and post-state lamport/shape bounds
directly from `pair_forest.process_pair_forest_deposit_with_runtime_v1`. -/
theorem deposit_entrypoint_forward_run_layer1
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
      (infos : Array solana_account_info.AccountInfo 3#usize)
      (source_after vault_after : account_write.AccountCopyV1)
      (bump : U8),
      NativeDepositForwardRun inst program_id accounts instruction_data rent runtime
        inputs plan1 infos source_after vault_after runtimeOut ∧
      Slice.index_usize accounts pair_forest.FOREST_DEPOSIT_MASTER_ACCOUNT_INDEX = .ok master ∧
      vault.pool_v1_native_vault_address program_id master.key = .ok (plan1.vault, bump) ∧
      vault_after.copied_lamports.val = plan1.vault_before.val + inputs.amount.val * NATIVE_SOL_UNIT ∧
      NativeVaultShape program_id vault_after := by
  unfold pair_forest.process_pair_forest_deposit_with_runtime_v1 at hEntry
  obtain ⟨rLoad, hLoad, hEntry⟩ := NativeSol.bind_ok_inv _ _ _ hEntry
  cases rLoad with
  | Err _ => cases (Prod.mk.inj (ok_inj hEntry)).1
  | Ok inputs =>
    obtain ⟨ai, hAi, hEntry⟩ := NativeSol.bind_ok_inv _ _ _ hEntry
    obtain ⟨ai1, hAi1, hEntry⟩ := NativeSol.bind_ok_inv _ _ _ hEntry
    obtain ⟨is_native, hNat, hEntry⟩ := NativeSol.bind_ok_inv _ _ _ hEntry
    have hNatTrue : is_native = true := ok_inj (hNat.symm.trans (hNative inputs hLoad))
    subst hNatTrue
    obtain ⟨rSel, hSel, hEntry⟩ := NativeSol.bind_ok_inv _ _ _ hEntry
    cases rSel with
    | Err _ => cases (Prod.mk.inj (ok_inj hEntry)).1
    | Ok selected =>
      rcases selected with ⟨mode, token_start, expected_accounts⟩
      obtain ⟨rPlan, hPlanAll, hEntry⟩ := NativeSol.bind_ok_inv _ _ _ hEntry
      cases rPlan with
      | Err _ => cases (Prod.mk.inj (ok_inj hEntry)).1
      | Ok plan0 =>
        obtain ⟨master, native_accounts, p0, rfl, hMaster, hSlice, hPlan0⟩ :=
          plan_deposit_transfer_native_spec program_id accounts inputs token_start expected_accounts rent plan0 hPlanAll
        obtain ⟨⟨rPrep, runtime1⟩, hPrep, hEntry⟩ := NativeSol.bind_ok_inv _ _ _ hEntry
        cases rPrep with
        | Err _ => cases (Prod.mk.inj (ok_inj hEntry)).1
        | Ok prepared =>
          rcases prepared with ⟨wIdx, createdLen, updLam⟩
          obtain ⟨rAdj, hAdj, hEntry⟩ := NativeSol.bind_ok_inv _ _ _ hEntry
          cases rAdj with
          | Err _ => cases (Prod.mk.inj (ok_inj hEntry)).1
          | Ok plan1 =>
            obtain ⟨⟨rSettle, runtime2⟩, hSettle, hEntry⟩ := NativeSol.bind_ok_inv _ _ _ hEntry
            cases rSettle with
            | Err _ => cases (Prod.mk.inj (ok_inj hEntry)).1
            | Ok u =>
              cases u
              obtain ⟨rWrite, _, hDone⟩ := NativeSol.bind_ok_inv _ _ _ hEntry
              rcases Prod.mk.inj (ok_inj hDone) with ⟨_, hRtEq⟩
              subst hRtEq
              obtain ⟨_, _, _, _, _, bump, _, _, _, _, _, _, _, _,
                _, _, _, _, hPda, _, _, _, _, _, _, _, _, _, _, hVlt,
                hAmt, hSub0, hAdd0, _⟩ :=
                plan_native_deposit_spec pkNe program_id master.key inputs.master.identity
                  native_accounts inputs.amount rent p0 hPlan0
              obtain ⟨p1, rfl, _, hVlt1, _, hVB1, hVA1, _, _⟩ :=
                adjust_native_deposit_spec p0 updLam plan1 hSub0 hAdj
              obtain ⟨natAccs', infos, source_after, vault_after, hSlice', hInfos, hInvoke, hDelta⟩ :=
                settle_native_deposit_spec inst program_id runtime1 runtime2 accounts token_start p1 hSettle
              have hNatEq : natAccs' = native_accounts := ok_inj (hSlice'.symm.trans hSlice)
              rw [hNatEq] at hDelta
              obtain ⟨_, hVLa, hShape⟩ :=
                validate_native_deposit_delta_spec pkNe vecEmpty program_id native_accounts p1
                  source_after vault_after hDelta
              refine ⟨inputs, master, p1, infos, source_after, vault_after, bump,
                ⟨ai, ai1, mode, token_start, expected_accounts, p0, wIdx, createdLen, updLam,
                 runtime1, natAccs', hLoad, hAi, hAi1, hNat, hSel, hPlanAll, hPrep, hAdj,
                 hSlice', hInfos, hInvoke⟩, hMaster, ?_, ?_, hShape⟩
              · rw [hVlt1, hVlt]; exact hPda
              · rw [hVLa, hVA1, hVB1, ← hAmt]; exact hAdd0

/-- Repaired vault-projected physical observed-transaction classification for Native SOL pools.
Fixes BOTH bugs in `NativeObservedTxClass` (`AspisNativePhysicalSeq.lean:72-239`):
1. **Fixes Finding 1b**: `layout`, `wplan`, `fplan`, and deposit `(plan1, infos)` are pinned to the
   actual forward run's outputs (no unconstrained `∀ layout` or `∀ plan1, ∀ infos`).
2. **Fixes Finding 1a**: `hAfterVault` asserts ONLY the vault-key projection
   `t.1.after vaultKey = post ... t.1.before vaultKey` (matching `nativeDeposit` and matching real
   Solana `ASQ8` transactions that also write `lane`, `root_history_page`, `nullifier_marker`, and
   debit `payer`). -/
inductive VaultProjectedNativeTxClass
    (program_id vaultKey : solana_pubkey.Pubkey) (rentMin : Nat)
    (t : ObservedTransaction13) (dep wit : Nat) : Prop where
  | nativeDeposit
      {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
      (pkNe : PubkeyNeContract) (vecEmpty : VecIsEmptyContract)
      (accounts : Slice solana_account_info.AccountInfo)
      (instruction_data : Slice U8) (rent : solana_rent.Rent)
      (runtime runtimeOut : R)
      (inputs : pair_forest.DepositInputsV1)
      (plan1 : vault.NativeDepositTransferPlanV1)
      (infos : Array solana_account_info.AccountInfo 3#usize)
      (source_after vault_after : account_write.AccountCopyV1)
      (hCommitted : t.1.committed = true)
      (hEntry : pair_forest.process_pair_forest_deposit_with_runtime_v1
        inst program_id accounts instruction_data rent runtime = .ok (.Ok (), runtimeOut))
      (hFwd : NativeDepositForwardRun inst program_id accounts instruction_data rent runtime
        inputs plan1 infos source_after vault_after runtimeOut)
      (hVaultEq : plan1.vault = vaultKey)
      (hDep : dep = inputs.amount.val)
      (hWit : wit = 0)
      (hBeforeV : (t.1.before vaultKey).copied_lamports = plan1.vault_before)
      (hAfterV : t.1.after vaultKey = vault_after) :
      VaultProjectedNativeTxClass program_id vaultKey rentMin t dep wit
  | nativeWithdraw
      {R H : Type} (inst : processor.PoolCpiRuntimeV1 R)
      (hostInst : pair_forest.PairForestTerminalHostV1 H)
      (pkNe : PubkeyNeContract) (pkEq : PubkeyEqContract)
      (accounts : Slice solana_account_info.AccountInfo)
      (instruction_data : Slice U8) (current_slot : U64) (rent : solana_rent.Rent)
      (runtime runtimeOut : R) (host hostOut : H)
      (post : TransferLamportsPostState)
      (inputs : pair_forest.TerminalInputsV1)
      (pub : aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1)
      (master_account vault_account dest_account : solana_account_info.AccountInfo)
      (layout : pair_forest.PairForestSpendLayoutV1)
      (wplan : vault.NativeWithdrawalTransferPlanV1)
      (hCommitted : t.1.committed = true)
      (hRow : AspisContracts.AccountWriteBoundary.transferLamportsPoolFnV2 post)
      (hRentEq : ∃ rU64 : U64, solana_rent.Rent.minimum_balance rent 0#usize = .ok rU64 ∧ rentMin ≤ rU64.val)
      (hBeforeSync : ∀ (i : Usize) (acc : solana_account_info.AccountInfo) (lam : U64),
        Slice.index_usize accounts i = .ok acc →
        solana_account_info.AccountInfo.impl.lamports acc = .ok lam →
        (t.1.before acc.key).copied_lamports = lam)
      (hEntry : pair_forest.process_pair_forest_terminal_with_host_v1
        inst hostInst program_id accounts instruction_data current_slot rent runtime host =
        .ok (.Ok (), runtimeOut, hostOut))
      (hLoad : pair_forest.load_terminal_inputs_v1 program_id accounts instruction_data = .ok (.Ok inputs))
      (hMaster0 : Slice.index_usize accounts 0#usize = .ok master_account)
      (hNative : vault.is_native_sol_identity_v1 inputs.master.identity = .ok true)
      (hPub : inputs.request.public = .Withdrawal pub)
      (hNoFee : inputs.has_fee = false)
      (hLay : pair_forest.plan_pair_forest_spend_layout_v1 program_id accounts inputs.lane
        inputs.withdrawal inputs.has_fee true inputs.hints = .ok (.Ok layout))
      (hWPlan : pair_forest.plan_terminal_withdrawal_v1 program_id accounts master_account
        inputs.master inputs.request layout.token_start inputs.hints true rent =
        .ok (.Ok (some (.Native wplan))))
      (hVIdx : Slice.index_usize accounts layout.token_start = .ok vault_account)
      (hDIdx : Slice.index_usize accounts (Std.Usize.wrapping_add layout.token_start 1#usize) = .ok dest_account)
      (hVaultEq : vault_account.key = vaultKey)
      (hDep : dep = 0)
      (hWit : wit = pub.amount.val)
      (hAfterVault : t.1.after vaultKey = post vault_account dest_account wplan.amount t.1.before vaultKey) :
      VaultProjectedNativeTxClass program_id vaultKey rentMin t dep wit
  | nativeTransferFee
      {R H : Type} (inst : processor.PoolCpiRuntimeV1 R)
      (hostInst : pair_forest.PairForestTerminalHostV1 H)
      (pkNe : PubkeyNeContract) (pkEq : PubkeyEqContract)
      (accounts : Slice solana_account_info.AccountInfo)
      (instruction_data : Slice U8) (current_slot : U64) (rent : solana_rent.Rent)
      (runtime runtimeOut : R) (host hostOut : H)
      (post : TransferLamportsPostState)
      (inputs : pair_forest.TerminalInputsV1)
      (pub : aspis_statement.pool_v1.payment_relation.PoolV1PrivateTransferPublicV1)
      (master_account vault_account payout_account : solana_account_info.AccountInfo)
      (layout : pair_forest.PairForestSpendLayoutV1)
      (fplan : vault.NativeWithdrawalTransferPlanV1)
      (hCommitted : t.1.committed = true)
      (hRow : AspisContracts.AccountWriteBoundary.transferLamportsPoolFnV2 post)
      (hRentEq : ∃ rU64 : U64, solana_rent.Rent.minimum_balance rent 0#usize = .ok rU64 ∧ rentMin ≤ rU64.val)
      (hBeforeSync : ∀ (i : Usize) (acc : solana_account_info.AccountInfo) (lam : U64),
        Slice.index_usize accounts i = .ok acc →
        solana_account_info.AccountInfo.impl.lamports acc = .ok lam →
        (t.1.before acc.key).copied_lamports = lam)
      (hEntry : pair_forest.process_pair_forest_terminal_with_host_v1
        inst hostInst program_id accounts instruction_data current_slot rent runtime host =
        .ok (.Ok (), runtimeOut, hostOut))
      (hLoad : pair_forest.load_terminal_inputs_v1 program_id accounts instruction_data = .ok (.Ok inputs))
      (hMaster0 : Slice.index_usize accounts 0#usize = .ok master_account)
      (hNative : vault.is_native_sol_identity_v1 inputs.master.identity = .ok true)
      (hPub : inputs.request.public = .PrivateTransfer pub)
      (hNotW : inputs.withdrawal = false)
      (hFee : inputs.has_fee = true)
      (hLay : pair_forest.plan_pair_forest_spend_layout_v1 program_id accounts inputs.lane
        inputs.withdrawal inputs.has_fee true inputs.hints = .ok (.Ok layout))
      (hFPlan : pair_forest.plan_terminal_fee_after_withdrawal_v1 program_id accounts master_account
        inputs.master inputs.request layout.token_start inputs.hints inputs.withdrawal
        inputs.has_fee true none rent = .ok (.Ok (some (.Native fplan))))
      (hVIdx : Slice.index_usize accounts layout.token_start = .ok vault_account)
      (hPIdx : Slice.index_usize accounts (Std.Usize.wrapping_add layout.token_start 1#usize) = .ok payout_account)
      (hVaultEq : vault_account.key = vaultKey)
      (hDep : dep = 0)
      (hWit : wit = pub.fee_amount.val)
      (hAfterVault : t.1.after vaultKey = post vault_account payout_account fplan.amount t.1.before vaultKey) :
      VaultProjectedNativeTxClass program_id vaultKey rentMin t dep wit
  | nativeWithdrawFee
      {R H : Type} (inst : processor.PoolCpiRuntimeV1 R)
      (hostInst : pair_forest.PairForestTerminalHostV1 H)
      (pkNe : PubkeyNeContract) (pkEq : PubkeyEqContract)
      (accounts : Slice solana_account_info.AccountInfo)
      (instruction_data : Slice U8) (current_slot : U64) (rent : solana_rent.Rent)
      (runtime runtimeOut : R) (host hostOut : H)
      (post : TransferLamportsPostState)
      (inputs : pair_forest.TerminalInputsV1)
      (pub : aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1)
      (master_account vault_account dest_account payout_account : solana_account_info.AccountInfo)
      (layout : pair_forest.PairForestSpendLayoutV1)
      (wplan fplan : vault.NativeWithdrawalTransferPlanV1)
      (hCommitted : t.1.committed = true)
      (hRow : AspisContracts.AccountWriteBoundary.transferLamportsPoolFnV2 post)
      (hRentEq : ∃ rU64 : U64, solana_rent.Rent.minimum_balance rent 0#usize = .ok rU64 ∧ rentMin ≤ rU64.val)
      (hBeforeSync : ∀ (i : Usize) (acc : solana_account_info.AccountInfo) (lam : U64),
        Slice.index_usize accounts i = .ok acc →
        solana_account_info.AccountInfo.impl.lamports acc = .ok lam →
        (t.1.before acc.key).copied_lamports = lam)
      (hEntry : pair_forest.process_pair_forest_terminal_with_host_v1
        inst hostInst program_id accounts instruction_data current_slot rent runtime host =
        .ok (.Ok (), runtimeOut, hostOut))
      (hLoad : pair_forest.load_terminal_inputs_v1 program_id accounts instruction_data = .ok (.Ok inputs))
      (hMaster0 : Slice.index_usize accounts 0#usize = .ok master_account)
      (hNative : vault.is_native_sol_identity_v1 inputs.master.identity = .ok true)
      (hPub : inputs.request.public = .Withdrawal pub)
      (hIsW : inputs.withdrawal = true)
      (hFee : inputs.has_fee = true)
      (hLay : pair_forest.plan_pair_forest_spend_layout_v1 program_id accounts inputs.lane
        inputs.withdrawal inputs.has_fee true inputs.hints = .ok (.Ok layout))
      (hWPlan : pair_forest.plan_terminal_withdrawal_v1 program_id accounts master_account
        inputs.master inputs.request layout.token_start inputs.hints true rent =
        .ok (.Ok (some (.Native wplan))))
      (hFPlan : pair_forest.plan_terminal_fee_after_withdrawal_v1 program_id accounts master_account
        inputs.master inputs.request layout.token_start inputs.hints inputs.withdrawal
        inputs.has_fee true (some (.Native wplan)) rent = .ok (.Ok (some (.Native fplan))))
      (hVIdx : Slice.index_usize accounts layout.token_start = .ok vault_account)
      (hDIdx : Slice.index_usize accounts (Std.Usize.wrapping_add layout.token_start 1#usize) = .ok dest_account)
      (hPIdx : Slice.index_usize accounts (Std.Usize.wrapping_add layout.token_start 2#usize) = .ok payout_account)
      (hVaultEq : vault_account.key = vaultKey)
      (hAlias : dest_account.key = payout_account.key →
        (t.1.before payout_account.key).copied_lamports.val + wplan.amount.val + fplan.amount.val < 2 ^ 64)
      (hDep : dep = 0)
      (hWit : wit = pub.amount.val + pub.fee_amount.val)
      (hAfterVault : t.1.after vaultKey = post vault_account payout_account fplan.amount
        (post vault_account dest_account wplan.amount t.1.before) vaultKey) :
      VaultProjectedNativeTxClass program_id vaultKey rentMin t dep wit
  | outsideDonation
      (hCommitted : t.1.committed = true)
      (hNoPool : txNoCallTo program_id t.1)
      (hRule : AspisContracts.SolanaRuntime.nativeVaultOutsideRuleV2
        program_id vaultKey t.1.committed (txNoCallTo program_id t.1) t.1.before t.1.after)
      (hDep : dep = 0)
      (hWit : wit = 0) :
      VaultProjectedNativeTxClass program_id vaultKey rentMin t dep wit
  | nonVaultTx
      (hCommitted : t.1.committed = true)
      (hUnchanged : t.1.after vaultKey = t.1.before vaultKey)
      (hDep : dep = 0)
      (hWit : wit = 0) :
      VaultProjectedNativeTxClass program_id vaultKey rentMin t dep wit
  | failedTx
      (hAborted : t.1.committed = false)
      (hRollback : t.1.rolledBack vaultKey = t.1.before vaultKey)
      (hDep : dep = 0)
      (hWit : wit = 0) :
      VaultProjectedNativeTxClass program_id vaultKey rentMin t dep wit

/-- Oracle-linked counterpart of `VaultProjectedNativeTxClass`: carries `OracleTerminalVerifierCall`
for the three debiting terminal classes (`nativeWithdraw`, `nativeTransferFee`, `nativeWithdrawFee`)
while keeping `hEntry` directly at `SolanaPairForestTerminalHostV1` (from `processor.process_instruction`). -/
inductive VaultProjectedOracleNativeTxClass
    (H : Bytes → State)
    (program_id vaultKey : solana_pubkey.Pubkey) (rentMin : Nat)
    (t : ObservedTransaction13) (dep wit : Nat) (c : EntryContext) : Prop where
  | mk (hBase : VaultProjectedNativeTxClass program_id vaultKey rentMin t dep wit)
      (hDebitBacked : wit = 0 ∨
        ∃ (accounts : Slice solana_account_info.AccountInfo) (instruction_data : Slice U8)
          (inputs : pair_forest.TerminalInputsV1),
          OracleTerminalVerifierCall H program_id accounts instruction_data c ∧
          pair_forest.load_terminal_inputs_v1 program_id accounts instruction_data = .ok (.Ok inputs) ∧
          ( (∃ pub, inputs.request.public = .Withdrawal pub ∧
              (wit = pub.amount.val ∨ wit = pub.amount.val + pub.fee_amount.val)) ∨
            (∃ pub, inputs.request.public = .PrivateTransfer pub ∧
              wit = pub.fee_amount.val) )) :
      VaultProjectedOracleNativeTxClass H program_id vaultKey rentMin t dep wit c

/-- Deterministic single-transaction additive solvency for `VaultProjectedNativeTxClass`,
calling the upstream Layer-1 theorems (`native_deposit_entrypoint_layer1`, `native_withdraw_layer1`,
`native_transfer_fee_layer1`, `native_withdraw_fee_layer1`, `nativeVaultOutsideRuleV2`) directly
with ONLY the vault-key projection `t.1.after vaultKey = post ... t.1.before vaultKey`. -/
theorem vault_projected_layer2_all_kinds_additive
    (program_id vaultKey : solana_pubkey.Pubkey) (rentMin dep wit : Nat)
    (t : ObservedTransaction13)
    (hRentPos : 0 < rentMin)
    (hCls : VaultProjectedNativeTxClass program_id vaultKey rentMin t dep wit)
    (hShape : NativeVaultShape program_id (t.1.before vaultKey))
    (hRent : rentMin ≤ (t.1.before vaultKey).copied_lamports.val) :
    NativeVaultShape program_id (t.1.after vaultKey) ∧
    rentMin ≤ (t.1.after vaultKey).copied_lamports.val ∧
    (t.1.before vaultKey).copied_lamports.val + dep * NATIVE_SOL_UNIT ≤
      (t.1.after vaultKey).copied_lamports.val + wit * NATIVE_SOL_UNIT := by
  cases hCls with
  | nativeDeposit inst pkNe vecEmpty accounts instruction_data rent runtime runtimeOut
      inputs plan1 infos source_after vault_after _ hEntry hFwd _ hDep hWit hBeforeV hAfterV =>
    have hNatAll : ∀ inp,
        pair_forest.load_deposit_inputs_v1 program_id accounts instruction_data = .ok (.Ok inp) →
        vault.is_native_sol_identity_v1 inp.master.identity = .ok true := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hLoad, _, _, hNat, _⟩ := hFwd
      intro inp hL
      have hEq := core.result.Result.Ok.inj (ok_inj (hL.symm.trans hLoad))
      rw [hEq]; exact hNat
    obtain ⟨inputs', _, plan1', infos', sa', va', _, hFwd', _, _, hVAdd, hShapeAfter⟩ :=
      deposit_entrypoint_forward_run_layer1 inst pkNe vecEmpty program_id accounts instruction_data
        rent runtime runtimeOut hEntry hNatAll
    obtain ⟨rfl, rfl, _, _, rfl, _⟩ :=
      deposit_forward_run_unique inst program_id accounts instruction_data rent runtime hFwd hFwd'
    rw [hDep, hWit, hAfterV, Nat.zero_mul, Nat.add_zero]
    refine ⟨hShapeAfter, ?_, ?_⟩
    · rw [hVAdd, ← hBeforeV]; omega
    · rw [hVAdd, ← hBeforeV]
  | nativeWithdraw inst hostInst pkNe pkEq accounts instruction_data current_slot rent
      runtime runtimeOut host hostOut post inputs pub master_account vault_account dest_account
      layout wplan _ hRow hRentEq hBeforeSync hEntry hLoad hMaster0 hNative hPub hNoFee hLay
      hWPlan hVIdx hDIdx hVaultEq hDep hWit hAfterVault =>
    obtain ⟨inputs', master', is_native', layout', wplan', fplan', runtime1, runtime2,
      hLoad', hMaster0', hNat', hLay', hWPlan', hFPlan', hSetW, _⟩ :=
      terminal_entrypoint_stages_with_layout inst hostInst program_id accounts instruction_data
        current_slot rent runtime runtimeOut host hostOut hEntry
    have hInEq : inputs' = inputs := core.result.Result.Ok.inj (ok_inj (hLoad'.symm.trans hLoad))
    subst inputs'
    have hM0Eq : master' = master_account := ok_inj (hMaster0'.symm.trans hMaster0)
    subst master'
    have hNatEq : is_native' = true := ok_inj (hNat'.symm.trans hNative)
    subst hNatEq
    have hLayEq : layout' = layout := core.result.Result.Ok.inj (ok_inj (hLay'.symm.trans hLay))
    subst layout'
    have hWpEq : wplan' = some (.Native wplan) :=
      core.result.Result.Ok.inj (ok_inj (hWPlan'.symm.trans hWPlan))
    subst hWpEq
    obtain ⟨va', da', destination, vbhv, wp', hWpEq2, hVIdx', hDIdx', _, _, hPlanW⟩ :=
      plan_terminal_withdrawal_native_spec program_id accounts master_account inputs.master
        inputs.request layout.token_start inputs.hints rent (some (.Native wplan)) pub hPub hWPlan
    cases hWpEq2
    have hVaEq : va' = vault_account := ok_inj (hVIdx'.symm.trans hVIdx)
    have hDaEq : da' = dest_account := ok_inj (hDIdx'.symm.trans hDIdx)
    subst va'; subst da'
    have hSpec := plan_native_withdrawal_spec pkNe pkEq program_id master_account.key
      inputs.master.identity vault_account dest_account destination pub.amount (some vbhv) rent
      wplan hPlanW
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hVBefore, hDBefore, _⟩ := hSpec
    obtain ⟨_, _, _, hDeb, _, hOwnAfter, hDataAfter, _, hRentAfter, _⟩ :=
      native_withdraw_layer1 inst pkNe pkEq program_id master_account.key inputs.master.identity
        accounts master_account vault_account dest_account layout.token_start destination pub.amount
        (some vbhv) rent runtime1 runtime2 wplan post t.1.before rentMin hRow hRentEq hVIdx hDIdx
        hPlanW hSetW (hBeforeSync layout.token_start vault_account wplan.vault_before hVIdx hVBefore)
        (hBeforeSync (Std.Usize.wrapping_add layout.token_start 1#usize) dest_account
          wplan.destination_before hDIdx hDBefore)
    rw [hDep, Nat.zero_mul, Nat.add_zero, hWit, hAfterVault, ← hVaultEq]
    refine ⟨⟨hOwnAfter.trans (by rw [hVaultEq]; exact hShape.1), ?_⟩, hRentAfter, ?_⟩
    · rw [hDataAfter, hVaultEq]; exact hShape.2
    · omega
  | nativeTransferFee inst hostInst pkNe pkEq accounts instruction_data current_slot rent
      runtime runtimeOut host hostOut post inputs pub master_account vault_account payout_account
      layout fplan _ hRow hRentEq hBeforeSync hEntry hLoad hMaster0 hNative hPub hNotW hFee hLay
      hFPlan hVIdx hPIdx hVaultEq hDep hWit hAfterVault =>
    obtain ⟨inputs', master', is_native', layout', wplan', fplan', runtime1, runtime2,
      hLoad', hMaster0', hNat', hLay', hWPlan', hFPlan', _, hSetF⟩ :=
      terminal_entrypoint_stages_with_layout inst hostInst program_id accounts instruction_data
        current_slot rent runtime runtimeOut host hostOut hEntry
    have hInEq : inputs' = inputs := core.result.Result.Ok.inj (ok_inj (hLoad'.symm.trans hLoad))
    subst inputs'
    have hM0Eq : master' = master_account := ok_inj (hMaster0'.symm.trans hMaster0)
    subst master'
    have hNatEq : is_native' = true := ok_inj (hNat'.symm.trans hNative)
    subst hNatEq
    have hLayEq : layout' = layout := core.result.Result.Ok.inj (ok_inj (hLay'.symm.trans hLay))
    subst layout'
    have hWpNone : wplan' = none :=
      plan_terminal_withdrawal_private_spec program_id accounts master_account inputs.master
        inputs.request layout.token_start inputs.hints true rent wplan' pub hPub hWPlan'
    subst hWpNone
    have hFpEq : fplan' = some (.Native fplan) :=
      core.result.Result.Ok.inj (ok_inj (hFPlan'.symm.trans hFPlan))
    subst hFpEq
    have hFPlanSimp := hFPlan
    rw [hNotW, hFee] at hFPlanSimp
    obtain ⟨fp', hFpEq2, hPlanF⟩ :=
      plan_terminal_fee_after_none_native_spec program_id accounts master_account inputs.master
        inputs.request layout.token_start inputs.hints false (some (.Native fplan)) rent hFPlanSimp
    cases hFpEq2
    obtain ⟨feeAmt, payoutBytes, va', pa', payout, vbhv, fp'', hFpEq3, hTermFee, hVIdx', hPIdx',
      _, _, hPlanRawF⟩ :=
      plan_terminal_fee_native_spec program_id accounts master_account inputs.master
        inputs.request layout.token_start inputs.hints false rent (.Native fplan) hPlanF
    cases hFpEq3
    unfold pair_forest.terminal_fee_v1 at hTermFee
    rw [hPub] at hTermFee
    have hFeeAmtEq : feeAmt = pub.fee_amount := (congrArg Prod.fst (ok_inj hTermFee)).symm
    subst hFeeAmtEq
    have hVaEq : va' = vault_account := ok_inj (hVIdx'.symm.trans hVIdx)
    simp only [Bool.false_eq_true, ↓reduceIte] at hPIdx'
    have hPaEq : pa' = payout_account := ok_inj (hPIdx'.symm.trans hPIdx)
    subst va'; subst pa'
    have hSpec := plan_native_withdrawal_spec pkNe pkEq program_id master_account.key
      inputs.master.identity vault_account payout_account payout pub.fee_amount (some vbhv) rent
      fplan hPlanRawF
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hVBefore, hPBefore, _⟩ := hSpec
    dsimp only at hSetF
    rw [hNotW] at hSetF
    obtain ⟨_, _, _, hDeb, _, hOwnAfter, hDataAfter, hRentAfter, _⟩ :=
      native_transfer_fee_layer1 inst pkNe pkEq program_id master_account.key inputs.master.identity
        accounts master_account vault_account payout_account layout.token_start payout pub.fee_amount
        (some vbhv) rent runtime2 runtimeOut fplan post t.1.before rentMin hRow hRentEq hVIdx hPIdx
        hPlanRawF hSetF (hBeforeSync layout.token_start vault_account fplan.vault_before hVIdx hVBefore)
        (hBeforeSync (Std.Usize.wrapping_add layout.token_start 1#usize) payout_account
          fplan.destination_before hPIdx hPBefore)
    rw [hDep, Nat.zero_mul, Nat.add_zero, hWit, hAfterVault, ← hVaultEq]
    refine ⟨⟨hOwnAfter.trans (by rw [hVaultEq]; exact hShape.1), ?_⟩, hRentAfter, ?_⟩
    · rw [hDataAfter, hVaultEq]; exact hShape.2
    · omega
  | nativeWithdrawFee inst hostInst pkNe pkEq accounts instruction_data current_slot rent
      runtime runtimeOut host hostOut post inputs pub master_account vault_account dest_account
      payout_account layout wplan fplan _ hRow hRentEq hBeforeSync hEntry hLoad hMaster0 hNative
      hPub hIsW hFee hLay hWPlan hFPlan hVIdx hDIdx hPIdx hVaultEq hAlias hDep hWit hAfterVault =>
    obtain ⟨inputs', master', is_native', layout', wplan', fplan', runtime1, runtime2,
      hLoad', hMaster0', hNat', hLay', hWPlan', hFPlan', hSetW, hSetF⟩ :=
      terminal_entrypoint_stages_with_layout inst hostInst program_id accounts instruction_data
        current_slot rent runtime runtimeOut host hostOut hEntry
    have hInEq : inputs' = inputs := core.result.Result.Ok.inj (ok_inj (hLoad'.symm.trans hLoad))
    subst inputs'
    have hM0Eq : master' = master_account := ok_inj (hMaster0'.symm.trans hMaster0)
    subst master'
    have hNatEq : is_native' = true := ok_inj (hNat'.symm.trans hNative)
    subst hNatEq
    have hLayEq : layout' = layout := core.result.Result.Ok.inj (ok_inj (hLay'.symm.trans hLay))
    subst layout'
    have hWpEq : wplan' = some (.Native wplan) :=
      core.result.Result.Ok.inj (ok_inj (hWPlan'.symm.trans hWPlan))
    subst hWpEq
    have hFpEq : fplan' = some (.Native fplan) :=
      core.result.Result.Ok.inj (ok_inj (hFPlan'.symm.trans hFPlan))
    subst hFpEq
    obtain ⟨vaW, daW, destination, vbhvW, wp', hWpEq2, hVIdxW, hDIdxW, _, hVbhvW, hPlanW⟩ :=
      plan_terminal_withdrawal_native_spec program_id accounts master_account inputs.master
        inputs.request layout.token_start inputs.hints rent (some (.Native wplan)) pub hPub hWPlan
    cases hWpEq2
    have hVaW : vaW = vault_account := ok_inj (hVIdxW.symm.trans hVIdx)
    have hDaW : daW = dest_account := ok_inj (hDIdxW.symm.trans hDIdx)
    subst vaW; subst daW
    have hFPlanSimp := hFPlan
    rw [hIsW, hFee] at hFPlanSimp
    obtain ⟨rawFee, fp', hFpEq2, hRawFeeLink⟩ :=
      plan_terminal_fee_after_some_native_spec program_id accounts master_account inputs.master
        inputs.request layout.token_start inputs.hints wplan (some (.Native fplan)) rent hFPlanSimp
    cases hFpEq2
    obtain ⟨feeAmt, payoutBytes, vaF, paF, payout, vbhvF, rawFee', hRawEq', hTermFee, hVIdxF, hPIdxF,
      _, hVbhvF, hPlanRawF⟩ :=
      plan_terminal_fee_native_spec program_id accounts master_account inputs.master
        inputs.request layout.token_start inputs.hints true rent (.Native rawFee) hRawFeeLink
    cases hRawEq'
    unfold pair_forest.terminal_fee_v1 at hTermFee
    rw [hPub] at hTermFee
    have hFeeAmtEq : feeAmt = pub.fee_amount := (congrArg Prod.fst (ok_inj hTermFee)).symm
    subst hFeeAmtEq
    have hVaF : vaF = vault_account := ok_inj (hVIdxF.symm.trans hVIdx)
    simp only [↓reduceIte] at hPIdxF
    have hPaF : paF = payout_account := ok_inj (hPIdxF.symm.trans hPIdx)
    have hVbEq : vbhvF = vbhvW := ok_inj (hVbhvF.symm.trans hVbhvW)
    subst vaF; subst paF; subst vbhvF
    have hSpecW := plan_native_withdrawal_spec pkNe pkEq program_id master_account.key
      inputs.master.identity vault_account dest_account destination pub.amount (some vbhvW) rent
      wplan hPlanW
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hVBeforeW, hDBeforeW, _⟩ := hSpecW
    have hSpecF := plan_native_withdrawal_spec pkNe pkEq program_id master_account.key
      inputs.master.identity vault_account payout_account payout pub.fee_amount (some vbhvW) rent
      rawFee hPlanRawF
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hVBeforeF, hPBeforeF, _⟩ := hSpecF
    dsimp only at hSetF
    rw [hIsW] at hSetF
    obtain ⟨_, _, _, _, hDeb, hOwnAfter, hDataAfter, hRentAfter, _⟩ :=
      native_withdraw_fee_layer1 inst pkNe pkEq program_id master_account.key inputs.master.identity
        accounts master_account vault_account dest_account payout_account inputs.master
        inputs.request layout.token_start destination payout pub.amount pub.fee_amount (some vbhvW)
        inputs.hints rent runtime1 runtime2 runtimeOut wplan rawFee fplan post t.1.before rentMin
        hRow hRentEq hVIdx hDIdx hPIdx hPlanW hPlanRawF hFPlanSimp hRawFeeLink hSetW hSetF
        (hBeforeSync layout.token_start vault_account wplan.vault_before hVIdx hVBeforeW)
        (hBeforeSync (Std.Usize.wrapping_add layout.token_start 1#usize) dest_account
          wplan.destination_before hDIdx hDBeforeW)
        (hBeforeSync (Std.Usize.wrapping_add layout.token_start 2#usize) payout_account
          rawFee.destination_before hPIdx hPBeforeF)
        hAlias
    rw [hDep, Nat.zero_mul, Nat.add_zero, hWit, hAfterVault, ← hVaultEq]
    refine ⟨⟨hOwnAfter.trans (by rw [hVaultEq]; exact hShape.1), ?_⟩, hRentAfter, ?_⟩
    · rw [hDataAfter, hVaultEq]; exact hShape.2
    · omega
  | outsideDonation hCommitted hNoPool hRule hDep hWit =>
    have hPos : 0 < (t.1.before vaultKey).copied_lamports.val := by omega
    obtain ⟨hOwnAfter, hDataAfter, hLamLe⟩ := hRule hCommitted hNoPool hShape.1 hShape.2 hPos
    rw [hDep, hWit, Nat.zero_mul, Nat.add_zero]
    exact ⟨⟨hOwnAfter, hDataAfter⟩, Nat.le_trans hRent hLamLe, hLamLe⟩
  | nonVaultTx _ hUnchanged hDep hWit =>
    rw [hDep, hWit, hUnchanged, Nat.zero_mul, Nat.add_zero]
    exact ⟨hShape, hRent, Nat.le_refl _⟩
  | failedTx hAborted hRollback hDep hWit =>
    have hAfterEq : t.1.after vaultKey = t.1.before vaultKey := by
      unfold AspisRefine.Payment.Transaction21.after
      rw [hAborted]
      exact hRollback
    rw [hDep, hWit, hAfterEq, Nat.zero_mul, Nat.add_zero]
    exact ⟨hShape, hRent, Nat.le_refl _⟩

/-- Deterministic additive sequence solvency over `Transactions13` for `VaultProjectedNativeTxClass`. -/
theorem vault_projected_sequence_solvency_additive
    (program_id vaultKey : solana_pubkey.Pubkey) (rentMin : Nat)
    (ts : List ObservedTransaction13) (deltas : List (Nat × Nat))
    (before after : PhysicalAccountState)
    (hRentPos : 0 < rentMin)
    (hInitShape : NativeVaultShape program_id (before vaultKey))
    (hInitRent : rentMin ≤ (before vaultKey).copied_lamports.val)
    (hThread : Transactions13 ts before after)
    (hClasses : List.Forall₂ (fun t dw =>
      VaultProjectedNativeTxClass program_id vaultKey rentMin t dw.1 dw.2) ts deltas) :
    NativeVaultShape program_id (after vaultKey) ∧
    rentMin ≤ (after vaultKey).copied_lamports.val ∧
    NativeAdditiveSolvencyConclusion vaultKey deltas before after := by
  induction hClasses generalizing before with
  | nil =>
    rcases hThread with rfl
    exact ⟨hInitShape, hInitRent, by simp [NativeAdditiveSolvencyConclusion, sumDeposited, sumWithdrawn]⟩
  | @cons t dw ts deltas hHead hTail ih =>
    rcases dw with ⟨d, w⟩
    rcases hThread with ⟨rfl, hRestThread⟩
    obtain ⟨hMidShape, hMidRent, hStep⟩ :=
      vault_projected_layer2_all_kinds_additive program_id vaultKey rentMin d w t
        hRentPos hHead hInitShape hInitRent
    obtain ⟨hEndShape, hEndRent, hRest⟩ := ih t.1.after hMidShape hMidRent hRestThread
    refine ⟨hEndShape, hEndRent, ?_⟩
    unfold NativeAdditiveSolvencyConclusion at hRest ⊢
    simp only [sumDeposited, sumWithdrawn, Nat.add_mul]
    omega

/-! ## 2. Separate, Named Solana Runtime Hypotheses (R1–R5) -/

/-- **Runtime Hypothesis R1 (`RuntimeAbortedRollback`)**:
An aborted transaction (`t.1.committed = false`) rolls back the Pool-owned vault account `vaultKey`
(a Pool PDA has no private key and cannot sign as fee payer).
Covered by the adopted runtime row `AspisContracts.RuntimeAtomic6` (`AspisStateRuntime6.lean:41`). -/
def RuntimeAbortedRollback
    (vaultKey : solana_pubkey.Pubkey) (t : ObservedTransaction13) : Prop :=
  t.1.committed = false → t.1.rolledBack vaultKey = t.1.before vaultKey

/-- **Runtime Hypothesis R2 (`RuntimeOutsideOwnership`)**:
In a committed transaction where no instruction or CPI invokes `program_id` (`txNoCallTo`),
Solana's ownership rule forbids any non-owner program from debiting lamports, mutating data,
or changing the owner of a non-zero Pool-owned PDA.
Literally the already-adopted V2 row `AspisContracts.SolanaRuntime.nativeVaultOutsideRuleV2`
(`NativeSolRuntimeBoundaryV2.lean:144`). -/
def RuntimeOutsideOwnership
    (program_id vaultKey : solana_pubkey.Pubkey) (t : ObservedTransaction13) : Prop :=
  AspisContracts.SolanaRuntime.nativeVaultOutsideRuleV2
    program_id vaultKey t.1.committed (txNoCallTo program_id t.1) t.1.before t.1.after

/-- **Runtime Hypothesis R4 (`RuntimePoolVaultEffect`)**:
Vault-projected Solana runtime semantics for the ACTUAL vault-touching operations executed by the
forward run of `AspisX2.processor.process_instruction program_id accounts instruction_data = .ok (.Ok ())`.
Every transfer/CPI sync field (`hDepositSync`, `hWithdrawSync`, `hTransferFeeSync`,
`hWithdrawFeeSync`) is tied strictly to the UNIQUE forward-run plan, layout, accounts, and amounts
computed by the Pool code on `(accounts, instruction_data)` (NEVER quantifying over arbitrary
layouts, amounts, or neighbours). NEVER mentions any transaction class, `(dep, wit)`, or solvency,
and NEVER relies on `RuntimeFaithful31` (which is false on native SOL because `transfer_lamports_v1`
is omitted from the `Combined30` log). -/
structure RuntimePoolVaultEffectWith
    (post : TransferLamportsPostState)
    (program_id vaultKey : solana_pubkey.Pubkey) (rentMin : Nat)
    (t : ObservedTransaction13)
    (accounts : Slice solana_account_info.AccountInfo)
    (instruction_data : Slice U8) : Prop where
  hRow : AspisContracts.AccountWriteBoundary.transferLamportsPoolFnV2 post
  hRentEq : ∀ rent : solana_rent.Rent,
    solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok rent) →
    ∃ rU64 : U64, solana_rent.Rent.minimum_balance rent 0#usize = .ok rU64 ∧ rentMin ≤ rU64.val
  hBeforeSync : ∀ (i : Usize) (acc : solana_account_info.AccountInfo) (lam : U64),
    Slice.index_usize accounts i = .ok acc →
    solana_account_info.AccountInfo.impl.lamports acc = .ok lam →
    (t.1.before acc.key).copied_lamports = lam
  hDepositSync : ∀ (rent : solana_rent.Rent)
      (inputs : pair_forest.DepositInputsV1)
      (plan1 : vault.NativeDepositTransferPlanV1)
      (infos : Array solana_account_info.AccountInfo 3#usize)
      (source_after vault_after : account_write.AccountCopyV1),
    HasPoolMagic instruction_data 65#u8 83#u8 56#u8 68#u8 →
    solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok rent) →
    NativeDepositForwardRun
      processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
      program_id accounts instruction_data rent ()
      inputs plan1 infos source_after vault_after () →
    plan1.vault = vaultKey →
    (t.1.before vaultKey).copied_lamports = plan1.vault_before ∧
    t.1.after vaultKey = vault_after
  hWithdrawSync : ∀ (rent : solana_rent.Rent)
      (inputs : pair_forest.TerminalInputsV1)
      (masterAcc vaultAcc destAcc : solana_account_info.AccountInfo)
      (layout : pair_forest.PairForestSpendLayoutV1)
      (wplan : vault.NativeWithdrawalTransferPlanV1),
    HasPoolMagic instruction_data 65#u8 83#u8 81#u8 56#u8 →
    solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok rent) →
    pair_forest.load_terminal_inputs_v1 program_id accounts instruction_data = .ok (.Ok inputs) →
    Slice.index_usize accounts 0#usize = .ok masterAcc →
    vault.is_native_sol_identity_v1 inputs.master.identity = .ok true →
    inputs.withdrawal = true →
    inputs.has_fee = false →
    pair_forest.plan_pair_forest_spend_layout_v1 program_id accounts inputs.lane
      inputs.withdrawal inputs.has_fee true inputs.hints = .ok (.Ok layout) →
    pair_forest.plan_terminal_withdrawal_v1 program_id accounts masterAcc
      inputs.master inputs.request layout.token_start inputs.hints true rent =
      .ok (.Ok (some (.Native wplan))) →
    Slice.index_usize accounts layout.token_start = .ok vaultAcc →
    Slice.index_usize accounts (Std.Usize.wrapping_add layout.token_start 1#usize) = .ok destAcc →
    account_write.transfer_lamports_v1 vaultAcc destAcc wplan.amount = .ok (.Ok ()) →
    vaultAcc.key = vaultKey →
    t.1.after vaultKey = post vaultAcc destAcc wplan.amount t.1.before vaultKey
  hTransferFeeSync : ∀ (rent : solana_rent.Rent)
      (inputs : pair_forest.TerminalInputsV1)
      (masterAcc vaultAcc payAcc : solana_account_info.AccountInfo)
      (layout : pair_forest.PairForestSpendLayoutV1)
      (fplan : vault.NativeWithdrawalTransferPlanV1),
    HasPoolMagic instruction_data 65#u8 83#u8 81#u8 56#u8 →
    solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok rent) →
    pair_forest.load_terminal_inputs_v1 program_id accounts instruction_data = .ok (.Ok inputs) →
    Slice.index_usize accounts 0#usize = .ok masterAcc →
    vault.is_native_sol_identity_v1 inputs.master.identity = .ok true →
    inputs.withdrawal = false →
    inputs.has_fee = true →
    pair_forest.plan_pair_forest_spend_layout_v1 program_id accounts inputs.lane
      inputs.withdrawal inputs.has_fee true inputs.hints = .ok (.Ok layout) →
    pair_forest.plan_terminal_fee_after_withdrawal_v1 program_id accounts masterAcc
      inputs.master inputs.request layout.token_start inputs.hints inputs.withdrawal
      inputs.has_fee true none rent = .ok (.Ok (some (.Native fplan))) →
    Slice.index_usize accounts layout.token_start = .ok vaultAcc →
    Slice.index_usize accounts (Std.Usize.wrapping_add layout.token_start 1#usize) = .ok payAcc →
    account_write.transfer_lamports_v1 vaultAcc payAcc fplan.amount = .ok (.Ok ()) →
    vaultAcc.key = vaultKey →
    t.1.after vaultKey = post vaultAcc payAcc fplan.amount t.1.before vaultKey
  hWithdrawFeeSync : ∀ (rent : solana_rent.Rent)
      (inputs : pair_forest.TerminalInputsV1)
      (masterAcc vaultAcc destAcc payAcc : solana_account_info.AccountInfo)
      (layout : pair_forest.PairForestSpendLayoutV1)
      (wplan fplan : vault.NativeWithdrawalTransferPlanV1),
    HasPoolMagic instruction_data 65#u8 83#u8 81#u8 56#u8 →
    solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok rent) →
    pair_forest.load_terminal_inputs_v1 program_id accounts instruction_data = .ok (.Ok inputs) →
    Slice.index_usize accounts 0#usize = .ok masterAcc →
    vault.is_native_sol_identity_v1 inputs.master.identity = .ok true →
    inputs.withdrawal = true →
    inputs.has_fee = true →
    pair_forest.plan_pair_forest_spend_layout_v1 program_id accounts inputs.lane
      inputs.withdrawal inputs.has_fee true inputs.hints = .ok (.Ok layout) →
    pair_forest.plan_terminal_withdrawal_v1 program_id accounts masterAcc
      inputs.master inputs.request layout.token_start inputs.hints true rent =
      .ok (.Ok (some (.Native wplan))) →
    pair_forest.plan_terminal_fee_after_withdrawal_v1 program_id accounts masterAcc
      inputs.master inputs.request layout.token_start inputs.hints inputs.withdrawal
      inputs.has_fee true (some (.Native wplan)) rent = .ok (.Ok (some (.Native fplan))) →
    Slice.index_usize accounts layout.token_start = .ok vaultAcc →
    Slice.index_usize accounts (Std.Usize.wrapping_add layout.token_start 1#usize) = .ok destAcc →
    Slice.index_usize accounts (Std.Usize.wrapping_add layout.token_start 2#usize) = .ok payAcc →
    account_write.transfer_lamports_v1 vaultAcc destAcc wplan.amount = .ok (.Ok ()) →
    account_write.transfer_lamports_v1 vaultAcc payAcc fplan.amount = .ok (.Ok ()) →
    vaultAcc.key = vaultKey →
    (destAcc.key = payAcc.key →
      (t.1.before payAcc.key).copied_lamports.val + wplan.amount.val + fplan.amount.val < 2 ^ 64) ∧
    t.1.after vaultKey = post vaultAcc payAcc fplan.amount (post vaultAcc destAcc wplan.amount t.1.before) vaultKey
  hDisjointPreserves :
    PoolVaultDisjointCall program_id vaultKey accounts instruction_data →
    t.1.after vaultKey = t.1.before vaultKey

def RuntimePoolVaultEffect
    (program_id vaultKey : solana_pubkey.Pubkey) (rentMin : Nat)
    (t : ObservedTransaction13)
    (accounts : Slice solana_account_info.AccountInfo)
    (instruction_data : Slice U8) : Prop :=
  ∃ post : TransferLamportsPostState,
    RuntimePoolVaultEffectWith post program_id vaultKey rentMin t accounts instruction_data

/-- **Runtime Hypothesis R5 (`RuntimePoolVerifierCpi`, M-F1-1 + Single-Oracle Campaign Alignment)**:
Whenever a committed `ASQ8` terminal Pool call runs on `(accounts, data)` with
`SolanaPairForestTerminalHostV1`, the Pool→Verifier CPI (`account_write.invoke_for_return_data_v1`)
executed `AspisX1`'s `Stage2.entry (Stage2.finish (dig H))` on the Pool-encoded request bytes
matching the adversary's campaign submission context `c : EntryContext`. -/
def RuntimePoolVerifierCpi
    (H : Bytes → State) (program_id : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (instruction_data : Slice U8) (c : EntryContext) : Prop :=
  ∀ (slot : U64) (rent : solana_rent.Rent),
    pair_forest.process_pair_forest_terminal_with_host_v1
      processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
      pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1
      program_id accounts instruction_data slot rent () () = .ok (.Ok (), (), ()) →
    OracleTerminalVerifierCall H program_id accounts instruction_data c

/-- **Per-Transaction Runtime Execution Model (R1–R4 + SDK rows, NO class hypothesis)**:
Combines R1 (`RuntimeAbortedRollback`), R2 (`RuntimeOutsideOwnership`), and R3+R4 (a committed
transaction invoking `program_id` runs `AspisX2.processor.process_instruction` with
`RuntimePoolVaultEffect` — single-Pool-vault-step transaction scope, see Finding 2). -/
structure RuntimeTxExecutionModel
    (program_id vaultKey : solana_pubkey.Pubkey) (rentMin : Nat)
    (t : ObservedTransaction13) : Prop where
  pkNe : PubkeyNeContract
  pkEq : PubkeyEqContract
  vecEmpty : VecIsEmptyContract
  hRollback : RuntimeAbortedRollback vaultKey t
  hOutside : RuntimeOutsideOwnership program_id vaultKey t
  hPoolCall :
    t.1.committed = true →
    ¬ txNoCallTo program_id t.1 →
    ∃ (accounts : Slice solana_account_info.AccountInfo) (instruction_data : Slice U8),
      processor.process_instruction program_id accounts instruction_data = .ok (.Ok ()) ∧
      RuntimePoolVaultEffect program_id vaultKey rentMin t accounts instruction_data

/-- **Per-Transaction Oracle-Aligned Runtime Model (R1–R5 + SDK rows, NO class hypothesis)**:
Extends `RuntimeTxExecutionModel` with R5 (`RuntimePoolVerifierCpi`, M-F1-1 + single-oracle
campaign alignment) on the committed Pool call. -/
structure RuntimeOracleTxExecutionModel
    (H : Bytes → State)
    (program_id vaultKey : solana_pubkey.Pubkey) (rentMin : Nat)
    (t : ObservedTransaction13) (c : EntryContext) : Prop where
  pkNe : PubkeyNeContract
  pkEq : PubkeyEqContract
  vecEmpty : VecIsEmptyContract
  hRollback : RuntimeAbortedRollback vaultKey t
  hOutside : RuntimeOutsideOwnership program_id vaultKey t
  hPoolCall :
    t.1.committed = true →
    ¬ txNoCallTo program_id t.1 →
    ∃ (accounts : Slice solana_account_info.AccountInfo) (instruction_data : Slice U8),
      processor.process_instruction program_id accounts instruction_data = .ok (.Ok ()) ∧
      RuntimePoolVaultEffect program_id vaultKey rentMin t accounts instruction_data ∧
      RuntimePoolVerifierCpi H program_id accounts instruction_data c

/-- **Campaign-Level Runtime Model (Replaces `NativeCampaignAligned` in the AFTER Corollary)**:
Asserts `List.Forall₂` of `RuntimeOracleTxExecutionModel` across the transaction sequence `ts` and
campaign submissions `runs` under oracle `H`. Contains ZERO class-membership hypotheses and ZERO
references to `NativeObservedTxClass`, `OracleNativeTxClass`, `VaultProjectedNativeTxClass`, or `deltas`. -/
def RuntimeCampaignModel
    (H : Bytes → State)
    (program_id vaultKey : solana_pubkey.Pubkey) (rentMin : Nat)
    (ts : List ObservedTransaction13)
    (runs : List (Submission Bytes State EntryContext Bool)) : Prop :=
  List.Forall₂ (fun t r =>
    RuntimeOracleTxExecutionModel H program_id vaultKey rentMin t r.context) ts runs

/-! ## 3. Pool-Call and Transaction-Level Exhaustiveness Theorems -/

/-- **Pool-Call Exhaustiveness Theorem (Vault-Projected)**:
Whenever the translated Pool entrypoint `AspisX2.processor.process_instruction` returns `.ok (.Ok ())`
on `(accounts, instruction_data)` inside a committed transaction `t` obeying `RuntimePoolVaultEffect`,
there exist `(dep, wit)` such that `VaultProjectedNativeTxClass program_id vaultKey rentMin t dep wit`
holds (naming the exact note-unit deposit or debit from the Pool instruction). -/
theorem pool_call_exhaustiveness_vault_projected
    (pkNe : PubkeyNeContract) (pkEq : PubkeyEqContract) (vecEmpty : VecIsEmptyContract)
    (program_id vaultKey : solana_pubkey.Pubkey) (rentMin : Nat)
    (t : ObservedTransaction13)
    (accounts : Slice solana_account_info.AccountInfo)
    (instruction_data : Slice U8)
    (hCommitted : t.1.committed = true)
    (hOk : processor.process_instruction program_id accounts instruction_data = .ok (.Ok ()))
    (hEff : RuntimePoolVaultEffect program_id vaultKey rentMin t accounts instruction_data) :
    ∃ dep wit, VaultProjectedNativeTxClass program_id vaultKey rentMin t dep wit := by
  obtain ⟨post, hEff⟩ := hEff
  obtain ⟨dep, wit, hCase⟩ :=
    process_instruction_native_vault_exhaustive pkNe vecEmpty program_id vaultKey
      accounts instruction_data hOk
  cases hCase with
  | nativeDeposit rent inputs master0 bump0 hMagic hRent hEntry hLoad hNat hMaster0 hVaultPda hDep hWit =>
    have hNatAll : ∀ inp,
        pair_forest.load_deposit_inputs_v1 program_id accounts instruction_data = .ok (.Ok inp) →
        vault.is_native_sol_identity_v1 inp.master.identity = .ok true := by
      intro inp hL
      have hEq := core.result.Result.Ok.inj (ok_inj (hL.symm.trans hLoad))
      rw [hEq]; exact hNat
    obtain ⟨inputs', master', plan1, infos, source_after, vault_after, _, hFwd, hM', hPda', _, _⟩ :=
      deposit_entrypoint_forward_run_layer1
        processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
        pkNe vecEmpty program_id accounts instruction_data rent () () hEntry hNatAll
    have hInEq : inputs' = inputs := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hL', _⟩ := hFwd
      exact core.result.Result.Ok.inj (ok_inj (hL'.symm.trans hLoad))
    subst inputs'
    have hMEq : master' = master0 := ok_inj (hM'.symm.trans hMaster0)
    rw [hMEq] at hPda'
    have hVK : plan1.vault = vaultKey := congrArg Prod.fst (ok_inj (hPda'.symm.trans hVaultPda))
    obtain ⟨hBeforeV, hAfterV⟩ :=
      hEff.hDepositSync rent inputs plan1 infos source_after vault_after hMagic hRent hFwd hVK
    exact ⟨dep, wit, .nativeDeposit
      processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
      pkNe vecEmpty accounts instruction_data rent () () inputs plan1 infos source_after vault_after
      hCommitted hEntry hFwd hVK hDep hWit hBeforeV hAfterV⟩
  | nativeWithdraw clock rent inputs pub ma va da layout wp hMagic hClk hRent hEntry hLoad hM0 hNat
      hPub hIsW hNoFee hLay hWPlan hVIdx hDIdx hVK hTrW hDep hWit =>
    exact ⟨dep, wit, .nativeWithdraw
      processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
      pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1
      pkNe pkEq accounts instruction_data clock.slot rent () () () ()
      post inputs pub ma va da layout wp hCommitted hEff.hRow (hEff.hRentEq rent hRent)
      hEff.hBeforeSync hEntry hLoad hM0 hNat hPub hNoFee hLay hWPlan hVIdx hDIdx hVK hDep hWit
      (hEff.hWithdrawSync rent inputs ma va da layout wp hMagic hRent hLoad hM0 hNat hIsW hNoFee
        hLay hWPlan hVIdx hDIdx hTrW hVK)⟩
  | nativeTransferFee clock rent inputs pub ma va pa layout fp hMagic hClk hRent hEntry hLoad hM0 hNat
      hPub hNotW hFee hLay hFPlan hVIdx hPIdx hVK hTrF hDep hWit =>
    exact ⟨dep, wit, .nativeTransferFee
      processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
      pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1
      pkNe pkEq accounts instruction_data clock.slot rent () () () ()
      post inputs pub ma va pa layout fp hCommitted hEff.hRow (hEff.hRentEq rent hRent)
      hEff.hBeforeSync hEntry hLoad hM0 hNat hPub hNotW hFee hLay hFPlan hVIdx hPIdx hVK hDep hWit
      (hEff.hTransferFeeSync rent inputs ma va pa layout fp hMagic hRent hLoad hM0 hNat hNotW hFee
        hLay hFPlan hVIdx hPIdx hTrF hVK)⟩
  | nativeWithdrawFee clock rent inputs pub ma va da pa layout wp fp hMagic hClk hRent hEntry hLoad hM0
      hNat hPub hIsW hFee hLay hWPlan hFPlan hVIdx hDIdx hPIdx hVK hTrW hTrF hDep hWit =>
    obtain ⟨hAlias, hAfterV⟩ :=
      hEff.hWithdrawFeeSync rent inputs ma va da pa layout wp fp hMagic hRent hLoad hM0 hNat
        hIsW hFee hLay hWPlan hFPlan hVIdx hDIdx hPIdx hTrW hTrF hVK
    exact ⟨dep, wit, .nativeWithdrawFee
      processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
      pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1
      pkNe pkEq accounts instruction_data clock.slot rent () () () ()
      post inputs pub ma va da pa layout wp fp hCommitted hEff.hRow (hEff.hRentEq rent hRent)
      hEff.hBeforeSync hEntry hLoad hM0 hNat hPub hIsW hFee hLay hWPlan hFPlan hVIdx hDIdx hPIdx
      hVK hAlias hDep hWit hAfterV⟩
  | vaultDisjoint hDisj hDep hWit =>
    exact ⟨dep, wit, .nonVaultTx hCommitted (hEff.hDisjointPreserves hDisj) hDep hWit⟩

/-- **Vault-Changed Pool-Call Exhaustiveness**:
If `AspisX2.processor.process_instruction` returns `.ok (.Ok ())` AND `vaultKey` changes
(`t.1.after vaultKey ≠ t.1.before vaultKey`), the `vaultDisjoint` / `nonVaultTx` branch is
contradicted, so the call MUST be one of the 4 active native Pool classes (`nativeDeposit`,
`nativeWithdraw`, `nativeTransferFee`, or `nativeWithdrawFee`) with exact `(dep, wit)`. -/
theorem pool_call_vault_changed_exhaustiveness
    (pkNe : PubkeyNeContract) (pkEq : PubkeyEqContract) (vecEmpty : VecIsEmptyContract)
    (program_id vaultKey : solana_pubkey.Pubkey) (rentMin : Nat)
    (t : ObservedTransaction13)
    (accounts : Slice solana_account_info.AccountInfo)
    (instruction_data : Slice U8)
    (hCommitted : t.1.committed = true)
    (hOk : processor.process_instruction program_id accounts instruction_data = .ok (.Ok ()))
    (hEff : RuntimePoolVaultEffect program_id vaultKey rentMin t accounts instruction_data)
    (hChanged : t.1.after vaultKey ≠ t.1.before vaultKey) :
    ∃ dep wit,
      VaultProjectedNativeTxClass program_id vaultKey rentMin t dep wit ∧
      ( (∃ (_rent : solana_rent.Rent) (inputs : pair_forest.DepositInputsV1),
          pair_forest.load_deposit_inputs_v1 program_id accounts instruction_data = .ok (.Ok inputs) ∧
          dep = inputs.amount.val ∧ wit = 0) ∨
        (∃ (inputs : pair_forest.TerminalInputsV1)
            (pub : aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1),
          pair_forest.load_terminal_inputs_v1 program_id accounts instruction_data = .ok (.Ok inputs) ∧
          inputs.request.public = .Withdrawal pub ∧
          dep = 0 ∧ (wit = pub.amount.val ∨ wit = pub.amount.val + pub.fee_amount.val)) ∨
        (∃ (inputs : pair_forest.TerminalInputsV1)
            (pub : aspis_statement.pool_v1.payment_relation.PoolV1PrivateTransferPublicV1),
          pair_forest.load_terminal_inputs_v1 program_id accounts instruction_data = .ok (.Ok inputs) ∧
          inputs.request.public = .PrivateTransfer pub ∧
          dep = 0 ∧ wit = pub.fee_amount.val) ) := by
  obtain ⟨post, hEff⟩ := hEff
  obtain ⟨dep, wit, hCase⟩ :=
    process_instruction_native_vault_exhaustive pkNe vecEmpty program_id vaultKey
      accounts instruction_data hOk
  cases hCase with
  | nativeDeposit rent inputs master0 bump0 hMagic hRent hEntry hLoad hNat hMaster0 hVaultPda hDep hWit =>
    have hNatAll : ∀ inp,
        pair_forest.load_deposit_inputs_v1 program_id accounts instruction_data = .ok (.Ok inp) →
        vault.is_native_sol_identity_v1 inp.master.identity = .ok true := by
      intro inp hL
      have hEq := core.result.Result.Ok.inj (ok_inj (hL.symm.trans hLoad))
      rw [hEq]; exact hNat
    obtain ⟨inputs', master', plan1, infos, source_after, vault_after, _, hFwd, hM', hPda', _, _⟩ :=
      deposit_entrypoint_forward_run_layer1
        processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
        pkNe vecEmpty program_id accounts instruction_data rent () () hEntry hNatAll
    have hInEq : inputs' = inputs := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hL', _⟩ := hFwd
      exact core.result.Result.Ok.inj (ok_inj (hL'.symm.trans hLoad))
    subst inputs'
    have hMEq : master' = master0 := ok_inj (hM'.symm.trans hMaster0)
    rw [hMEq] at hPda'
    have hVK : plan1.vault = vaultKey := congrArg Prod.fst (ok_inj (hPda'.symm.trans hVaultPda))
    obtain ⟨hBeforeV, hAfterV⟩ :=
      hEff.hDepositSync rent inputs plan1 infos source_after vault_after hMagic hRent hFwd hVK
    exact ⟨dep, wit, .nativeDeposit
      processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
      pkNe vecEmpty accounts instruction_data rent () () inputs plan1 infos source_after vault_after
      hCommitted hEntry hFwd hVK hDep hWit hBeforeV hAfterV,
      Or.inl ⟨rent, inputs, hLoad, hDep, hWit⟩⟩
  | nativeWithdraw clock rent inputs pub ma va da layout wp hMagic hClk hRent hEntry hLoad hM0 hNat
      hPub hIsW hNoFee hLay hWPlan hVIdx hDIdx hVK hTrW hDep hWit =>
    exact ⟨dep, wit, .nativeWithdraw
      processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
      pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1
      pkNe pkEq accounts instruction_data clock.slot rent () () () ()
      post inputs pub ma va da layout wp hCommitted hEff.hRow (hEff.hRentEq rent hRent)
      hEff.hBeforeSync hEntry hLoad hM0 hNat hPub hNoFee hLay hWPlan hVIdx hDIdx hVK hDep hWit
      (hEff.hWithdrawSync rent inputs ma va da layout wp hMagic hRent hLoad hM0 hNat hIsW hNoFee
        hLay hWPlan hVIdx hDIdx hTrW hVK),
      Or.inr (Or.inl ⟨inputs, pub, hLoad, hPub, hDep, Or.inl hWit⟩)⟩
  | nativeTransferFee clock rent inputs pub ma va pa layout fp hMagic hClk hRent hEntry hLoad hM0 hNat
      hPub hNotW hFee hLay hFPlan hVIdx hPIdx hVK hTrF hDep hWit =>
    exact ⟨dep, wit, .nativeTransferFee
      processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
      pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1
      pkNe pkEq accounts instruction_data clock.slot rent () () () ()
      post inputs pub ma va pa layout fp hCommitted hEff.hRow (hEff.hRentEq rent hRent)
      hEff.hBeforeSync hEntry hLoad hM0 hNat hPub hNotW hFee hLay hFPlan hVIdx hPIdx hVK hDep hWit
      (hEff.hTransferFeeSync rent inputs ma va pa layout fp hMagic hRent hLoad hM0 hNat hNotW hFee
        hLay hFPlan hVIdx hPIdx hTrF hVK),
      Or.inr (Or.inr ⟨inputs, pub, hLoad, hPub, hDep, hWit⟩)⟩
  | nativeWithdrawFee clock rent inputs pub ma va da pa layout wp fp hMagic hClk hRent hEntry hLoad hM0
      hNat hPub hIsW hFee hLay hWPlan hFPlan hVIdx hDIdx hPIdx hVK hTrW hTrF hDep hWit =>
    obtain ⟨hAlias, hAfterV⟩ :=
      hEff.hWithdrawFeeSync rent inputs ma va da pa layout wp fp hMagic hRent hLoad hM0 hNat
        hIsW hFee hLay hWPlan hFPlan hVIdx hDIdx hPIdx hTrW hTrF hVK
    exact ⟨dep, wit, .nativeWithdrawFee
      processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
      pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1
      pkNe pkEq accounts instruction_data clock.slot rent () () () ()
      post inputs pub ma va da pa layout wp fp hCommitted hEff.hRow (hEff.hRentEq rent hRent)
      hEff.hBeforeSync hEntry hLoad hM0 hNat hPub hIsW hFee hLay hWPlan hFPlan hVIdx hDIdx hPIdx
      hVK hAlias hDep hWit hAfterV,
      Or.inr (Or.inl ⟨inputs, pub, hLoad, hPub, hDep, Or.inr hWit⟩)⟩
  | vaultDisjoint hDisj _ _ =>
    exact False.elim (hChanged (hEff.hDisjointPreserves hDisj))

/-- **Transaction-Level Exhaustiveness Theorem (R1–R4 + Pool Dispatch Exhaustiveness)**:
Every transaction `t : ObservedTransaction13` (aborted, non-Pool, or committed single-Pool-vault-step)
obeying `RuntimeTxExecutionModel` falls into `VaultProjectedNativeTxClass` for the derived `(dep, wit)`. -/
theorem tx_exhaustiveness_vault_projected
    (program_id vaultKey : solana_pubkey.Pubkey) (rentMin : Nat)
    (t : ObservedTransaction13)
    (hRt : RuntimeTxExecutionModel program_id vaultKey rentMin t) :
    ∃ dep wit, VaultProjectedNativeTxClass program_id vaultKey rentMin t dep wit := by
  cases hCom : t.1.committed with
  | false =>
    exact ⟨0, 0, .failedTx hCom (hRt.hRollback hCom) rfl rfl⟩
  | true =>
    by_cases hNo : txNoCallTo program_id t.1
    · exact ⟨0, 0, .outsideDonation hCom hNo hRt.hOutside rfl rfl⟩
    · obtain ⟨accounts, instruction_data, hOk, hEff⟩ := hRt.hPoolCall hCom hNo
      exact pool_call_exhaustiveness_vault_projected hRt.pkNe hRt.pkEq hRt.vecEmpty
        program_id vaultKey rentMin t accounts instruction_data hCom hOk hEff

/-- **Oracle-Aligned Transaction Exhaustiveness Theorem (R1–R5 + Pool Dispatch Exhaustiveness)**:
Every `(t, c)` obeying `RuntimeOracleTxExecutionModel` falls into `VaultProjectedOracleNativeTxClass`
for the derived `(dep, wit)`. -/
theorem tx_exhaustiveness_oracle_projected
    (H : Bytes → State)
    (program_id vaultKey : solana_pubkey.Pubkey) (rentMin : Nat)
    (t : ObservedTransaction13) (c : EntryContext)
    (hRt : RuntimeOracleTxExecutionModel H program_id vaultKey rentMin t c) :
    ∃ dep wit, VaultProjectedOracleNativeTxClass H program_id vaultKey rentMin t dep wit c := by
  cases hCom : t.1.committed with
  | false =>
    exact ⟨0, 0, .mk (.failedTx hCom (hRt.hRollback hCom) rfl rfl) (Or.inl rfl)⟩
  | true =>
    by_cases hNo : txNoCallTo program_id t.1
    · exact ⟨0, 0, .mk (.outsideDonation hCom hNo hRt.hOutside rfl rfl) (Or.inl rfl)⟩
    · obtain ⟨accounts, instruction_data, hOk, hEff, hCpi⟩ := hRt.hPoolCall hCom hNo
      obtain ⟨post, hEff⟩ := hEff
      obtain ⟨dep, wit, hCase⟩ :=
        process_instruction_native_vault_exhaustive hRt.pkNe hRt.vecEmpty program_id vaultKey
          accounts instruction_data hOk
      cases hCase with
      | nativeDeposit rent inputs master0 bump0 hMagic hRent hEntry hLoad hNat hMaster0 hVaultPda hDep hWit =>
        have hNatAll : ∀ inp,
            pair_forest.load_deposit_inputs_v1 program_id accounts instruction_data = .ok (.Ok inp) →
            vault.is_native_sol_identity_v1 inp.master.identity = .ok true := by
          intro inp hL
          have hEq := core.result.Result.Ok.inj (ok_inj (hL.symm.trans hLoad))
          rw [hEq]; exact hNat
        obtain ⟨inputs', master', plan1, infos, source_after, vault_after, _, hFwd, hM', hPda', _, _⟩ :=
          deposit_entrypoint_forward_run_layer1
            processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
            hRt.pkNe hRt.vecEmpty program_id accounts instruction_data rent () () hEntry hNatAll
        have hInEq : inputs' = inputs := by
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hL', _⟩ := hFwd
          exact core.result.Result.Ok.inj (ok_inj (hL'.symm.trans hLoad))
        subst inputs'
        have hMEq : master' = master0 := ok_inj (hM'.symm.trans hMaster0)
        rw [hMEq] at hPda'
        have hVK : plan1.vault = vaultKey := congrArg Prod.fst (ok_inj (hPda'.symm.trans hVaultPda))
        obtain ⟨hBeforeV, hAfterV⟩ :=
          hEff.hDepositSync rent inputs plan1 infos source_after vault_after hMagic hRent hFwd hVK
        exact ⟨dep, wit, .mk (.nativeDeposit
          processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
          hRt.pkNe hRt.vecEmpty accounts instruction_data rent () () inputs plan1 infos source_after
          vault_after hCom hEntry hFwd hVK hDep hWit hBeforeV hAfterV)
          (Or.inl hWit)⟩
      | nativeWithdraw clock rent inputs pub ma va da layout wp hMagic hClk hRent hEntry hLoad hM0 hNat
          hPub hIsW hNoFee hLay hWPlan hVIdx hDIdx hVK hTrW hDep hWit =>
        exact ⟨dep, wit, .mk (.nativeWithdraw
          processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
          pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1
          hRt.pkNe hRt.pkEq accounts instruction_data clock.slot rent () () () ()
          post inputs pub ma va da layout wp hCom hEff.hRow (hEff.hRentEq rent hRent)
          hEff.hBeforeSync hEntry hLoad hM0 hNat hPub hNoFee hLay hWPlan hVIdx hDIdx hVK hDep hWit
          (hEff.hWithdrawSync rent inputs ma va da layout wp hMagic hRent hLoad hM0 hNat hIsW hNoFee
            hLay hWPlan hVIdx hDIdx hTrW hVK))
          (Or.inr ⟨accounts, instruction_data, inputs, hCpi clock.slot rent hEntry, hLoad,
            Or.inl ⟨pub, hPub, Or.inl hWit⟩⟩)⟩
      | nativeTransferFee clock rent inputs pub ma va pa layout fp hMagic hClk hRent hEntry hLoad hM0 hNat
          hPub hNotW hFee hLay hFPlan hVIdx hPIdx hVK hTrF hDep hWit =>
        exact ⟨dep, wit, .mk (.nativeTransferFee
          processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
          pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1
          hRt.pkNe hRt.pkEq accounts instruction_data clock.slot rent () () () ()
          post inputs pub ma va pa layout fp hCom hEff.hRow (hEff.hRentEq rent hRent)
          hEff.hBeforeSync hEntry hLoad hM0 hNat hPub hNotW hFee hLay hFPlan hVIdx hPIdx hVK hDep hWit
          (hEff.hTransferFeeSync rent inputs ma va pa layout fp hMagic hRent hLoad hM0 hNat hNotW hFee
            hLay hFPlan hVIdx hPIdx hTrF hVK))
          (Or.inr ⟨accounts, instruction_data, inputs, hCpi clock.slot rent hEntry, hLoad,
            Or.inr ⟨pub, hPub, hWit⟩⟩)⟩
      | nativeWithdrawFee clock rent inputs pub ma va da pa layout wp fp hMagic hClk hRent hEntry hLoad hM0
          hNat hPub hIsW hFee hLay hWPlan hFPlan hVIdx hDIdx hPIdx hVK hTrW hTrF hDep hWit =>
        obtain ⟨hAlias, hAfterV⟩ :=
          hEff.hWithdrawFeeSync rent inputs ma va da pa layout wp fp hMagic hRent hLoad hM0 hNat
            hIsW hFee hLay hWPlan hFPlan hVIdx hDIdx hPIdx hTrW hTrF hVK
        exact ⟨dep, wit, .mk (.nativeWithdrawFee
          processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
          pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1
          hRt.pkNe hRt.pkEq accounts instruction_data clock.slot rent () () () ()
          post inputs pub ma va da pa layout wp fp hCom hEff.hRow (hEff.hRentEq rent hRent)
          hEff.hBeforeSync hEntry hLoad hM0 hNat hPub hIsW hFee hLay hWPlan hFPlan hVIdx hDIdx hPIdx
          hVK hAlias hDep hWit hAfterV)
          (Or.inr ⟨accounts, instruction_data, inputs, hCpi clock.slot rent hEntry, hLoad,
            Or.inl ⟨pub, hPub, Or.inr hWit⟩⟩)⟩
      | vaultDisjoint hDisj hDep hWit =>
        exact ⟨dep, wit, .mk (.nonVaultTx hCom (hEff.hDisjointPreserves hDisj) hDep hWit) (Or.inl hWit)⟩

/-! ## 4. Witness Backing & AFTER Corollaries of `native_debits_backed_unaided` -/

private theorem shadow_reply_eq_exh
    (V : EntryContext → Program Bytes State Bool) (R : EntryContext → Bool)
    (adv : Adversary Bytes State EntryContext) (H : Bytes → State)
    (n : Nat) (own full : Log Bytes State) (hist : List (EntryContext × Bool))
    (r : Submission Bytes State EntryContext Bool)
    (hr : r ∈ shadow V R adv H n own full hist) :
    r.reply = R r.context := by
  induction n generalizing own full hist with
  | zero => cases hr
  | succ n ih =>
    unfold shadow at hr
    simp only [List.mem_cons] at hr
    rcases hr with rfl | htail
    · rfl
    · exact ih _ _ _ htail

private theorem not_rustFails_extracts_exh
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (runs : List (Submission Bytes State EntryContext Bool))
    (coins : GSConcreteByteDecoderBank.RawCoins)
    (hno : ¬ AspisBlitzRustEmb.rustFails D d runs coins)
    (r : Submission Bytes State EntryContext Bool) (hr : r ∈ runs) (hacc : r.reply = true) :
    ∃ (decoded : R0P.Public AspisV8R15.ExactTowerBase.M31Exact) (w : Wspend),
      extractedWitness D d r coins = some w ∧
      SemanticPublicWire.parsePublic (callerImage d r.context).statement.pubBytes = some decoded ∧
      Rspend decoded w := by
  have hnot : ¬ AspisRR.RoundKSC2.nodeFails D (rustRunView d r) coins := fun hf =>
    hno ⟨r, hr, hf⟩
  unfold AspisRR.RoundKSC2.nodeFails at hnot
  have hview_acc : (view (rustRunView d r)).2.2 = true := hacc
  unfold extractedWitness
  cases hex : AspisRR.RoundKS83.extractWords (view (rustRunView d r)).2.1.1
      (AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D (view (rustRunView d r))) coins with
  | none => exact absurd ⟨hview_acc, hex⟩ hnot
  | some w =>
    obtain ⟨decoded, hdec, hrsp⟩ := AspisE2E.Verifier.extractWords_some_valid _ _ coins w hex
    exact ⟨decoded, w, rfl, hdec, hrsp⟩

/-- Per-step witness backing for `VaultProjectedOracleNativeTxClass` on any `(H, coins)` avoiding
`rustFails` (uses `E2ERequestCodecBridge.pool_encode_verifier_decode_eq` with ZERO contract rows). -/
theorem vault_projected_step_backed_of_not_rustFails
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (H : Bytes → State)
    (program_id vaultKey : solana_pubkey.Pubkey) (rentMin : Nat)
    (t : ObservedTransaction13) (dep wit : Nat)
    (runs : List (Submission Bytes State EntryContext Bool))
    (r : Submission Bytes State EntryContext Bool)
    (coins : GSConcreteByteDecoderBank.RawCoins)
    (hrMem : r ∈ runs)
    (hrRep : r.reply = rustVerdict H r.context)
    (hno : ¬ AspisBlitzRustEmb.rustFails D d runs coins)
    (hCls : VaultProjectedOracleNativeTxClass H program_id vaultKey rentMin t dep wit r.context) :
    NativeDebitBackedByWitness D d wit r coins := by
  rcases hCls with ⟨_, hZero | ⟨accounts, instruction_data, inputs, hCall, hLoad0, hKind⟩⟩
  · exact Or.inl hZero
  · obtain ⟨inputs', requestBytes, bytes, hLoad, hEnc, hDataVal, hStage⟩ := hCall
    have hInEq : inputs' = inputs := core.result.Result.Ok.inj (ok_inj (hLoad.symm.trans hLoad0))
    subst inputs'
    obtain ⟨hVerdict, _, hImg⟩ :=
      stage2_entry_ok_rustVerdict_true D d ContractAny H r.context bytes hStage
    have hAcc : r.reply = true := hrRep.trans hVerdict
    obtain ⟨decoded, w, hExt, hParse, hRspend⟩ :=
      not_rustFails_extracts_exh D d runs coins hno r hrMem hAcc
    obtain ⟨req_v, hDecV, hWithMatch, hTrMatch⟩ :=
      stage2_entry_verifier_witness H r.context (callerImage d r.context) bytes decoded w
        hStage hImg hParse hRspend
    have hReqMap := oracle_call_request_matches_pool inputs requestBytes r.context req_v
      hEnc hDataVal hDecV
    rcases hKind with ⟨pub_pool, hPubPool, hWitW⟩ | ⟨pub_pool, hPubPool, hWitF⟩
    · have hPubMap :
          AspisRefine.Payment.Codecs.poolPoolV1PairForestTerminalPaymentV1 req_v.public =
            .Withdrawal pub_pool := by
        have := congrArg
          AspisX2.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1.public
          hReqMap
        simpa [AspisRefine.Payment.Codecs.poolPoolV1PairForestTerminalRequestV1, hPubPool] using this
      cases hrv : req_v.public with
      | PrivateTransfer _ =>
        rw [hrv] at hPubMap
        simp [AspisRefine.Payment.Codecs.poolPoolV1PairForestTerminalPaymentV1] at hPubMap
      | Withdrawal p_v =>
        rw [hrv] at hPubMap
        simp only [AspisRefine.Payment.Codecs.poolPoolV1PairForestTerminalPaymentV1] at hPubMap
        have hp_eq : AspisRefine.Payment.Codecs.poolPoolV1WithdrawalPublicV1 p_v = pub_pool := by
          cases hPubMap; rfl
        have hm := hWithMatch p_v hrv
        have hamt : p_v.amount = pub_pool.amount := by rw [← hp_eq]; rfl
        have hfee : p_v.fee_amount = pub_pool.fee_amount := by rw [← hp_eq]; rfl
        refine Or.inr ⟨decoded, w, req_v, hExt, hParse, hDecV, Or.inl ⟨p_v, hrv, hm, ?_⟩⟩
        rcases hWitW with hW1 | hW2
        · left; rw [hW1, ← hamt]; exact hm.2.1.symm
        · right; rw [hW2, ← hamt, ← hfee, hm.2.1, hm.2.2.1]
    · have hPubMap :
          AspisRefine.Payment.Codecs.poolPoolV1PairForestTerminalPaymentV1 req_v.public =
            .PrivateTransfer pub_pool := by
        have := congrArg
          AspisX2.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1.public
          hReqMap
        simpa [AspisRefine.Payment.Codecs.poolPoolV1PairForestTerminalRequestV1, hPubPool] using this
      cases hrv : req_v.public with
      | Withdrawal _ =>
        rw [hrv] at hPubMap
        simp [AspisRefine.Payment.Codecs.poolPoolV1PairForestTerminalPaymentV1] at hPubMap
      | PrivateTransfer p_v =>
        rw [hrv] at hPubMap
        simp only [AspisRefine.Payment.Codecs.poolPoolV1PairForestTerminalPaymentV1] at hPubMap
        have hp_eq : AspisRefine.Payment.Codecs.poolPoolV1PrivateTransferPublicV1 p_v = pub_pool := by
          cases hPubMap; rfl
        have hm := hTrMatch p_v hrv
        have hfee : p_v.fee_amount = pub_pool.fee_amount := by rw [← hp_eq]; rfl
        refine Or.inr ⟨decoded, w, req_v, hExt, hParse, hDecV, Or.inr ⟨p_v, hrv, hm, ?_⟩⟩
        rw [hWitF, ← hfee]
        exact hm.2.1.symm

/-- Lift per-step exhaustiveness across a campaign `RuntimeCampaignModel`, deriving the
`deltas` list directly from `process_instruction_native_vault_exhaustive`. -/
private theorem campaign_exhaustiveness_list
    (H : Bytes → State)
    (program_id vaultKey : solana_pubkey.Pubkey) (rentMin : Nat)
    (ts : List ObservedTransaction13)
    (runs : List (Submission Bytes State EntryContext Bool))
    (hRt : RuntimeCampaignModel H program_id vaultKey rentMin ts runs) :
    ∃ deltas : List (Nat × Nat),
      deltas.length = ts.length ∧
      List.Forall₂ (fun t dw =>
        VaultProjectedNativeTxClass program_id vaultKey rentMin t dw.1 dw.2) ts deltas ∧
      List.Forall₂ (fun td r =>
        VaultProjectedOracleNativeTxClass H program_id vaultKey rentMin td.1 td.2.1 td.2.2 r.context)
        (ts.zip deltas) runs := by
  induction hRt with
  | nil => exact ⟨[], rfl, .nil, .nil⟩
  | @cons t r ts runs hHead hTail ih =>
    obtain ⟨d, w, hCls⟩ := tx_exhaustiveness_oracle_projected H program_id vaultKey rentMin t r.context hHead
    have hClsBase : VaultProjectedNativeTxClass program_id vaultKey rentMin t d w := by
      cases hCls with | mk hb _ => exact hb
    obtain ⟨deltas, hLen, hBase, hOrac⟩ := ih
    refine ⟨(d, w) :: deltas, by simp [hLen], .cons hClsBase hBase, .cons hCls hOrac⟩

private theorem forall₂_backed_of_exhausted
    {P : Nat → Submission Bytes State EntryContext Bool → Prop}
    {H : Bytes → State}
    {program_id vaultKey : solana_pubkey.Pubkey} {rentMin : Nat}
    {ts : List ObservedTransaction13} {deltas : List (Nat × Nat)}
    {runs : List (Submission Bytes State EntryContext Bool)}
    (hlen : deltas.length = ts.length)
    (hall : List.Forall₂ (fun td r =>
      VaultProjectedOracleNativeTxClass H program_id vaultKey rentMin td.1 td.2.1 td.2.2 r.context)
      (ts.zip deltas) runs)
    (hStep : ∀ t dep wit r, r ∈ runs →
      VaultProjectedOracleNativeTxClass H program_id vaultKey rentMin t dep wit r.context → P wit r) :
    List.Forall₂ (fun dw r => P dw.2 r) deltas runs := by
  have hgo : ∀ (ts' : List ObservedTransaction13) (deltas' : List (Nat × Nat))
      (runs' : List (Submission Bytes State EntryContext Bool)),
      deltas'.length = ts'.length →
      (∀ r ∈ runs', r ∈ runs) →
      List.Forall₂ (fun td r =>
        VaultProjectedOracleNativeTxClass H program_id vaultKey rentMin td.1 td.2.1 td.2.2 r.context)
        (ts'.zip deltas') runs' →
      List.Forall₂ (fun dw r => P dw.2 r) deltas' runs' := by
    intro ts'
    induction ts' with
    | nil =>
      intro deltas' runs' hlen' _ hall'
      cases deltas' with
      | nil => cases hall'; exact .nil
      | cons _ _ => simp at hlen'
    | cons t ts' ih =>
      intro deltas' runs' hlen' hsub hall'
      cases deltas' with
      | nil => simp at hlen'
      | cons dw deltas' =>
        cases runs' with
        | nil => cases hall'
        | cons r runs' =>
          cases hall' with
          | cons hhead htail =>
            exact .cons
              (hStep t dw.1 dw.2 r (hsub r (List.mem_cons_self ..)) hhead)
              (ih deltas' runs' (by simpa using hlen')
                (fun r' hr' => hsub r' (List.mem_cons_of_mem _ hr')) htail)
  exact hgo ts deltas runs hlen (fun _ hr => hr) hall

/-- **AFTER Corollary (Absorbed Bound `((Q : ℚ) + (k : ℚ)) / 2^100`)**:
Replaces the `NativeCampaignAligned` / `OracleNativeTxClass` class-membership hypothesis of
`AspisE2E.NativeJoin.native_debits_backed_unaided` (`E2ENativeDebitsJoin.lean:1145`) with our
proved Pool dispatch exhaustiveness theorem (`process_instruction_native_vault_exhaustive`) plus
the explicit, separate named Solana runtime hypotheses `RuntimeCampaignModel` (R1–R5 + SDK rows).

Derives the transaction-sequence `(deltas H)` directly from `AspisX2.processor.process_instruction`
(with ZERO class-membership assumption, ZERO whole-state `hAfter` falsehood, and ZERO unconstrained
`∀ layout` bug), concluding:
1. Deterministic physical Native SOL vault conservation (`NativeVaultShape`, `rentMin ≤ lamports`,
   `NativeAdditiveSolvencyConclusion`) on every oracle `H`;
2. Every debit in `(deltas H)` is backed by an accepted `AspisX1` proof whose public statement names
   that exact payout and by a valid extracted `SpendRelation.Rspend` witness, except with probability
   at most `((Q : ℚ) + (k : ℚ)) / (2 : ℚ) ^ 100`.

**Explicit scope limits**:
- Unaided adversary only (no honest-prover oracle and no honest users' proofs; redirect is F2).
- Single-Pool-vault-step transaction scope (Finding 2).
- Does NOT conclude "funds are safe", "no theft", or "no double spend" (M-F1-5 and M-F1-6 are open). -/
theorem native_debits_backed_unaided_exhausted
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (program_id vaultKey : solana_pubkey.Pubkey) (rentMin : Nat)
    (hRentPos : 0 < rentMin)
    (adv : Adversary Bytes State EntryContext) (k Q : Nat) (hk : 1 ≤ k)
    (budget : ∀ (H : Bytes → State) (V : EntryContext → Program Bytes State Bool),
      ownReads V id adv H k [] [] ≤ Q)
    (ts : (Bytes → State) → List ObservedTransaction13)
    (before after : (Bytes → State) → AspisX2.PhysicalAccountState)
    (hInitShape : ∀ H, NativeVaultShape program_id (before H vaultKey))
    (hInitRent : ∀ H, rentMin ≤ (before H vaultKey).copied_lamports.val)
    (hThread : ∀ H, Transactions13 (ts H) (before H) (after H))
    (hRuntime : ∀ H, RuntimeCampaignModel H program_id vaultKey rentMin
      (ts H) (campaignRuns D d adv k H))
    (g : Bytes → State) :
    ∃ deltas : (Bytes → State) → List (Nat × Nat),
      (∀ H, (deltas H).length = (ts H).length ∧
        List.Forall₂ (fun td r =>
          VaultProjectedOracleNativeTxClass H program_id vaultKey rentMin
            td.1 td.2.1 td.2.2 r.context) ((ts H).zip (deltas H)) (campaignRuns D d adv k H)) ∧
      (∀ H,
        NativeVaultShape program_id (after H vaultKey) ∧
        rentMin ≤ (after H vaultKey).copied_lamports.val ∧
        NativeAdditiveSolvencyConclusion vaultKey (deltas H) (before H) (after H)) ∧
      e2eNativeDebitsFailureMass D d program_id vaultKey rentMin adv k deltas before after g ≤
        ((Q : ℚ) + (k : ℚ)) / (2 : ℚ) ^ 100 := by
  have hEx : ∀ H, ∃ dl : List (Nat × Nat),
      dl.length = (ts H).length ∧
      List.Forall₂ (fun t dw =>
        VaultProjectedNativeTxClass program_id vaultKey rentMin t dw.1 dw.2) (ts H) dl ∧
      List.Forall₂ (fun td r =>
        VaultProjectedOracleNativeTxClass H program_id vaultKey rentMin td.1 td.2.1 td.2.2 r.context)
        ((ts H).zip dl) (campaignRuns D d adv k H) :=
    fun H => campaign_exhaustiveness_list H program_id vaultKey rentMin (ts H)
      (campaignRuns D d adv k H) (hRuntime H)
  let deltas : (Bytes → State) → List (Nat × Nat) := fun H => Classical.choose (hEx H)
  have hDeltasSpec : ∀ H,
      (deltas H).length = (ts H).length ∧
      List.Forall₂ (fun t dw =>
        VaultProjectedNativeTxClass program_id vaultKey rentMin t dw.1 dw.2) (ts H) (deltas H) ∧
      List.Forall₂ (fun td r =>
        VaultProjectedOracleNativeTxClass H program_id vaultKey rentMin td.1 td.2.1 td.2.2 r.context)
        ((ts H).zip (deltas H)) (campaignRuns D d adv k H) :=
    fun H => Classical.choose_spec (hEx H)
  have hDet : ∀ H,
      NativeVaultShape program_id (after H vaultKey) ∧
      rentMin ≤ (after H vaultKey).copied_lamports.val ∧
      NativeAdditiveSolvencyConclusion vaultKey (deltas H) (before H) (after H) := fun H =>
    vault_projected_sequence_solvency_additive program_id vaultKey rentMin (ts H) (deltas H)
      (before H) (after H) hRentPos (hInitShape H) (hInitRent H) (hThread H) (hDeltasSpec H).2.1
  have hLe : e2eNativeDebitsFailureMass D d program_id vaultKey rentMin adv k deltas before after g ≤
      AspisBlitzRustFinal.rustCampaignMass D d adv k g := by
    unfold e2eNativeDebitsFailureMass AspisBlitzRustFinal.rustCampaignMass rustCampaignMassF
    refine mean_mono fun h => mean_mono fun coins => ?_
    set H := extendWith (embDomainF AspisBlitzRustConvW15.callerFilter2 D d adv k) h g
    have hImp : e2eNativeDebitsBad D d program_id vaultKey rentMin adv k deltas before after H coins →
        AspisBlitzRustEmb.rustFails D d (campaignRuns D d adv k H) coins := by
      intro hBad
      by_contra hNo
      apply hBad
      obtain ⟨hShape, hRent, hAdd⟩ := hDet H
      refine ⟨hShape, hRent, hAdd, ?_⟩
      exact forall₂_backed_of_exhausted (hDeltasSpec H).1 (hDeltasSpec H).2.2
        fun t dep wit r hrMem hCls =>
          vault_projected_step_backed_of_not_rustFails D d ContractAny H program_id vaultKey
            rentMin t dep wit (campaignRuns D d adv k H) r coins hrMem
            (shadow_reply_eq_exh _ _ adv H k [] [] [] r hrMem) hNo hCls
    unfold indicator
    split_ifs with h1 h2
    · exact le_refl 1
    · exact absurd (hImp h1) h2
    · exact zero_le_one
    · exact le_refl 0
  exact ⟨deltas, fun H => ⟨(hDeltasSpec H).1, (hDeltasSpec H).2.2⟩, hDet,
    le_trans hLe (rust_campaign_soundness_strict_d4 D d ContractAny ContractReserve adv k Q hk budget g)⟩

/-- **AFTER Corollary (Unabsorbed Bound with Explicit `kappa (Q + k * 1111)`)**:
Identical to `native_debits_backed_unaided_exhausted`, quoting the unabsorbed bound directly from
`AspisBlitzRustClean.rust_campaign_soundness_final`. -/
theorem native_debits_backed_unaided_exhausted_with_kappa
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (program_id vaultKey : solana_pubkey.Pubkey) (rentMin : Nat)
    (hRentPos : 0 < rentMin)
    (adv : Adversary Bytes State EntryContext) (k Q : Nat) (hk : 1 ≤ k)
    (budget : ∀ (H : Bytes → State) (V : EntryContext → Program Bytes State Bool),
      ownReads V id adv H k [] [] ≤ Q)
    (ts : (Bytes → State) → List ObservedTransaction13)
    (before after : (Bytes → State) → AspisX2.PhysicalAccountState)
    (hInitShape : ∀ H, NativeVaultShape program_id (before H vaultKey))
    (hInitRent : ∀ H, rentMin ≤ (before H vaultKey).copied_lamports.val)
    (hThread : ∀ H, Transactions13 (ts H) (before H) (after H))
    (hRuntime : ∀ H, RuntimeCampaignModel H program_id vaultKey rentMin
      (ts H) (campaignRuns D d adv k H))
    (g : Bytes → State) :
    ∃ deltas : (Bytes → State) → List (Nat × Nat),
      (∀ H, (deltas H).length = (ts H).length ∧
        List.Forall₂ (fun td r =>
          VaultProjectedOracleNativeTxClass H program_id vaultKey rentMin
            td.1 td.2.1 td.2.2 r.context) ((ts H).zip (deltas H)) (campaignRuns D d adv k H)) ∧
      (∀ H,
        NativeVaultShape program_id (after H vaultKey) ∧
        rentMin ≤ (after H vaultKey).copied_lamports.val ∧
        NativeAdditiveSolvencyConclusion vaultKey (deltas H) (before H) (after H)) ∧
      e2eNativeDebitsFailureMass D d program_id vaultKey rentMin adv k deltas before after g ≤
        ((Q : ℚ) + (k : ℚ)) / (2 : ℚ) ^ 100 + BinCombinedMerkleCollision.kappa (Q + k * 1111) := by
  have hEx : ∀ H, ∃ dl : List (Nat × Nat),
      dl.length = (ts H).length ∧
      List.Forall₂ (fun t dw =>
        VaultProjectedNativeTxClass program_id vaultKey rentMin t dw.1 dw.2) (ts H) dl ∧
      List.Forall₂ (fun td r =>
        VaultProjectedOracleNativeTxClass H program_id vaultKey rentMin td.1 td.2.1 td.2.2 r.context)
        ((ts H).zip dl) (campaignRuns D d adv k H) :=
    fun H => campaign_exhaustiveness_list H program_id vaultKey rentMin (ts H)
      (campaignRuns D d adv k H) (hRuntime H)
  let deltas : (Bytes → State) → List (Nat × Nat) := fun H => Classical.choose (hEx H)
  have hDeltasSpec : ∀ H,
      (deltas H).length = (ts H).length ∧
      List.Forall₂ (fun t dw =>
        VaultProjectedNativeTxClass program_id vaultKey rentMin t dw.1 dw.2) (ts H) (deltas H) ∧
      List.Forall₂ (fun td r =>
        VaultProjectedOracleNativeTxClass H program_id vaultKey rentMin td.1 td.2.1 td.2.2 r.context)
        ((ts H).zip (deltas H)) (campaignRuns D d adv k H) :=
    fun H => Classical.choose_spec (hEx H)
  have hDet : ∀ H,
      NativeVaultShape program_id (after H vaultKey) ∧
      rentMin ≤ (after H vaultKey).copied_lamports.val ∧
      NativeAdditiveSolvencyConclusion vaultKey (deltas H) (before H) (after H) := fun H =>
    vault_projected_sequence_solvency_additive program_id vaultKey rentMin (ts H) (deltas H)
      (before H) (after H) hRentPos (hInitShape H) (hInitRent H) (hThread H) (hDeltasSpec H).2.1
  have hLe : e2eNativeDebitsFailureMass D d program_id vaultKey rentMin adv k deltas before after g ≤
      AspisBlitzRustFinal.rustCampaignMass D d adv k g := by
    unfold e2eNativeDebitsFailureMass AspisBlitzRustFinal.rustCampaignMass rustCampaignMassF
    refine mean_mono fun h => mean_mono fun coins => ?_
    set H := extendWith (embDomainF AspisBlitzRustConvW15.callerFilter2 D d adv k) h g
    have hImp : e2eNativeDebitsBad D d program_id vaultKey rentMin adv k deltas before after H coins →
        AspisBlitzRustEmb.rustFails D d (campaignRuns D d adv k H) coins := by
      intro hBad
      by_contra hNo
      apply hBad
      obtain ⟨hShape, hRent, hAdd⟩ := hDet H
      refine ⟨hShape, hRent, hAdd, ?_⟩
      exact forall₂_backed_of_exhausted (hDeltasSpec H).1 (hDeltasSpec H).2.2
        fun t dep wit r hrMem hCls =>
          vault_projected_step_backed_of_not_rustFails D d ContractAny H program_id vaultKey
            rentMin t dep wit (campaignRuns D d adv k H) r coins hrMem
            (shadow_reply_eq_exh _ _ adv H k [] [] [] r hrMem) hNo hCls
    unfold indicator
    split_ifs with h1 h2
    · exact le_refl 1
    · exact absurd (hImp h1) h2
    · exact zero_le_one
    · exact le_refl 0
  exact ⟨deltas, fun H => ⟨(hDeltasSpec H).1, (hDeltasSpec H).2.2⟩, hDet,
    le_trans hLe (AspisBlitzRustClean.rust_campaign_soundness_final D d ContractAny ContractReserve
      adv k Q hk budget g)⟩

#check @nativeObserved_withdraw_hAfter_unsatisfiable
#check @vault_projected_layer2_all_kinds_additive
#check @vault_projected_sequence_solvency_additive
#check @pool_call_exhaustiveness_vault_projected
#check @pool_call_vault_changed_exhaustiveness
#check @tx_exhaustiveness_vault_projected
#check @tx_exhaustiveness_oracle_projected
#check @native_debits_backed_unaided_exhausted
#check @native_debits_backed_unaided_exhausted_with_kappa

end AspisE2E.Exhaustiveness
end
