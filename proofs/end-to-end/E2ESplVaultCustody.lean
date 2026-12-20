import E2ESplGenesisBridge
import E2ETheoremAPayoutBinding
import AspisFeeSettlementV2

/-!
# E2ESplVaultCustody — SPL Vault Terminal Frames, Shape Preservation, Payout Characterization, and Payout Binding

Extends native-SOL vault custody (`E2EPortHRuntimeNPFrames`, `E2EPortHRuntimeNPShape`,
`E2EPortHRuntimeNPPublic`, `E2ETheoremAPayoutBinding`) to legacy SPL Token vaults:

1. **SPL fee settlement & plan helpers** (`spl_fee_settle_single_step`, `spl_plan_decimals_from_mint`,
   `spl_fee_after_withdrawal_spec`, `spl_fee_indices_values`, `spl_fee_plan_mint_decimals`):
   Connects `feeTrace32` on `.Spl fp` to `spl_settle_single_step` via precompiled
   `AspisRefine.Pool.FeeV2.fee_settlement_call`, ties both withdrawal and fee plans' `decimals` to
   the single mint account `accounts[token_start]`, and characterizes `plan_terminal_fee_after_withdrawal_v1`
   on the SPL branch.
2. **Unified terminal frame (`spl_terminal_frames`)**:
   Works for BOTH native-SOL (`is_native = true`) and SPL (`is_native = false`) committed `ASQ8`
   terminals: preserves every valid SPL vault's `copied_owner` and `copied_data` and authority
   `NotTokenMultisig` across `prepareTrace` (via `splSafe_prepare_terminal_marker` + narrowed
   `TokenCpiOwnerWriteRow` [SPL-R2] + narrowed `SplTokenProgramPoolCpiRow` [SPL-R3]) and
   `verifyTrace` (via `verifier_foldS`), frames every account at index `≥ layout.token_start`, and
   preserves every valid SPL vault identically and `NotTokenMultisig` across `terminalWrites32`
   (via `terminal_loaded_lane_owner`, `terminal_page_input_owner`, `marker_input_owner`,
   `terminal_log_ranges`, `WriteOwnAccountBoundsRow`, and adopted `rows.writeFrame`/`rows.writeBoundary`).
3. **Unified terminal shape preservation & debit-to-payout theorem (`spl_terminal_shape_and_debit`)**:
   For every committed `ASQ8` terminal (native SOL, SPL no-fee transfer, SPL other vault, SPL
   withdrawal, SPL transfer+fee, SPL withdrawal+fee):
   - Always preserves `SplVaultShape token sv root.post`.
   - Whenever `splVaultAmount (root.post sv.vaultKey) < splVaultAmount (root.pre sv.vaultKey)`,
     forces `is_native_sol_identity_v1 inputs.master.identity = .ok false` and `splPaid root sv inputs`
     (including SPL-F3 bindings `asset_mint = sv.mint` and `mint.decimals = decimals`, exact debit
     in `units * unit`, exact destination credit, and distinct fee-payout credit when `fee_amount ≠ 0`).
4. **Sequence preservation (`spl_root_preserves_shape`, `spl_sequence_preserves_shape`)**:
   Lifts `SplVaultShape` across arbitrary `Transactions13` sequences using adopted
   `FailedTransactionRow43` and `preprocess13`, `spl_nonterminal_preserves`,
   `spl_terminal_shape_and_debit`, and ADOPTED (owner, 20 Dec 2026) `NonPoolSplTokenCustodyRow` (SPL-R4) and
   `RootPdaNonSignerRow` (SPL-R5).
5. **M-F2-7 SPL payout binding (`BoundSplPayoutWitness`, `spl_payout_binding_of_debit`)** and
   **SPL failure events (`UnearnedSplPayout`, `TheoremA3BadCoreSpl`, `TheoremA3BadSpl`)**.

Zero `sorry`, zero `native_decide`, zero custom axioms.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
noncomputable section

namespace AspisE2E.Spl

open Classical
open Aeneas Aeneas.Std AspisX2
open AspisRefine AspisRefine.Stage2 AspisRefine.Semantic AspisRefine.Payment AspisRefine.Adapter
open AspisRefine.Payment.Codecs AspisRefine.Extension AspisRefine.PoolHash3
open AspisRefine.Pool AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30 AspisRefine.Pool.Combined32
open AspisRefine.Pool.Faithful31 AspisRefine.Pool.Faithful32 AspisRefine.Pool.InvocationEnv7
open AspisRefine.Pool.VaultConfig AspisRefine.Pool.VaultConfig.Handlers12 AspisRefine.Pool.VaultConfig.Write6
open AspisRefine.Pool.VaultConfig.Sequence13 AspisRefine.Pool.VaultConfig.Primitive3
open AspisRefine.Pool.VaultConfig.Split11 AspisRefine.Pool.VaultCons
open AspisRefine.Pool.VaultCons.Trace6 AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.Pool.FeeV2
open AspisRefine.NativeSol AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix43
open AspisRefine.State.Log5 AspisRefine.State.Fold8 AspisRefine.State.MarkerFold33
open AspisSequenceInvariants.NativeBounds32
open AspisR1 OraclePortStoredExperimentC4 SpendRelation
open FS FS2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisBlitzRustCampW2 AspisBlitzRustConv AspisBlitzRustConvW2 AspisBlitzRustConvW5
open AspisBlitzRustEmb AspisBlitzRustFinal AspisBlitzRustClean
open AspisE2E.Verifier AspisE2E.Custody AspisE2E.NativeJoin AspisE2E.CodecBridge
open AspisE2E.PoolPoseidonBridge AspisE2E.AsmGlue AspisE2E.AsmGlue.Custody
open AspisE2E.CheckpointRoots AspisE2E.CostK AspisE2E.FaithfulVaultEffect AspisE2E.FaithfulVaultEffect.PortS
open AspisE2E.PoolDispatch32 AspisE2E.PoolDispatch32.PortS AspisRefine.Pool.Combined32.PortS
open AspisRefine.Pool.InvocationEnv7.PortS AspisRefine.Pool.Combined30.PortS
open AspisRefine.Pool.VaultConfig.Write6.PortS AspisRefine.State.MarkerFold33.PortS
open AspisE2E.Exhaustiveness AspisE2E.Exhaustiveness.PortS AspisX2.PortS
open AspisE2E.PoolLedgerRefinement AspisE2E.PoolLedgerRefinement.PortS
open AspisE2E.Assembly.DS AspisE2E.Assembly.DS.PortS AspisE2E.Close
open AspisE2E.PortH AspisE2E.OracleRow AspisE2E.PortH.RuntimeNP AspisE2E.PortH.Night.Sha
open AspisE2E.PortH.G1 AspisE2E.PortH.G2 AspisE2E.PortH.G3 AspisE2E.PortH.M2
open AspisE2E.Sat3.Writes
open AspisE2E.TheoremA

attribute [local instance] Classical.propDecidable

local notation "solana" =>
  processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-! ## 1. SPL Fee Settlement, Mint Decimals, and Fee Reservation Helpers -/

private theorem usize_wrapping_add_small_spl (x y : Usize) (h : x.val + y.val < 2 ^ 32) :
    (Std.Usize.wrapping_add x y).val = x.val + y.val := by
  rw [Usize.wrapping_add_val_eq]
  apply Nat.mod_eq_of_lt
  have hSize : 2 ^ 32 ≤ UScalar.size .Usize := by
    simp only [UScalar.size_def, UScalarTy.numBits]
    rcases System.Platform.numBits_eq with hB | hB <;> simp [hB]
  omega

/-- Single SPL fee settlement step (`feeTrace32 ... (.Spl p)`) lifted through
`fee_settlement_call` and `spl_settle_single_step`. -/
theorem spl_fee_settle_single_step
    {pool token system : solana_pubkey.Pubkey}
    {execute : SignedCopyTwoSemantics}
    {u : InvocationPostState} {s : SignedInvocationPostState}
    {v : InvocationPostState} {w : WriteDataPostState}
    {lp : TransferLamportsPostState}
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (copyTwoFrame : AspisContracts.RuntimeCpi.poolFrame execute s)
    (hSplCpi : SplTokenProgramPoolCpiRow pool token system u s)
    (accounts : Slice solana_account_info.AccountInfo)
    (masterAcc : solana_account_info.AccountInfo) (start : Usize) (withdrawal : Bool)
    (p : vault.LegacyWithdrawalTransferPlanV1)
    (hTokProg : p.instruction.program_id = token)
    (hTag12 : p.instruction.data.slice.val.head? = some 12#u8)
    (hMeta0 : metaKey1 p.instruction 0 = some p.vault)
    (hOnlyWr : ∀ k, instructionWritable p.instruction k → k = p.vault ∨ k = p.destination)
    (st : PhysicalAccountState)
    (rIn rOut : processor.SolanaPoolCpiRuntimeV1)
    (lIn lOut : List (Entry32 processor.SolanaPoolCpiRuntimeV1))
    (hFee : feeTrace32 solana rIn accounts masterAcc start withdrawal (.Spl p) lIn =
      .ok ((.Ok (), rOut), lOut))
    (hReadback : SignedCopyTwoCpiReadbackRow32 execute u s v w lp st lOut)
    (hExecMatch : ∀ ix infos seeds i1 i2 res,
      processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_signed_copy_two_v1
        rIn ix infos seeds i1 i2 = .ok (res, rOut) →
      execute ix infos seeds i1 i2 = .ok res) :
    let stIn := fold32 u s v w lp st lIn
    let stOut := fold32 u s v w lp st lOut
    (∀ sv, SplVaultSpecValid pool token system sv → SplVaultShape pool token system sv stIn →
      SplVaultShape pool token system sv stOut ∧
      (sv.vaultKey ≠ p.vault → splVaultAmount (stIn sv.vaultKey) ≤ splVaultAmount (stOut sv.vaultKey))) ∧
    splVaultAmount (stOut p.vault) = p.vault_after.val ∧
    splVaultAmount (stOut p.destination) = p.destination_after.val ∧
    (∃ dp, vault.parse_legacy_token_account_v1 (stOut p.destination).copied_data.deref = .ok (.Ok dp) ∧
      dp.mint = p.mint) ∧
    (∀ k, k ≠ p.vault → k ≠ p.destination → stOut k = stIn k) := by
  dsimp only [feeTrace32] at hFee
  obtain ⟨log30, hFee30, hOutEq⟩ := liftTrace30_inv _ lIn lOut _ hFee
  unfold feeTrace at hFee30
  obtain ⟨calls, hFeeLogged, hLog30Eq⟩ := collect_inv _ Entry.pool [] log30 _ rOut hFee30
  simp only [List.nil_append] at hLog30Eq
  obtain ⟨feeTokens, hCallW⟩ :=
    fee_settlement_call (logged solana) (rIn, []) (rOut, calls) accounts masterAcc start withdrawal p hFeeLogged
  have hSet32 : settleTrace32 solana rIn feeTokens masterAcc 0#usize (some (.Spl p)) lIn =
      .ok ((.Ok (), rOut), lOut) := by
    unfold settleTrace32 liftTrace30 settleTrace collect
    simp [hCallW, hLog30Eq, hOutEq]
  exact spl_settle_single_step eqRow clone copyTwoFrame hSplCpi feeTokens masterAcc 0#usize p
    hTokProg hTag12 hMeta0 hOnlyWr st rIn rOut lIn lOut hSet32 hReadback hExecMatch

private theorem array5_idx_spl {α : Type} (a0 a1 a2 a3 a4 : α) :
    (Array.make 5#usize [a0, a1, a2, a3, a4]).index_usize 0#usize = .ok a0 ∧
    (Array.make 5#usize [a0, a1, a2, a3, a4]).index_usize 1#usize = .ok a1 ∧
    (Array.make 5#usize [a0, a1, a2, a3, a4]).index_usize 2#usize = .ok a2 ∧
    (Array.make 5#usize [a0, a1, a2, a3, a4]).index_usize 3#usize = .ok a3 ∧
    (Array.make 5#usize [a0, a1, a2, a3, a4]).index_usize 4#usize = .ok a4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [Array.index_usize, Array.make]

private theorem try_branch_ok_spl {α ε : Type} {r : core.result.Result α ε} {v : α}
    (h : core.result.Result.Insts.CoreOpsTry.branch r = .ok (.Continue v)) : r = .Ok v := by
  cases r with
  | Ok a =>
    unfold core.result.Result.Insts.CoreOpsTry.branch at h
    cases core.ops.control_flow.ControlFlow.Continue.inj (Result.ok_injective h)
    rfl
  | Err _ =>
    unfold core.result.Result.Insts.CoreOpsTry.branch at h
    cases Result.ok_injective h

/-- Extract the mint account at index 0 of `tokens`, tie `p.decimals` to
`vault.parse_legacy_mint_v1 (cells m0.data)`, prove `p.mint = m0.key`, prove
`Pubkey.new_from_array identity.asset_mint = .ok p.mint` (SPL-F3), and prove that
the parsed vault at index 1 has `vp.mint = p.mint`. -/
theorem spl_plan_decimals_from_mint
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    {cells : PoolCellBytes}
    (hBorrow : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cells)
    (program masterKey destination : solana_pubkey.Pubkey)
    (identity : aspis_statement.pool_v1.format.PoolIdentityV1)
    (tokens : Slice solana_account_info.AccountInfo) (units : U32)
    (hints : Option vault.VaultBumpHintsV1)
    (p : vault.LegacyWithdrawalTransferPlanV1)
    (h : vault.plan_legacy_withdrawal_transfer_from_identity_v1 program masterKey identity
      tokens destination units hints = .ok (.Ok p)) :
    ∃ (m0 v0 : solana_account_info.AccountInfo) (ms : vault.LegacyMintV1) (vp : vault.LegacyTokenAccountV1),
      Slice.index_usize tokens 0#usize = .ok m0 ∧
      Slice.index_usize tokens 1#usize = .ok v0 ∧
      vault.parse_legacy_mint_v1 (cells m0.data) = .ok (.Ok ms) ∧
      ms.decimals = p.decimals ∧
      p.mint = m0.key ∧
      solana_pubkey.Pubkey.new_from_array identity.asset_mint = .ok p.mint ∧
      vault.parse_legacy_token_account_v1 (cells v0.data) = .ok (.Ok vp) ∧
      vp.mint = p.mint := by
  unfold vault.plan_legacy_withdrawal_transfer_from_identity_v1 at h
  obtain ⟨⟨res, back⟩, hf, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  dsimp only [Aeneas.Std.uncurry] at h
  cases res with
  | Err _ => simp at h
  | Ok five =>
    obtain ⟨m0, v0, d0, a0, t0, hm0, hv0, hd0, ha0, ht0, _, _⟩ :=
      withdrawal_five_values eqRow tokens five back hf
    subst five
    obtain ⟨hi0, hi1, hi2, hi3, hi4⟩ := array5_idx_spl m0 v0 d0 a0 t0
    dsimp only at h
    rw [hi0, bind_ok, hi1, bind_ok, hi2, bind_ok, hi3, bind_ok, hi4, bind_ok] at h
    accepted_steps h
    all_goals
      have hM : ∃ (gm rm sm : _)
          (rmRes : core.result.Result vault.LegacyMintV1 solana_program_error.ProgramError)
          (ms : vault.LegacyMintV1)
          (gv rv sv1 : _)
          (rvRes : core.result.Result vault.LegacyTokenAccountV1 solana_program_error.ProgramError)
          (vp : vault.LegacyTokenAccountV1)
          (em : solana_pubkey.Pubkey) (bMk bVm : Bool)
          (da1 : U64) (bump1 : U8),
          solana_pubkey.Pubkey.new_from_array identity.asset_mint = .ok em ∧
          solana_account_info.AccountInfo.try_borrow_data m0 = .ok (.Ok gm, rm) ∧
          core.cell.Ref.Insts.CoreOpsDerefDeref.deref gm = .ok sm ∧
          vault.parse_legacy_mint_v1 sm = .ok rmRes ∧
          core.result.Result.Insts.CoreOpsTry.branch rmRes = .ok (.Continue ms) ∧
          solana_account_info.AccountInfo.try_borrow_data v0 = .ok (.Ok gv, rv) ∧
          core.cell.Ref.Insts.CoreOpsDerefDeref.deref gv = .ok sv1 ∧
          vault.parse_legacy_token_account_v1 sv1 = .ok rvRes ∧
          core.result.Result.Insts.CoreOpsTry.branch rvRes = .ok (.Continue vp) ∧
          core.cmp.PartialEq.ne.trait_default solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey m0.key em = .ok bMk ∧
          ¬ bMk = true ∧
          core.cmp.PartialEq.ne.trait_default solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey vp.mint em = .ok bVm ∧
          ¬ bVm = true ∧
          vault.withdrawal_plan_from_checked_values_v1 m0.key v0.key d0.key a0.key units vp.amount da1 ms.decimals bump1 = .ok (.Ok p) :=
        ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
          by assumption, by assumption, by assumption, by assumption, by assumption,
          by assumption, by assumption, by assumption, by assumption,
          by assumption, by assumption, by assumption, by assumption, by assumption⟩
      obtain ⟨gm, rm, sm, rmRes, ms, gv, rv, sv1, rvRes, vp, em, bMk, bVm, da1, bump1,
        hEm, hBg, hDg, hPm, hBrm, hBgv, hDgv, hPv, hBrv, hMkNe, hMkF, hVmNe, hVmF, hChk⟩ := hM
      have hSm : sm = cells m0.data := hBorrow m0 gm rm sm hBg hDg
      have hSv1 : sv1 = cells v0.data := hBorrow v0 gv rv sv1 hBgv hDgv
      rw [try_branch_ok_spl hBrm, hSm] at hPm
      rw [try_branch_ok_spl hBrv, hSv1] at hPv
      obtain ⟨_, _, hPM, _, _, _, _, _, _, _, _, hDec⟩ :=
        checked_plan_values m0.key v0.key d0.key a0.key units vp.amount da1 ms.decimals bump1 p hChk
      have hMkEq : m0.key = em := key_eq_of_ne_false eqRow m0.key em (by rw [← Bool.eq_false_iff.mpr hMkF]; exact hMkNe)
      have hVmEq : vp.mint = em := key_eq_of_ne_false eqRow vp.mint em (by rw [← Bool.eq_false_iff.mpr hVmF]; exact hVmNe)
      exact ⟨m0, v0, ms, vp, hm0, hv0, hPm, hDec.symm, hPM,
        by rw [hPM, hMkEq]; exact hEm, hPv, by rw [hPM, hMkEq]; exact hVmEq⟩

/-- Pure byte lemma: `vault.parse_legacy_token_account_v1` extracts `mint` solely from bytes `[0..32]`. -/
private theorem parse_token_mint_of_take32 (s1 s2 : Slice U8) (p1 p2 : vault.LegacyTokenAccountV1)
    (h1 : vault.parse_legacy_token_account_v1 s1 = .ok (.Ok p1))
    (h2 : vault.parse_legacy_token_account_v1 s2 = .ok (.Ok p2))
    (hTake : s1.val.take 32 = s2.val.take 32) : p1.mint = p2.mint := by
  have hMintBytes : ∀ (s : Slice U8) (p : vault.LegacyTokenAccountV1),
      vault.parse_legacy_token_account_v1 s = .ok (.Ok p) →
      ∃ arr : Array U8 32#usize, arr.val = s.val.take 32 ∧ solana_pubkey.Pubkey.new_from_array arr = .ok p.mint := by
    intro s p hp
    have hLen : s.val.length = 165 := token_parse_length s p hp
    unfold vault.parse_legacy_token_account_v1 at hp
    accepted_steps hp
    all_goals
      have hEq := core.result.Result.Ok.inj (Result.ok_injective hp)
      subst hEq
      have hM : ∃ (sl : Slice U8)
          (rA : core.result.Result (Array U8 32#usize) solana_program_error.ProgramError)
          (arr : Array U8 32#usize),
          core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) s
            { start := vault.TOKEN_ACCOUNT_MINT_OFFSET, «end» := vault.TOKEN_ACCOUNT_AUTHORITY_OFFSET } = .ok sl ∧
          vault.token_array 32#usize sl = .ok rA ∧
          core.result.Result.Insts.CoreOpsTry.branch rA = .ok (.Continue arr) ∧
          solana_pubkey.Pubkey.new_from_array arr = .ok _ :=
        ⟨_, _, _, by assumption, by assumption, by assumption, by assumption⟩
      obtain ⟨sl, rA, arr, hSl, hTokA, hBrA, hNew⟩ := hM
      rw [try_branch_ok_spl hBrA] at hTokA
      have hSlVal : sl.val = s.val.take 32 := by
        simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice.index,
          vault.TOKEN_ACCOUNT_MINT_OFFSET, vault.TOKEN_ACCOUNT_AUTHORITY_OFFSET] at hSl
        split at hSl
        · have heq := Result.ok_injective hSl
          simpa [Slice.val, Slice.from, List.slice, Data.ListN.ListN.from_to_inverse] using congrArg Slice.val heq.symm
        · exact False.elim (by simp at hSl)
      have hArrVal : arr.val = sl.val := by
        unfold vault.token_array at hTokA
        simp only [core.array.TryFromArrayCopySlice.try_from, core.result.Result.map_err] at hTokA
        split at hTokA
        · simp only [bind_tc_eq, bind_ok] at hTokA
          have he := core.result.Result.Ok.inj (Result.ok_injective hTokA)
          rw [← he]; simp [Array.from_val]
        · simp only [bind_tc_eq, bind_ok] at hTokA
          obtain ⟨_, _, hErr⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hTokA
          cases Result.ok_injective hErr
      exact ⟨arr, hArrVal.trans hSlVal, hNew⟩
  obtain ⟨a1, ha1, hn1⟩ := hMintBytes s1 p1 h1
  obtain ⟨a2, ha2, hn2⟩ := hMintBytes s2 p2 h2
  have hArrEq : a1 = a2 := by
    apply Aeneas.Std.Array.ext
    exact ha1.trans (hTake.trans ha2.symm)
  subst hArrEq
  exact Result.ok_injective (hn1.symm.trans hn2)

/-- Any live state satisfying `SplVaultShape pool token system sv st` has parsed mint equal to `sv.mint`. -/
theorem splVaultShape_mint_eq {pool token system : solana_pubkey.Pubkey} {sv : SplVaultSpec}
    {st : PhysicalAccountState} {vp : vault.LegacyTokenAccountV1}
    (hValid : SplVaultSpecValid pool token system sv) (hShape : SplVaultShape pool token system sv st)
    (hParse : vault.parse_legacy_token_account_v1 (st sv.vaultKey).copied_data.deref = .ok (.Ok vp)) :
    vp.mint = sv.mint := by
  obtain ⟨_, _, v0, hP0, hM0, _, _⟩ := hValid.1
  have hLenA : (st sv.vaultKey).copied_data.deref.val.length = 165 := token_parse_length _ vp hParse
  have hLen0 : sv.initial.copied_data.deref.val.length = 165 := token_parse_length _ v0 hP0
  have hCust := congrArg Prod.snd hShape.2.1
  dsimp only [custodyConfigurationBytes] at hCust
  rw [List.append_assoc, List.append_assoc] at hCust
  have hTake64 : (st sv.vaultKey).copied_data.deref.val.take 64 = sv.initial.copied_data.deref.val.take 64 := by
    have hL1 : ((st sv.vaultKey).copied_data.deref.val.take 64).length = 64 := by rw [List.length_take]; omega
    have hL2 : (sv.initial.copied_data.deref.val.take 64).length = 64 := by rw [List.length_take]; omega
    have hT := congrArg (List.take 64) hCust
    rw [List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega),
        List.take_take, List.take_take] at hT
    simpa using hT
  have hTake32 : (st sv.vaultKey).copied_data.deref.val.take 32 = sv.initial.copied_data.deref.val.take 32 := by
    have := congrArg (List.take 32) hTake64
    simpa [List.take_take] using this
  exact (parse_token_mint_of_take32 _ _ vp v0 hParse hP0 hTake32).trans hM0

/-- Exact index values of `pair_forest.terminal_fee_account_indices_v1 start withdrawal`. -/
theorem spl_fee_indices_values (start : Usize) (withdrawal : Bool)
    (idxs : Array Usize 5#usize) (i0 i1 i2 : Usize)
    (hSmall : start.val + 5 < 2 ^ 32)
    (hIdxs : pair_forest.terminal_fee_account_indices_v1 start withdrawal = .ok idxs)
    (h0 : Aeneas.Std.Array.index_usize idxs 0#usize = .ok i0)
    (h1 : Aeneas.Std.Array.index_usize idxs 1#usize = .ok i1)
    (h2 : Aeneas.Std.Array.index_usize idxs 2#usize = .ok i2) :
    i0 = start ∧ i1.val = start.val + 1 ∧ i2.val = start.val + (if withdrawal then 5 else 4) := by
  unfold pair_forest.terminal_fee_account_indices_v1 at hIdxs
  cases withdrawal with
  | false =>
    simp only [core.convert.num.FromUsizeBool.from, Bool.false_eq_true, ↓reduceIte, Aeneas.Std.lift, bind_ok] at hIdxs
    have hIdxs' : idxs = Array.make 5#usize
        [start, Std.Usize.wrapping_add start 1#usize,
         Std.Usize.wrapping_add (Std.Usize.wrapping_add start 4#usize) 0#usize,
         Std.Usize.wrapping_add (Std.Usize.wrapping_add start 2#usize) 0#usize,
         Std.Usize.wrapping_add (Std.Usize.wrapping_add start 3#usize) 0#usize] :=
      (Result.ok_injective hIdxs).symm
    subst hIdxs'
    obtain ⟨a0, a1, a2, _, _⟩ := array5_idx_spl start (Std.Usize.wrapping_add start 1#usize)
      (Std.Usize.wrapping_add (Std.Usize.wrapping_add start 4#usize) 0#usize)
      (Std.Usize.wrapping_add (Std.Usize.wrapping_add start 2#usize) 0#usize)
      (Std.Usize.wrapping_add (Std.Usize.wrapping_add start 3#usize) 0#usize)
    have e0 := Result.ok_injective (h0.symm.trans a0)
    have e1 := Result.ok_injective (h1.symm.trans a1)
    have e2 := Result.ok_injective (h2.symm.trans a2)
    subst i0; subst i1; subst i2
    have w1 := usize_wrapping_add_small_spl start 1#usize (by change start.val + 1 < 2 ^ 32; omega)
    have w4 := usize_wrapping_add_small_spl start 4#usize (by change start.val + 4 < 2 ^ 32; omega)
    have w40 := usize_wrapping_add_small_spl (Std.Usize.wrapping_add start 4#usize) 0#usize
      (by rw [w4]; change start.val + 4 + 0 < 2 ^ 32; omega)
    exact ⟨rfl, w1, by rw [w40, w4]; simp⟩
  | true =>
    simp only [core.convert.num.FromUsizeBool.from, ↓reduceIte, Aeneas.Std.lift, bind_ok] at hIdxs
    have hIdxs' : idxs = Array.make 5#usize
        [start, Std.Usize.wrapping_add start 1#usize,
         Std.Usize.wrapping_add (Std.Usize.wrapping_add start 4#usize) 1#usize,
         Std.Usize.wrapping_add (Std.Usize.wrapping_add start 2#usize) 1#usize,
         Std.Usize.wrapping_add (Std.Usize.wrapping_add start 3#usize) 1#usize] :=
      (Result.ok_injective hIdxs).symm
    subst hIdxs'
    obtain ⟨a0, a1, a2, _, _⟩ := array5_idx_spl start (Std.Usize.wrapping_add start 1#usize)
      (Std.Usize.wrapping_add (Std.Usize.wrapping_add start 4#usize) 1#usize)
      (Std.Usize.wrapping_add (Std.Usize.wrapping_add start 2#usize) 1#usize)
      (Std.Usize.wrapping_add (Std.Usize.wrapping_add start 3#usize) 1#usize)
    have e0 := Result.ok_injective (h0.symm.trans a0)
    have e1 := Result.ok_injective (h1.symm.trans a1)
    have e2 := Result.ok_injective (h2.symm.trans a2)
    subst i0; subst i1; subst i2
    have w1 := usize_wrapping_add_small_spl start 1#usize (by change start.val + 1 < 2 ^ 32; omega)
    have w4 := usize_wrapping_add_small_spl start 4#usize (by change start.val + 4 < 2 ^ 32; omega)
    have w41 := usize_wrapping_add_small_spl (Std.Usize.wrapping_add start 4#usize) 1#usize
      (by rw [w4]; change start.val + 4 + 1 < 2 ^ 32; omega)
    exact ⟨rfl, w1, by rw [w41, w4]; simp⟩

private theorem checked_sub_eq_spl (x y z : U64) (h : U64.checked_sub x y = some z) :
    z.val + y.val = x.val := by
  have hs := U64.checked_sub_bv_spec x y
  rw [h] at hs
  omega

/-- Full characterization of `plan_terminal_fee_after_withdrawal_v1` when it returns `some (.Spl fp)`:
preserves every non-vault-balance field of `raw` from `plan_terminal_fee_v1`, and proves exact
withdrawal-then-fee balance reservation. -/
theorem spl_fee_after_withdrawal_spec
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (masterAcc : solana_account_info.AccountInfo)
    (master : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1)
    (request : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
    (start : Usize) (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (withdrawal has_fee is_native : Bool)
    (plan : Option pair_forest.TerminalWithdrawalPlanV1)
    (fp : vault.LegacyWithdrawalTransferPlanV1) (rent : solana_rent.Rent)
    (h : pair_forest.plan_terminal_fee_after_withdrawal_v1 program accounts masterAcc master request
      start hints withdrawal has_fee is_native plan rent = .ok (.Ok (some (.Spl fp)))) :
    has_fee = true ∧ is_native = false ∧
    ∃ raw : vault.LegacyWithdrawalTransferPlanV1,
      pair_forest.plan_terminal_fee_v1 program accounts masterAcc master request start hints
        withdrawal false rent = .ok (.Ok (.Spl raw)) ∧
      fp.mint = raw.mint ∧ fp.vault = raw.vault ∧ fp.destination = raw.destination ∧
      fp.authority = raw.authority ∧ fp.decimals = raw.decimals ∧ fp.amount = raw.amount ∧
      fp.destination_before = raw.destination_before ∧
      fp.destination_after = raw.destination_after ∧
      fp.instruction = raw.instruction ∧
      (match plan with
       | none => fp = raw
       | some (.Spl wp) =>
           fp.vault_before.val + wp.amount.val = raw.vault_before.val ∧
           fp.vault_after.val + fp.amount.val = fp.vault_before.val
       | some (.Native _) => fp = raw) := by
  unfold pair_forest.plan_terminal_fee_after_withdrawal_v1 at h
  cases has_fee with
  | false => simp at h
  | true =>
    simp only [↓reduceIte] at h
    obtain ⟨feeRes, hFee, hfa⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
    cases feeRes with
    | Err _ =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hfa
    | Ok rawTp =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.lift, bind_ok] at hfa
      cases plan with
      | none =>
        have hEq := Option.some.inj (core.result.Result.Ok.inj (Result.ok_injective hfa))
        subst hEq
        have hNotNat := fee_plan_not_native_of_spl _ _ _ _ _ _ _ _ _ _ _ hFee
        subst hNotNat
        exact ⟨rfl, rfl, fp, hFee, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      | some wTp =>
        cases rawTp with
        | Native np =>
          cases wTp with
          | Spl _ =>
            have hEq := Option.some.inj (core.result.Result.Ok.inj (Result.ok_injective hfa))
            cases hEq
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
        | Spl raw =>
          have hNotNat := fee_plan_not_native_of_spl _ _ _ _ _ _ _ _ _ _ _ hFee
          subst hNotNat
          cases wTp with
          | Native _ =>
            have hEq := Option.some.inj (core.result.Result.Ok.inj (Result.ok_injective hfa))
            cases hEq
            exact ⟨rfl, rfl, fp, hFee, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          | Spl wp =>
            cases hs : U64.checked_sub raw.vault_before wp.amount with
            | none => simp only [hs] at hfa; accepted_steps hfa
            | some vb =>
              simp only [hs] at hfa
              cases ht : U64.checked_sub vb raw.amount with
              | none => simp only [ht] at hfa; accepted_steps hfa
              | some va =>
                simp only [ht] at hfa
                have hEq := pair_forest.TerminalWithdrawalPlanV1.Spl.inj
                  (Option.some.inj (core.result.Result.Ok.inj (Result.ok_injective hfa)))
                cases hEq
                exact ⟨rfl, rfl, raw, hFee, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                  checked_sub_eq_spl _ _ _ hs, checked_sub_eq_spl _ _ _ ht⟩

/-- Unpack `plan_terminal_fee_v1` mint decimals and `asset_mint` binding (SPL-F3) at `accounts[start]`. -/
theorem spl_fee_plan_mint_decimals
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    {cells : PoolCellBytes}
    (hBorrow : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cells)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (masterAcc : solana_account_info.AccountInfo)
    (master : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1)
    (request : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
    (start : Usize) (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (withdrawal : Bool) (rent : solana_rent.Rent)
    (fp : vault.LegacyWithdrawalTransferPlanV1)
    (hSmall : start.val + 5 < 2 ^ 32)
    (h : pair_forest.plan_terminal_fee_v1 program accounts masterAcc master request start hints
      withdrawal false rent = .ok (.Ok (.Spl fp))) :
    ∃ (ma va : solana_account_info.AccountInfo) (ms : vault.LegacyMintV1) (vp : vault.LegacyTokenAccountV1),
      Slice.index_usize accounts start = .ok ma ∧
      Slice.index_usize accounts (Std.Usize.wrapping_add start 1#usize) = .ok va ∧
      vault.parse_legacy_mint_v1 (cells ma.data) = .ok (.Ok ms) ∧
      ms.decimals = fp.decimals ∧
      fp.mint = ma.key ∧
      solana_pubkey.Pubkey.new_from_array master.identity.asset_mint = .ok fp.mint ∧
      vault.parse_legacy_token_account_v1 (cells va.data) = .ok (.Ok vp) ∧
      vp.mint = fp.mint := by
  unfold pair_forest.plan_terminal_fee_v1 at h
  simp only [Bool.false_eq_true, ↓reduceIte, Aeneas.Std.lift, bind_ok] at h
  accepted_steps h
  all_goals
    have hEq := pair_forest.TerminalWithdrawalPlanV1.Spl.inj (core.result.Result.Ok.inj (Result.ok_injective h))
    have hId : ∃ (p' : _)
        (rId : core.result.Result vault.LegacyWithdrawalTransferPlanV1 solana_program_error.ProgramError)
        (c0 c1 c2 c3 c4 pk fa vh b0 b1 a0 a1 i0 i1 idxs : _),
        p' = fp ∧
        pair_forest.terminal_fee_account_indices_v1 start withdrawal = .ok idxs ∧
        Aeneas.Std.Array.index_usize idxs 0#usize = .ok i0 ∧
        Aeneas.Std.Array.index_usize idxs 1#usize = .ok i1 ∧
        Slice.index_usize accounts i0 = .ok a0 ∧
        Slice.index_usize accounts i1 = .ok a1 ∧
        solana_account_info.AccountInfo.Insts.CoreCloneClone.clone a0 = .ok (c0, b0) ∧
        solana_account_info.AccountInfo.Insts.CoreCloneClone.clone a1 = .ok (c1, b1) ∧
        vault.plan_legacy_withdrawal_transfer_from_identity_v1 program masterAcc.key master.identity
          (Array.to_slice (Array.make 5#usize [c0, c1, c2, c3, c4])) pk fa (some vh) = .ok rId ∧
        core.result.Result.Insts.CoreOpsTry.branch rId = .ok (.Continue p') :=
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hEq,
        by assumption, by assumption, by assumption, by assumption, by assumption,
        by assumption, by assumption, by assumption, by assumption⟩
    obtain ⟨p', rId, c0, c1, c2, c3, c4, pk, fa, vh, b0, b1, a0, a1, i0, i1, idxs,
      rfl, hIdxs, hAi0, hAi1, hSa0, hSa1, hCl0, hCl1, hId, hBrId⟩ := hId
    rw [try_branch_ok_spl hBrId] at hId
    obtain ⟨m0, v0, ms, vp, hm0, hv0, hPm, hDec, hMintK, hAssetMint, hPv, hVpMint⟩ :=
      spl_plan_decimals_from_mint eqRow hBorrow program masterAcc.key pk master.identity _ fa (some vh) p' hId
    have hSlice0 : Slice.index_usize (Array.to_slice (Array.make 5#usize [c0, c1, c2, c3, c4])) 0#usize = .ok c0 := by
      simp [Array.to_slice, Array.make_val, Slice.index_usize, Slice.from_val]
    have hSlice1 : Slice.index_usize (Array.to_slice (Array.make 5#usize [c0, c1, c2, c3, c4])) 1#usize = .ok c1 := by
      simp [Array.to_slice, Array.make_val, Slice.index_usize, Slice.from_val]
    have hmEq : m0 = c0 := Result.ok_injective (hm0.symm.trans hSlice0); subst m0
    have hvEq : v0 = c1 := Result.ok_injective (hv0.symm.trans hSlice1); subst v0
    have hClEq0 : c0 = a0 := clone a0 c0 b0 hCl0; subst c0
    have hClEq1 : c1 = a1 := clone a1 c1 b1 hCl1; subst c1
    have hAi2 : ∃ i2, Aeneas.Std.Array.index_usize idxs 2#usize = .ok i2 :=
      ⟨idxs.val[2]'(by simp), by simp [Array.index_usize]⟩
    obtain ⟨i2, hi2⟩ := hAi2
    have hIdxVals := spl_fee_indices_values start withdrawal idxs i0 i1 i2 hSmall hIdxs hAi0 hAi1 hi2
    have hI0Eq : i0 = start := hIdxVals.1
    have hI1Eq : i1 = Std.Usize.wrapping_add start 1#usize :=
      UScalar.eq_of_val_eq (by rw [hIdxVals.2.1, usize_wrapping_add_small_spl start 1#usize (by change start.val + 1 < 2 ^ 32; omega)]; rfl)
    subst i0; subst i1
    exact ⟨a0, a1, ms, vp, hSa0, hSa1, hPm, hDec, hMintK, hAssetMint, hPv, hVpMint⟩

/-! ## 2. Unified Terminal Frame Lemma (Native SOL + SPL) -/

private theorem writesOnly_append_cust {R : Type} {a b : List (Entry R)}
    (ha : WritesOnly a) (hb : WritesOnly b) : WritesOnly (a ++ b) := by
  intro e he
  rcases List.mem_append.mp he with h | h
  · exact ha e h
  · exact hb e h

private theorem rootWrites_writesOnly_cust {R : Type}
    (page : solana_account_info.AccountInfo) (pw : pair_forest.RootPageWriteV1)
    (l0 out : List (Entry R))
    (h : rootWrites page pw l0 = .ok (.Ok (), out)) (h0 : WritesOnly l0) :
    WritesOnly out := by
  cases pw <;> unfold rootWrites write emit at h <;> trace_steps h
  all_goals
    try casesm* Unit
    have he := Result.ok_injective h; cases he
    repeat' apply writesOnly_append_cust
    all_goals first | exact h0 | simp [WritesOnly]

private theorem result_do_bind_ok_inv {α β : Type} {x : Result α} {f : α → Result β} {y : β}
    (h : (do let a ← x; f a) = .ok y) : ∃ a, x = .ok a ∧ f a = .ok y :=
  AspisRefine.Pool.bind_ok_inv x f y h

private theorem terminalWrites_writesOnly_cust {R : Type}
    (accounts : Slice solana_account_info.AccountInfo)
    (layout : pair_forest.PairForestSpendLayoutV1)
    (lane : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1)
    (verified : pair_forest.TerminalVerifiedV1) (image : Array U8 208#usize)
    (created : Option Usize) (out : List (Entry R))
    (h : terminalWrites accounts layout lane verified image created [] = .ok (.Ok (), out)) :
    WritesOnly out := by
  unfold terminalWrites write emit at h
  simp only [pair_forest_dispatch.AuthenticatedPairForestResultV1.impl.value] at h
  trace_steps h
  all_goals
    try casesm* Unit
    obtain ⟨⟨r4, l1⟩, hR4, h⟩ := result_do_bind_ok_inv h
    cases r4 with
    | Err _ =>
      dsimp only [plain] at h
      obtain ⟨a', ha', h⟩ := result_do_bind_ok_inv h
      cases (Result.ok_injective ha').trans (Prod.mk.inj (Result.ok_injective h)).1
    | Ok u =>
      cases u
      dsimp only [StateT.bind, plain, Aeneas.Std.lift] at h
      obtain ⟨⟨s3, l2⟩, hs3, h⟩ := result_do_bind_ok_inv h
      obtain ⟨_, _, hpair⟩ := result_do_bind_ok_inv hs3
      have hl2 : l2 = l1 := (Prod.mk.inj (Result.ok_injective hpair)).2.symm
      subst l2
      obtain ⟨rM, _, h⟩ := result_do_bind_ok_inv h
      have he := Prod.mk.inj (Result.ok_injective h)
      rw [← he.2]
      apply writesOnly_append_cust
      · exact rootWrites_writesOnly_cust _ _ _ _ hR4 (by simp [WritesOnly])
      · simp [WritesOnly]

/-! ### `terminalWrites` Frame Helper -/

private theorem terminal_writes_frame_spl
    {u : InvocationPostState} {s : SignedInvocationPostState}
    {v : InvocationPostState} {w : WriteDataPostState}
    {lamportPost : TransferLamportsPostState}
    (writeFrame : AspisContracts.AccountWriteBoundary.poolFrame12 w)
    (accounts : Slice solana_account_info.AccountInfo)
    (layout : pair_forest.PairForestSpendLayoutV1)
    (lane : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1)
    (verified : pair_forest.TerminalVerifiedV1)
    (image : Array U8 208#usize) (created : Option Usize)
    (l4 out : List (Entry32 processor.SolanaPoolCpiRuntimeV1))
    (hW : terminalWrites32 accounts layout lane verified image created l4 = .ok (.Ok (), out))
    (st : PhysicalAccountState) (key : solana_pubkey.Pubkey)
    (hExcl : ∀ (la pa ma : solana_account_info.AccountInfo) (pi : Usize),
      Slice.index_usize accounts 2#usize = .ok la →
      (pi.val = 3 ∨ pi.val = 4) →
      Slice.index_usize accounts pi = .ok pa →
      Slice.index_usize accounts layout.marker_index = .ok ma →
      la.key ≠ key ∧ pa.key ≠ key ∧ ma.key ≠ key)
    (hPageIdx : ∀ (la : solana_account_info.AccountInfo) (pi : Usize) (pw : pair_forest.RootPageWriteV1) (pe : error.PoolV1ProgramError),
      Slice.index_usize accounts 2#usize = .ok la →
      ∀ pv, pair_forest_dispatch.AuthenticatedPairForestResultV1.impl.value verified.authenticated = .ok pv →
      pair_forest.terminal_page_write_v1 layout.page la.key lane.tree.root pv.verified_afterstate = .ok (pi, pw, pe) →
      pi.val = 3 ∨ pi.val = 4) :
    fold32 u s v w lamportPost st out key = fold32 u s v w lamportPost st l4 key := by
  obtain ⟨w30, hW30, hOutEq⟩ := liftTrace30_inv _ l4 out _ hW
  rw [hOutEq, fold32_append, fold32_map_liftEntry30]
  obtain ⟨la, pa, ma, pi, pw, pe, _, _, _, _, hla, hpa, hma, hpw, _, _, _, _, _, _, _, _, _, _, hFold, _⟩ :=
    terminalWrites_fold u s v w (fold32 u s v w lamportPost st l4) accounts layout lane verified image created [] w30 hW30
  obtain ⟨hl, hp, hm⟩ := hExcl la pa ma pi hla (hPageIdx la pi pw pe hla _ rfl hpw) hpa hma
  rw [hFold, terminalWritePost, writeFrame _ _ _ _ _ _ hm]
  cases pw <;> simp only [rootPagePost, writeFrame _ _ _ _ _ _ hp, writeFrame _ _ _ _ _ _ hl] <;> rfl

/-- Helper: `Slice.index_usize` of a range sub-slice `[start, end)`. -/
private theorem range_slice_index_spl
    (accounts tokens : Slice solana_account_info.AccountInfo)
    (start stop i : Usize) (acc : solana_account_info.AccountInfo)
    (hRange : core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeUsizeSlice solana_account_info.AccountInfo) accounts
      { start := start, «end» := stop } = .ok tokens)
    (hIdx : Slice.index_usize tokens i = .ok acc)
    (hSmall : start.val + i.val < 2 ^ 32) :
    Slice.index_usize accounts (Std.Usize.wrapping_add start i) = .ok acc := by
  simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice.index] at hRange
  split at hRange
  · rename_i hCond
    have hTokEq := (Result.ok_injective hRange).symm
    subst tokens
    have hStartLe : start.val ≤ stop.val := hCond.1
    have hStopLe : stop.val ≤ accounts.val.length := hCond.2
    have hListLen : (accounts.val.slice start.val stop.val).length = stop.val - start.val := by
      simp only [List.slice, List.length_take, List.length_drop]; omega
    simp only [Slice.index_usize] at hIdx ⊢
    cases hQ : (Slice.from (accounts.val.slice start.val stop.val) (by
        have hM : accounts.val.length ≤ Usize.max := accounts.property; omega))[i]? with
    | none => rw [hQ] at hIdx; exact False.elim (by have := congrArg Result.match hIdx; simp at this)
    | some x =>
      rw [hQ] at hIdx
      have hXEq : x = acc := Result.ok_injective hIdx
      subst hXEq
      have hGetOpt : (accounts.val.slice start.val stop.val)[i.val]? = some x := by
        simpa [Slice.getElem?_Usize_eq, Slice.from_val] using hQ
      have hiLt : i.val < (accounts.val.slice start.val stop.val).length := by
        by_contra hGe
        rw [List.getElem?_eq_none (Nat.le_of_not_lt hGe)] at hGetOpt
        cases hGetOpt
      have hAddVal := usize_wrapping_add_small_spl start i hSmall
      have hInB : (Std.Usize.wrapping_add start i).val < accounts.val.length := by omega
      have hGet : accounts.val[(Std.Usize.wrapping_add start i).val]? = some x := by
        rw [List.getElem?_eq_getElem hInB]
        rw [List.getElem?_eq_getElem hiLt] at hGetOpt
        have hValEq := Option.some.inj hGetOpt
        rw [← hValEq]
        congr 1
        simp only [List.slice, List.getElem_take, List.getElem_drop]
        congr 1
      have hAccQ : accounts[Std.Usize.wrapping_add start i]? = some x := by
        simpa [Slice.getElem?_Usize_eq] using hGet
      rw [hAccQ]
  · exact False.elim (by have := congrArg Result.match hRange; simp at this)

/-- **Unified Terminal Frame Theorem (`spl_terminal_frames`)**:
For EVERY committed `ASQ8` terminal root (native SOL or SPL), decomposes the log into
`(l1, l2, l3, l4, log)` and proves:
1. For every `i ≥ layout.token_start` with `accounts[i] = a`: `st2 a.key = root.pre a.key` and
   `root.post a.key = st4 a.key`.
2. For every valid live SPL vault `sv` (`SplVaultShape token sv root.pre`):
   `(st2 sv.vaultKey).copied_owner = (root.pre sv.vaultKey).copied_owner`,
   `(st2 sv.vaultKey).copied_data = (root.pre sv.vaultKey).copied_data`,
   `NotTokenMultisig token (st2 sv.authority)`, and
   `root.post sv.vaultKey = st4 sv.vaultKey`.
3. For every key `k`: `NotTokenMultisig token (st4 k) → NotTokenMultisig token (root.post k)`.
4. `unique`: all account keys in `accounts` are pairwise distinct. -/
theorem spl_terminal_frames {sp : TerminalSpec}
    {pool token system : solana_pubkey.Pubkey}
    {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    (rows : DoubleSpendRowsE2ES sp pool token system cellBytes cellLamports)
    (hTokOwner : TokenCpiOwnerWriteRow pool token system rows.unsigned rows.signed)
    (hSplCpi : SplTokenProgramPoolCpiRow pool token system rows.unsigned rows.signed)
    (env : InvocationSyscalls7)
    (accounts : Slice solana_account_info.AccountInfo)
    (instruction_data : Slice U8) (root : Execution21)
    (hSucc : root.RootSuccess)
    (hProc : (processAt7V sp.host) env pool accounts instruction_data = .ok (.Ok ()))
    (hFaith : RuntimeFaithfulPool33S (sp := sp) env pool accounts instruction_data
      rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost root)
    (hRow : ∀ log, processTraceAt7S (sp := sp) env pool accounts instruction_data [] = .ok (.Ok (), log) →
      AspisE2E.Sat3.Writes.WriteOwnAccountBoundsRow rows.unsigned rows.signed rows.verifier
        rows.writePost rows.lamportPost accounts root.pre log)
    (hEntryOwner : EntryOwner8 accounts root.pre)
    (hTake : instruction_data.val.take 4 = [65#u8, 83#u8, 81#u8, 56#u8]) :
    ∃ (rent : solana_rent.Rent) (inputs : pair_forest.TerminalInputsV1)
      (masterAcc : solana_account_info.AccountInfo) (is_native : Bool)
      (layout : pair_forest.PairForestSpendLayoutV1)
      (plan feePlan : Option pair_forest.TerminalWithdrawalPlanV1)
      (r1 r2 : processor.SolanaPoolCpiRuntimeV1)
      (l2 l3 l4 log : List (Entry32 processor.SolanaPoolCpiRuntimeV1)),
      processTraceAt7S sp env pool accounts instruction_data [] = .ok (.Ok (), log) ∧
      root.post = fold32 rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost root.pre log ∧
      pair_forest.load_terminal_inputs_v1 pool accounts instruction_data = .ok (.Ok inputs) ∧
      Slice.index_usize accounts 0#usize = .ok masterAcc ∧
      vault.is_native_sol_identity_v1 inputs.master.identity = .ok is_native ∧
      pair_forest.plan_pair_forest_spend_layout_v1 pool accounts inputs.lane
        inputs.withdrawal inputs.has_fee is_native inputs.hints = .ok (.Ok layout) ∧
      pair_forest.plan_terminal_withdrawal_v1 pool accounts masterAcc
        inputs.master inputs.request layout.token_start inputs.hints is_native rent = .ok (.Ok plan) ∧
      pair_forest.plan_terminal_fee_after_withdrawal_v1 pool accounts masterAcc
        inputs.master inputs.request layout.token_start inputs.hints inputs.withdrawal
        inputs.has_fee is_native plan rent = .ok (.Ok feePlan) ∧
      settleTrace32 solana r1 accounts masterAcc layout.token_start plan l2 =
        .ok ((.Ok (), r2), l3) ∧
      (match feePlan with
       | none => r2 = () ∧ l3 = l4
       | some fp => feeTrace32 solana r2 accounts masterAcc layout.token_start inputs.withdrawal fp l3 =
           .ok ((.Ok (), ()), l4)) ∧
      (∃ tail, log = l4 ++ tail) ∧
      (∃ tail3, l4 = l3 ++ tail3) ∧
      (∀ (i : Usize) a, layout.token_start.val ≤ i.val → Slice.index_usize accounts i = .ok a →
        fold32 rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost root.pre l2 a.key = root.pre a.key ∧
        root.post a.key = fold32 rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost root.pre l4 a.key) ∧
      (∀ sv, SplVaultSpecValid pool token system sv → SplVaultShape pool token system sv root.pre →
        (fold32 rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost root.pre l2 sv.vaultKey).copied_owner =
          (root.pre sv.vaultKey).copied_owner ∧
        (fold32 rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost root.pre l2 sv.vaultKey).copied_data =
          (root.pre sv.vaultKey).copied_data ∧
        SafeAuthorityOwner pool token system (fold32 rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost root.pre l2 sv.authority) ∧
        root.post sv.vaultKey =
          fold32 rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost root.pre l4 sv.vaultKey) ∧
      (∀ k, SafeAuthorityOwner pool token system (fold32 rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost root.pre l4 k) →
        SafeAuthorityOwner pool token system (root.post k)) ∧
      (∀ i j x y, Slice.index_usize accounts i = .ok x →
        Slice.index_usize accounts j = .ok y → i.val ≠ j.val → x.key ≠ y.key) ∧
      layout.token_start.val + 5 < 2 ^ 32 := by
  have hMagic := asq8_magic hTake
  -- Extract `load_terminal_inputs_v1 = .ok (.Ok inputs0)` from `hProc` + `hTake` so the first 3 branches close cleanly.
  have hLoad0 : ∃ inputs0, pair_forest.load_terminal_inputs_v1 pool accounts instruction_data = .ok (.Ok inputs0) := by
    obtain ⟨clock0, rent0, rt0, _, _, hTerm0⟩ :=
      processAt7V_terminal_of_magic _ env pool accounts instruction_data hProc hTake
    cases rt0
    have hWith0 := (terminal_v1_to_with_hostS (sp := sp)) solana pool accounts instruction_data clock0.slot rent0 () () hTerm0
    rcases terminal_handler_cases_exhaustive solana sp.host pool pool accounts instruction_data clock0.slot rent0 () () () () hWith0 with
      ⟨inp, _, _, _, _, _, _, hL, _⟩ | ⟨inp, _, _, _, _, _, _, hL, _⟩ |
      ⟨inp, _, _, _, _, _, _, _, _, hL, _⟩ | ⟨inp, _, _, hL, _⟩ |
      ⟨inp, _, _, hL, _⟩ | ⟨inp, _, _, hL, _⟩ <;>
    exact ⟨inp, hL⟩
  obtain ⟨inputs0, hLoadEx⟩ := hLoad0
  rcases processAt7_dispatch_faithful_f16S (sp := sp) env pool accounts instruction_data
      rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost root hProc hFaith with
    ⟨r, _, _, _, _, hPl, _, _⟩ | ⟨r, _, _, _, _, hPl, _, _⟩ |
    ⟨r, _, _, _, _, hPl, _, _⟩ | ⟨clock, rent, log, _, hRent, hRun, hLog, _⟩
  · exact absurd hLoadEx (AspisE2E.PoolDispatch32.initialize_load_terminal_ne solana pool accounts instruction_data r () () hPl inputs0)
  · exact absurd hLoadEx (AspisE2E.PoolDispatch32.checkpoint_load_terminal_ne solana pool accounts instruction_data r () () hPl inputs0)
  · exact absurd hLoadEx (AspisE2E.PoolDispatch32.deposit_load_terminal_ne solana pool accounts instruction_data r () () hPl inputs0)
  have hEnd : root.post = fold32 rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost root.pre log :=
    hFaith hSucc log hLog
  obtain ⟨inputs, layout, ready, plan, feePlan, created, r1, r2, verified, host1, masterAcc, image,
    l1, l2, l3, l4, hLoad, hp32, hv32, hMaster, hs32, hf32, _, hw32⟩ :=
    (run32_stagesS (sp := sp)) solana pool accounts instruction_data clock.slot rent () () log hRun
  obtain ⟨l1_30, hp30, hl1_eq⟩ := liftTrace30_inv _ [] l1 _ hp32
  simp only [List.nil_append] at hl1_eq
  unfold prepareTrace at hp30
  obtain ⟨pre, hprep, hl1_30⟩ := collect_inv _ Entry.pool [] l1_30 _ r1 hp30
  simp only [List.nil_append] at hl1_30
  obtain ⟨masterP, isNatP, ma, payer, sysAcc, planned, hMasterP, hNatP, hma, hpayer, _, hPlanW, hmake⟩ :=
    prepare_terminal_creation_exact (logged solana) pool accounts inputs rent ((), []) (r1, pre)
      layout ready plan feePlan created hprep
  obtain ⟨masterP2, isNatP2, hMasterP2, hNatP2, _, hPlanF⟩ :=
    prepare_terminal_plans_exact (logged solana) pool accounts inputs rent ((), []) (r1, pre)
      layout ready plan feePlan created hprep
  obtain ⟨isNatL, hNatL, hLay⟩ :=
    prepare_layout_call (logged solana) pool accounts inputs rent ((), []) (r1, pre)
      layout ready plan feePlan created hprep
  have : isNatP = isNatL := Result.ok_injective (hNatP.symm.trans hNatL); subst isNatP
  have : isNatP2 = isNatL := Result.ok_injective (hNatP2.symm.trans hNatL); subst isNatP2
  have : masterP = masterAcc := Result.ok_injective (hMasterP.symm.trans hMaster); subst masterP
  have : masterP2 = masterAcc := Result.ok_injective (hMasterP2.symm.trans hMaster); subst masterP2
  obtain ⟨hUnique, hMk, hPk, hTok, _⟩ :=
    spend_layout_checks pool accounts inputs.lane inputs.withdrawal inputs.has_fee isNatL inputs.hints layout hLay
  have unique : ∀ i j x y, Slice.index_usize accounts i = .ok x →
      Slice.index_usize accounts j = .ok y → i.val ≠ j.val → x.key ≠ y.key :=
    fun i j x y hx hy hne => unique_accounts_disjoint rows.eqRow accounts hUnique i j x y
      (fun he => hne (congrArg UScalar.val he)) hx hy
  have hL1Frame : ∀ k', k' ≠ payer.key → k' ≠ ma.key →
      fold32 rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost root.pre l1 k' = root.pre k' := by
    intro k' hp hm
    rw [hl1_eq, hl1_30, fold32_map_liftEntry30]
    exact marker_log_frame rows.clone rows.createMeta rows.allocateMeta rows.assignMeta rows.transferMeta
      rows.createExecute rows.createBoundary rows.signed rows.unsigned rows.unsignedFrame rows.signedFrame
      rows.createFrame rows.verifier rows.writePost root.pre () r1 pre pool masterAcc ma payer sysAcc
      (terminalMarkerSeeds inputs) planned ready rent created hmake k' hp hm
  obtain ⟨l2_30, hv30, hl2_eq⟩ := liftTrace30_inv _ l1 l2 _ hv32
  have hL2Eq : fold32 rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost root.pre l2 =
      fold32 rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost root.pre l1 := by
    rw [hl2_eq, fold32_append, fold32_map_liftEntry30]
    exact (verifier_foldS (sp := sp)) rows.metas (verifierInvocation rows.VerifierAccepts rows.response)
      rows.verifierBoundary rows.unsigned rows.signed rows.verifier rows.writePost rows.verifierFrame
      (fold32 rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost root.pre l1)
      pool accounts inputs layout clock.slot () host1 verified [] l2_30 hv30
  have hPreSafe : SplSafeCallLog pool token system pre :=
    splSafe_prepare_terminal_marker solana accounts inputs rent ((), []) _ (r1, pre) hprep .nil
  have hTail4 : ∃ tail, log = l4 ++ tail := by
    obtain ⟨w30, _, hOutEq⟩ := liftTrace30_inv _ l4 log _ hw32
    exact ⟨w30.map liftEntry30, hOutEq⟩
  have hTail3 : ∃ tail3, l4 = l3 ++ tail3 := by
    cases feePlan with
    | none => exact ⟨[], by simp [hf32.2]⟩
    | some fp =>
      cases fp with
      | Spl p =>
        dsimp only [feeTrace32] at hf32
        obtain ⟨f30, _, hEq4⟩ := liftTrace30_inv _ l3 l4 _ hf32
        exact ⟨f30.map liftEntry30, hEq4⟩
      | Native np =>
        unfold feeTrace32 transferLamports32 emit32 at hf32
        cases hWdr : inputs.withdrawal <;> rw [hWdr] at hf32
        · simp only [Bool.false_eq_true, ↓reduceIte, Aeneas.Std.lift, MonadLift.monadLift, liftM,
            MonadLiftT.monadLift, plain32, Bind.bind, StateT.bind, bind_ok] at hf32
          obtain ⟨⟨ai, _⟩, hai, hf32⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hf32
          obtain ⟨ai', _, hEq1⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hai
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hEq1)
          obtain ⟨⟨ai1, _⟩, hai1, hf32⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hf32
          obtain ⟨ai1', _, hEq2⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hai1
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hEq2)
          obtain ⟨⟨res, _⟩, hres, hf32⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hf32
          obtain ⟨r', _, hEq3⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hres
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hEq3)
          have hEq := (Prod.mk.inj (Result.ok_injective hf32)).2
          exact ⟨[.TRANSFER_LAMPORTS ai' ai1' np.amount r'], hEq.symm⟩
        · simp only [↓reduceIte, Aeneas.Std.lift, MonadLift.monadLift, liftM,
            MonadLiftT.monadLift, plain32, Bind.bind, StateT.bind, bind_ok] at hf32
          obtain ⟨⟨ai, _⟩, hai, hf32⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hf32
          obtain ⟨ai', _, hEq1⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hai
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hEq1)
          obtain ⟨⟨ai1, _⟩, hai1, hf32⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hf32
          obtain ⟨ai1', _, hEq2⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hai1
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hEq2)
          obtain ⟨⟨res, _⟩, hres, hf32⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hf32
          obtain ⟨r', _, hEq3⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hres
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hEq3)
          have hEq := (Prod.mk.inj (Result.ok_injective hf32)).2
          exact ⟨[.TRANSFER_LAMPORTS ai' ai1' np.amount r'], hEq.symm⟩
  -- Owner facts for `la` (index 2), `pa` (index 3 or 4), and `ma` (`marker_index`):
  obtain ⟨markerInput, markerPrep, markerPosition, markerClassified⟩ :=
    AspisRefine.State.prepare_has_classifier (logged solana) pool accounts inputs rent ((), []) (r1, pre)
      layout ready plan feePlan created hprep
  have markerOwner := marker_input_owner rows.eqRow pool system markerInput markerPrep rows.systemId markerClassified
  obtain ⟨pageInput, pagePosition, pageOwner⟩ :=
    terminal_page_input_owner rows.eqRow pool accounts inputs.lane inputs.withdrawal inputs.has_fee isNatL inputs.hints layout hLay
  obtain ⟨laneInput, lanePosition, laneOwner⟩ :=
    terminal_loaded_lane_owner rows.eqRow pool accounts instruction_data inputs hLoad
  have hSysNeTok : system ≠ token := rows.builders.2.2.2.2.2.2.2 system token rows.systemId rows.tokenId
  refine ⟨rent, inputs, masterAcc, isNatL, layout, plan, feePlan, r1, r2, l2, l3, l4, log,
    hLog, hEnd, hLoad, hMaster, hNatL, hLay, hPlanW, hPlanF, hs32, ?_, hTail4, hTail3, ?_, ?_, ?_, unique, ?_⟩
  · cases feePlan <;> exact hf32
  · intro i a hi ha
    constructor
    · rw [hL2Eq]
      exact hL1Frame _ (unique _ _ a payer ha hpayer (by omega)) (unique _ _ a ma ha hma (by omega))
    · rw [hEnd]
      exact terminal_writes_frame_spl rows.writeFrame accounts layout inputs.lane verified image created l4 log hw32
        root.pre a.key
        (fun la pa ma' pi hla hpi hpa hma' =>
          ⟨unique _ _ la a hla ha (by change (2 : Nat) ≠ i.val; omega),
           unique _ _ pa a hpa ha (by omega), unique _ _ ma' a hma' ha (by omega)⟩)
        (fun la pi pw pe _ _ _ htp =>
          (terminal_page_index_source pool accounts inputs.lane inputs.withdrawal inputs.has_fee
            isNatL inputs.hints layout hLay la.key _ pi pw pe htp).1)
  · intro sv hValid hShape
    have hPreEq := fold_splSafeCallLog_preserves (v := rows.verifier) (w := rows.writePost) rows.systemId rows.tokenId rows.hPoolNeTok rows.builders
      hTokOwner hSplCpi sv hValid pre hPreSafe root.pre hShape
    have hL1Eq : (fold32 rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost root.pre l1 sv.vaultKey).copied_owner =
          (root.pre sv.vaultKey).copied_owner ∧
        (fold32 rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost root.pre l1 sv.vaultKey).copied_data =
          (root.pre sv.vaultKey).copied_data ∧
        SafeAuthorityOwner pool token system (fold32 rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost root.pre l1 sv.authority) := by
      rw [hl1_eq, hl1_30, fold32_map_liftEntry30]
      exact hPreEq
    refine ⟨by rw [hL2Eq]; exact hL1Eq.1, by rw [hL2Eq]; exact hL1Eq.2.1, by rw [hL2Eq]; exact hL1Eq.2.2, ?_⟩
    rw [hEnd]
    -- `la`, `pa`, `ma` are Pool- or System-owned, whereas `sv.vaultKey` is `token`-owned.
    obtain ⟨w30, hW30, hOutEq⟩ := liftTrace30_inv _ l4 log _ hw32
    rw [hOutEq, fold32_append, fold32_map_liftEntry30]
    obtain ⟨la, pa, ma', pi, pw, pe, _, _, _, _, hla, hpa, hma', hpw, _, _, _, _, _, _, _, _, _, _, hFold, _⟩ :=
      terminalWrites_fold rows.unsigned rows.signed rows.verifier rows.writePost
        (fold32 rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost root.pre l4)
        accounts layout inputs.lane verified image created [] w30 hW30
    have hLaEq : laneInput = la := Result.ok_injective (lanePosition.symm.trans hla)
    have hLaOwn : la.owner = pool := by rw [← hLaEq]; exact laneOwner
    have hSel := terminal_page_selected_index layout la.key inputs.lane.tree.root
      verified.authenticated.value.verified_afterstate pi pw pe hpw
    have hPaPos : Slice.index_usize accounts pi = .ok pageInput := by rw [hSel]; exact pagePosition
    have hPaEq : pageInput = pa := Result.ok_injective (hPaPos.symm.trans hpa)
    have hPaOwn : pa.owner = pool := by rw [← hPaEq]; exact pageOwner
    have hMaEq : markerInput = ma' := Result.ok_injective (markerPosition.symm.trans hma')
    have hMaOwn : ma'.owner = pool ∨ ma'.owner = system := by rw [← hMaEq]; exact markerOwner
    have hNeLa : la.key ≠ sv.vaultKey := fun hEq => by
      have hO := hEntryOwner 2#usize la hla
      rw [hEq, hShape.1, hLaOwn] at hO
      exact rows.hPoolNeTok hO
    have hNePa : pa.key ≠ sv.vaultKey := fun hEq => by
      have hO := hEntryOwner pi pa hpa
      rw [hEq, hShape.1, hPaOwn] at hO
      exact rows.hPoolNeTok hO
    have hNeMa : ma'.key ≠ sv.vaultKey := fun hEq => by
      have hO := hEntryOwner layout.marker_index ma' hma'
      rw [hEq, hShape.1] at hO
      rcases hMaOwn with hP | hS
      · rw [hP] at hO; exact rows.hPoolNeTok hO
      · rw [hS] at hO; exact hSysNeTok hO
    rw [hFold, terminalWritePost, rows.writeFrame _ _ _ _ _ _ hNeMa]
    cases pw <;> simp only [rootPagePost, rows.writeFrame _ _ _ _ _ _ hNePa, rows.writeFrame _ _ _ _ _ _ hNeLa] <;> rfl
  · intro k hNM4
    rw [hEnd]
    obtain ⟨w30, hW30, hOutEq⟩ := liftTrace30_inv _ l4 log _ hw32
    have hInBAll : WriteLogInBounds32 rows.unsigned rows.signed rows.verifier rows.writePost
        rows.lamportPost root.pre log :=
      writeLogInBounds32_of_own_rowS (sp := sp) env pool accounts instruction_data
        rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost root.pre log hLog
        (hRow log hLog)
    rw [hOutEq] at hInBAll
    have hInBW := (writeLogInBounds32_append _ _ _ _ _ _ _ _).mp hInBAll |>.2
    have hWO : WritesOnly w30 := terminalWrites_writesOnly_cust accounts layout inputs.lane verified image created w30 hW30
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hRanges⟩ :=
      terminal_log_ranges accounts layout inputs.lane verified image created [] w30 hW30
    have hSrc : ∀ a lo hi bytes ans, Entry.WRITE a lo hi bytes ans ∈ w30 →
        lo.val ≤ hi.val ∧ hi.val - lo.val = bytes.val.length ∧
        ans = .Ok () ∧ account_write.write_account_data_v1 a lo hi bytes = .ok (.Ok ()) := by
      intro a lo hi bytes ans hMem
      rcases hRanges a lo hi bytes ans hMem with hNil | ⟨hChk, hAns, hOk⟩
      · cases hNil
      · rcases hChk with ⟨_, hC⟩ | ⟨_, hC⟩ | ⟨_, hC⟩ <;> exact ⟨hC.1, hC.2.1, hAns, hOk⟩
    rw [hOutEq, fold32_append, fold32_map_liftEntry30]
    exact fold_writesOnly_preserves_safeAuthority rows.writeBoundary w30 hWO hSrc _ hInBW k hNM4
  · omega

/-! ## 3. SPL Payout Characterization & Unified Terminal Shape + Debit Theorem -/

/-- Exact SPL credit predicate mirroring `E2EPortHRuntimeNPPublic.credited`. -/
def splCredited (root : Execution21) (sv : SplVaultSpec) (key : solana_pubkey.Pubkey)
    (addr : Array U8 32#usize) (units : U32) (unit : U64) : Prop :=
  0 < units.val ∧ key ≠ sv.vaultKey ∧ solana_pubkey.Pubkey.new_from_array addr = .ok key ∧
  (∃ dp, vault.parse_legacy_token_account_v1 (root.pre key).copied_data.deref = .ok (.Ok dp) ∧
    dp.mint = sv.mint ∧ dp.is_native = false) ∧
  (∃ ds, vault.parse_legacy_token_account_v1 (root.post key).copied_data.deref = .ok (.Ok ds) ∧
    ds.mint = sv.mint) ∧
  splVaultAmount (root.post key) = splVaultAmount (root.pre key) + units.val * unit.val

/-- Exact SPL vault debit predicate mirroring `E2EPortHRuntimeNPPublic.exactDebit`. -/
def splExactDebit (root : Execution21) (sv : SplVaultSpec) (units : Nat) (unit : U64) : Prop :=
  splVaultAmount (root.post sv.vaultKey) + units * unit.val = splVaultAmount (root.pre sv.vaultKey)

/-- Exact SPL terminal payout predicate mirroring `E2EPortHRuntimeNPPublic.paid`, with SPL-F3
mint-identity (`asset_mint = sv.mint`) and live mint-decimals (`ms.decimals = decimals`) bindings. -/
def splPaid (root : Execution21) (sv : SplVaultSpec) (inputs : pair_forest.TerminalInputsV1) : Prop :=
  ∃ (decimals : U8) (unit : U64),
    solana_pubkey.Pubkey.new_from_array inputs.master.identity.asset_mint = .ok sv.mint ∧
    (∃ ms : vault.LegacyMintV1,
      vault.parse_legacy_mint_v1 (root.pre sv.mint).copied_data.deref = .ok (.Ok ms) ∧
      ms.decimals = decimals) ∧
    vault.value_unit_from_decimals decimals = .ok (.Ok unit) ∧
    ((∃ pub dest, inputs.request.public = .Withdrawal pub ∧
        splExactDebit root sv (pub.amount.val + pub.fee_amount.val) unit ∧
        splCredited root sv dest pub.destination_token_account pub.amount unit ∧
        (pub.fee_amount = 0#u32 ∨ ∃ payout, dest ≠ payout ∧
          splCredited root sv payout pub.fee_payout_token_account pub.fee_amount unit)) ∨
     (∃ pub payout, inputs.request.public = .PrivateTransfer pub ∧
        splExactDebit root sv pub.fee_amount.val unit ∧
        splCredited root sv payout pub.fee_payout_token_account pub.fee_amount unit))

private theorem transferLamports32_inv {R : Type}
    (a b : solana_account_info.AccountInfo) (amt : U64)
    (lIn lOut : List (Entry32 R)) (r : core.result.Result Unit solana_program_error.ProgramError)
    (h : transferLamports32 a b amt lIn = .ok (r, lOut)) :
    account_write.transfer_lamports_v1 a b amt = .ok r ∧
    lOut = lIn ++ [.TRANSFER_LAMPORTS a b amt r] := by
  unfold transferLamports32 emit32 at h
  obtain ⟨res, hTr, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  have hPair := Prod.mk.inj (Result.ok_injective h)
  exact ⟨by rw [← hPair.1]; exact hTr, by rw [← hPair.1]; exact hPair.2.symm⟩

private theorem entry_data_sync_spl {cells : PoolCellBytes}
    {accounts : Slice solana_account_info.AccountInfo} {st : PhysicalAccountState}
    (hEntryData : ∀ i a, Slice.index_usize accounts i = .ok a → (st a.key).copied_data.deref = cells a.data)
    {i : Usize} {a : solana_account_info.AccountInfo}
    (hIdx : Slice.index_usize accounts i = .ok a) :
    cells a.data = (st a.key).copied_data.deref :=
  (hEntryData i a hIdx).symm

private theorem entry_lamports_sync_spl {cellLamports : PoolCellLamports}
    {accounts : Slice solana_account_info.AccountInfo} {st : PhysicalAccountState}
    (hEntryLamports : ∀ i a, Slice.index_usize accounts i = .ok a → (st a.key).copied_lamports = cellLamports a.lamports)
    (hCarried : AspisSequenceInvariants.NativeBounds32.PoolLamportsCarried cellLamports)
    {i : Usize} {a : solana_account_info.AccountInfo} {l : U64}
    (hIdx : Slice.index_usize accounts i = .ok a)
    (hLam : solana_account_info.AccountInfo.impl.lamports a = .ok l) :
    (st a.key).copied_lamports = l := by
  rw [hEntryLamports i a hIdx]
  exact (hCarried a l hLam).symm

private theorem settleTrace32_native_inv {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (rIn rOut : R) (accounts : Slice solana_account_info.AccountInfo)
    (masterAcc : solana_account_info.AccountInfo) (start : Usize)
    (np : vault.NativeWithdrawalTransferPlanV1) (lIn lOut : List (Entry32 R))
    (h : settleTrace32 inst rIn accounts masterAcc start (some (.Native np)) lIn = .ok ((.Ok (), rOut), lOut)) :
    ∃ va da,
      Slice.index_usize accounts start = .ok va ∧
      Slice.index_usize accounts (Std.Usize.wrapping_add start 1#usize) = .ok da ∧
      account_write.transfer_lamports_v1 va da np.amount = .ok (.Ok ()) ∧
      lOut = lIn ++ [.TRANSFER_LAMPORTS va da np.amount (.Ok ())] := by
  unfold settleTrace32 transferLamports32 emit32 at h
  simp only [Aeneas.Std.lift, MonadLift.monadLift, liftM, MonadLiftT.monadLift, plain32,
    Bind.bind, StateT.bind, bind_ok] at h
  obtain ⟨⟨va, _⟩, hva0, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  obtain ⟨va', hva, hEq1⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hva0
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hEq1)
  obtain ⟨⟨da, _⟩, hda0, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  obtain ⟨da', hda, hEq2⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hda0
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hEq2)
  obtain ⟨⟨res, _⟩, hTr0, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  obtain ⟨res', hTr, hEq3⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hTr0
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hEq3)
  have hPair := Prod.mk.inj (Result.ok_injective h)
  have hRes : res' = .Ok () := (Prod.mk.inj hPair.1).1
  subst res'
  exact ⟨va', da', hva, hda, hTr, hPair.2.symm⟩

private theorem feeTrace32_native_inv {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (rIn rOut : R) (accounts : Slice solana_account_info.AccountInfo)
    (masterAcc : solana_account_info.AccountInfo) (start : Usize) (withdrawal : Bool)
    (np : vault.NativeWithdrawalTransferPlanV1) (lIn lOut : List (Entry32 R))
    (h : feeTrace32 inst rIn accounts masterAcc start withdrawal (.Native np) lIn = .ok ((.Ok (), rOut), lOut)) :
    ∃ va pa,
      Slice.index_usize accounts start = .ok va ∧
      Slice.index_usize accounts (Std.Usize.wrapping_add start (if withdrawal then 2#usize else 1#usize)) = .ok pa ∧
      account_write.transfer_lamports_v1 va pa np.amount = .ok (.Ok ()) ∧
      lOut = lIn ++ [.TRANSFER_LAMPORTS va pa np.amount (.Ok ())] := by
  unfold feeTrace32 transferLamports32 emit32 at h
  cases withdrawal with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Aeneas.Std.lift, MonadLift.monadLift, liftM,
      MonadLiftT.monadLift, plain32, Bind.bind, StateT.bind, bind_ok] at h ⊢
    obtain ⟨⟨va, _⟩, hva0, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
    obtain ⟨va', hva, hEq1⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hva0
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hEq1)
    obtain ⟨⟨pa, _⟩, hpa0, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
    obtain ⟨pa', hpa, hEq2⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hpa0
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hEq2)
    obtain ⟨⟨res, _⟩, hTr0, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
    obtain ⟨res', hTr, hEq3⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hTr0
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hEq3)
    have hPair := Prod.mk.inj (Result.ok_injective h)
    have hRes : res' = .Ok () := (Prod.mk.inj hPair.1).1
    subst res'
    exact ⟨va', pa', hva, hpa, hTr, hPair.2.symm⟩
  | true =>
    simp only [↓reduceIte, Aeneas.Std.lift, MonadLift.monadLift, liftM,
      MonadLiftT.monadLift, plain32, Bind.bind, StateT.bind, bind_ok] at h ⊢
    obtain ⟨⟨va, _⟩, hva0, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
    obtain ⟨va', hva, hEq1⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hva0
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hEq1)
    obtain ⟨⟨pa, _⟩, hpa0, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
    obtain ⟨pa', hpa, hEq2⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hpa0
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hEq2)
    obtain ⟨⟨res, _⟩, hTr0, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
    obtain ⟨res', hTr, hEq3⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hTr0
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hEq3)
    have hPair := Prod.mk.inj (Result.ok_injective h)
    have hRes : res' = .Ok () := (Prod.mk.inj hPair.1).1
    subst res'
    exact ⟨va', pa', hva, hpa, hTr, hPair.2.symm⟩

/-- **Unified Terminal Shape Preservation & Debit-to-Payout Theorem (`spl_terminal_shape_and_debit`)**:
For EVERY committed `ASQ8` terminal (native SOL, SPL no-fee, SPL other vault, SPL withdrawal,
SPL transfer+fee, SPL withdrawal+fee):
1. Always preserves `SplVaultShape token sv root.post`.
2. Whenever `splVaultAmount (root.post sv.vaultKey) < splVaultAmount (root.pre sv.vaultKey)`,
   proves `is_native_sol_identity_v1 inputs.master.identity = .ok false` and `splPaid root sv inputs`. -/
theorem spl_terminal_shape_and_debit {sp : TerminalSpec}
    {pool token system : solana_pubkey.Pubkey}
    {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    (rows : DoubleSpendRowsE2ES sp pool token system cellBytes cellLamports)
    (hTokOwner : TokenCpiOwnerWriteRow pool token system rows.unsigned rows.signed)
    (hSplCpi : SplTokenProgramPoolCpiRow pool token system rows.unsigned rows.signed)
    (env : InvocationSyscalls7)
    (accounts : Slice solana_account_info.AccountInfo)
    (instruction_data : Slice U8) (root : Execution21)
    (hSucc : root.RootSuccess)
    (hProc : (processAt7V sp.host) env pool accounts instruction_data = .ok (.Ok ()))
    (hFaith : RuntimeFaithfulPool33S (sp := sp) env pool accounts instruction_data
      rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost root)
    (hRow : ∀ log, processTraceAt7S (sp := sp) env pool accounts instruction_data [] = .ok (.Ok (), log) →
      AspisE2E.Sat3.Writes.WriteOwnAccountBoundsRow rows.unsigned rows.signed rows.verifier
        rows.writePost rows.lamportPost accounts root.pre log)
    (hEntryOwner : EntryOwner8 accounts root.pre)
    (hEntryData : ∀ i a, Slice.index_usize accounts i = .ok a → (root.pre a.key).copied_data.deref = cellBytes a.data)
    (hEntryLamports : ∀ i a, Slice.index_usize accounts i = .ok a → (root.pre a.key).copied_lamports = cellLamports a.lamports)
    (hTake : instruction_data.val.take 4 = [65#u8, 83#u8, 81#u8, 56#u8])
    (hReadback : ∀ log, processTraceAt7S sp env pool accounts instruction_data [] = .ok (.Ok (), log) →
      SignedCopyTwoCpiReadbackRow32 rows.execute rows.unsigned rows.signed rows.verifier
        rows.writePost rows.lamportPost root.pre log)
    (sv : SplVaultSpec) (hValid : SplVaultSpecValid pool token system sv)
    (hShape : SplVaultShape pool token system sv root.pre) :
    SplVaultShape pool token system sv root.post ∧
    (splVaultAmount (root.post sv.vaultKey) < splVaultAmount (root.pre sv.vaultKey) →
      ∃ inputs, pair_forest.load_terminal_inputs_v1 pool accounts instruction_data = .ok (.Ok inputs) ∧
        vault.is_native_sol_identity_v1 inputs.master.identity = .ok false ∧
        splPaid root sv inputs) := by
  obtain ⟨rent, inputs, masterAcc, is_native, layout, plan, feePlan, r1, r2, l2, l3, l4, log,
    hLog, hEnd, hLoad, hMaster, hNat, hLay, hPlanW, hPlanF, hs32, hf32,
    ⟨tail4, hLogEq4⟩, ⟨tail3, hL4Eq3⟩, hTokFrame, hSvFrame, hPostNM, unique, hSmall⟩ :=
    spl_terminal_frames rows hTokOwner hSplCpi env accounts instruction_data root
      hSucc hProc hFaith hRow hEntryOwner hTake
  have hRBLog := hReadback log hLog
  have hRB4 : SignedCopyTwoCpiReadbackRow32 rows.execute rows.unsigned rows.signed rows.verifier
      rows.writePost rows.lamportPost root.pre l4 :=
    (signedCopyTwoCpiReadbackRow32_append rows.execute rows.unsigned rows.signed rows.verifier
      rows.writePost rows.lamportPost root.pre l4 tail4 (hLogEq4 ▸ hRBLog)).1
  have hRB3 : SignedCopyTwoCpiReadbackRow32 rows.execute rows.unsigned rows.signed rows.verifier
      rows.writePost rows.lamportPost root.pre l3 :=
    (signedCopyTwoCpiReadbackRow32_append rows.execute rows.unsigned rows.signed rows.verifier
      rows.writePost rows.lamportPost root.pre l3 tail3 (hL4Eq3 ▸ hRB4)).1
  set st2 := fold32 rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost root.pre l2
  set st3 := fold32 rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost root.pre l3
  set st4 := fold32 rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost root.pre l4
  obtain ⟨hSv2Own, hSv2Data, hSv2NM, hSvPost4⟩ := hSvFrame sv hValid hShape
  have hShape2 : SplVaultShape pool token system sv st2 :=
    (nonDebitingSpl_of_same_owner_data hSv2Own hSv2Data (fun _ => hSv2NM) hShape).1
  have hShapePost : SplVaultShape pool token system sv st4 → SplVaultShape pool token system sv root.post := fun h4 =>
    ⟨by rw [hSvPost4]; exact h4.1,
     by rw [hSvPost4]; exact h4.2.1,
     by rw [hSvPost4]; exact h4.2.2.1,
     hPostNM sv.authority h4.2.2.2⟩
  have hAmt2 : splVaultAmount (st2 sv.vaultKey) = splVaultAmount (root.pre sv.vaultKey) := by
    unfold splVaultAmount ledgerValue3 vaultAmount1; rw [hSv2Data]
  have hExecMatch : ∀ (rA rB : processor.SolanaPoolCpiRuntimeV1) ix infos seeds i1 i2 res,
      processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_signed_copy_two_v1
        rA ix infos seeds i1 i2 = .ok (res, rB) →
      rows.execute ix infos seeds i1 i2 = .ok res := by
    intro rA rB ix infos seeds i1 i2 res hC
    unfold processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_signed_copy_two_v1 at hC
    obtain ⟨ans, hAns, hRet⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hC
    have hEq := (Prod.mk.inj (Result.ok_injective hRet)).1
    subst res
    rw [← rows.boundary]; exact hAns
  -- Case split on `(plan, feePlan)` (all 9 combinations; mixed Native/Spl are impossible by `is_native`).
  cases plan with
  | none =>
    -- `st3 = st2`, `r2 = r1`
    have hL3Eq : l3 = l2 := by
      unfold settleTrace32 at hs32
      simp only [MonadLift.monadLift, liftM, MonadLiftT.monadLift, plain32, bind_ok] at hs32
      exact (Prod.mk.inj (Result.ok_injective hs32)).2.symm
    have hSt3Eq : st3 = st2 := by dsimp only [st3, st2]; rw [hL3Eq]
    cases feePlan with
    | none =>
      have hL4Eq : l4 = l2 := by rw [← hf32.2, hL3Eq]
      have hSt4Eq2 : st4 = st2 := by dsimp only [st4, st2]; rw [hL4Eq]
      refine ⟨hShapePost (hSt4Eq2 ▸ hShape2), fun hDb => ?_⟩
      rw [hSvPost4, hSt4Eq2, hAmt2] at hDb; omega
    | some fp =>
      cases fp with
      | Native np =>
        -- Native fee transfer only: `transferLamports_preserves_spl`!
        obtain ⟨hNatTrue, _, vaN, paN, hvaN, hpaN, hNeN, hPLam, hAddN, hVLam, hSubN⟩ :=
          plan_fee_after_native_bounds rows.eqRow pool accounts masterAcc inputs.master inputs.request
            layout.token_start inputs.hints inputs.withdrawal inputs.has_fee is_native none np rent hPlanW hPlanF
        obtain ⟨vaN', paN', hvaN', hpaN', hTrF1, hL4Eq⟩ :=
          feeTrace32_native_inv solana r2 () accounts masterAcc layout.token_start inputs.withdrawal np l3 l4 hf32
        have hEqVa : vaN' = vaN := Result.ok_injective (hvaN'.symm.trans hvaN); subst vaN'
        have hEqPa : paN' = paN := Result.ok_injective (hpaN'.symm.trans hpaN); subst paN'
        have hOffVal : (if inputs.withdrawal then 2#usize else 1#usize).val ≤ 2 := by
          cases inputs.withdrawal <;> decide
        have hSt2Va : st2 vaN.key = root.pre vaN.key := (hTokFrame layout.token_start vaN (le_refl _) hvaN).1
        have hPaGe : layout.token_start.val ≤ (Std.Usize.wrapping_add layout.token_start (if inputs.withdrawal then 2#usize else 1#usize)).val := by
          rw [usize_wrapping_add_small_spl _ _ (by omega)]; omega
        have hSt2Pa : st2 paN.key = root.pre paN.key := (hTokFrame _ paN hPaGe hpaN).1
        have hLamV : (st2 vaN.key).copied_lamports = np.vault_before := by
          rw [hSt2Va]; exact entry_lamports_sync_spl hEntryLamports rows.hLamportsCarried hvaN hVLam
        have hLamP : (st2 paN.key).copied_lamports = np.destination_before := by
          rw [hSt2Pa]; exact entry_lamports_sync_spl hEntryLamports rows.hLamportsCarried hpaN hPLam
        have hSt4Eq : st4 = rows.lamportPost vaN paN np.amount st2 := by
          dsimp only [st4]; rw [hL4Eq, fold32_append]; change fold32 _ _ _ _ _ st3 _ = _; rw [hSt3Eq]; rfl
        have hND := transferLamports_preserves_spl (pool := pool) (token := token) (system := system) (sv := sv)
          rows.lamportBoundary vaN paN np.amount st2 hNeN
          (by rw [hLamV]; exact hSubN) (by rw [hLamP]; exact hAddN) hTrF1 hShape2
        rw [← hSt4Eq] at hND
        refine ⟨hShapePost hND.1, fun hDb => ?_⟩
        rw [hSvPost4] at hDb; omega
      | Spl fp =>
        -- SPL fee transfer only (PrivateTransfer + fee)!
        obtain ⟨hHasFee, hNotNat, raw, hRawPlan, hM, hV, hD, hA, hDec, hAmt, hDB, hDA, hIx, hFpRaw⟩ :=
          spl_fee_after_withdrawal_spec pool accounts masterAcc inputs.master inputs.request
            layout.token_start inputs.hints inputs.withdrawal inputs.has_fee is_native none fp rent hPlanF
        subst hNotNat; cases hFpRaw
        obtain ⟨feeAmt, payBytes, payKey, idxs, i1, i2, va, pa, unit, vp, dp,
          hTf, hIdxs, hi1, hi2, hva, hpa, hFpV, hFpD, hPayArr, hNeVP, hFPos,
          hUnit, hFAmt, hFSub, hFAdd, hVParse, hVAmt, hDParse, hDAmt, hDMint, hDNat,
          hTokId, hTag12, hMeta0, hOnlyWr⟩ :=
          spl_fee_plan_full_spec rows.eqRow rows.metas rows.clone rows.hBorrowCarried pool accounts
            masterAcc inputs.master inputs.request layout.token_start inputs.hints inputs.withdrawal rent fp hRawPlan
        have hTokProg : fp.instruction.program_id = token :=
          Result.ok_injective (hTokId.symm.trans rows.tokenId)
        have hStep := spl_fee_settle_single_step rows.eqRow rows.clone rows.frame hSplCpi accounts
          masterAcc layout.token_start inputs.withdrawal fp hTokProg hTag12 hMeta0 hOnlyWr
          root.pre r2 () l3 l4 hf32 hRB4 (hExecMatch r2 ())
        have hPres := hStep.1 sv hValid (by change SplVaultShape pool token system sv st3; rw [hSt3Eq]; exact hShape2)
        refine ⟨hShapePost hPres.1, fun hDb => ?_⟩
        -- Debit forces `sv.vaultKey = fp.vault`.
        have hVkEq : sv.vaultKey = fp.vault := by
          by_contra hNe
          have hLe : splVaultAmount (st3 sv.vaultKey) ≤ splVaultAmount (st4 sv.vaultKey) := hPres.2 hNe
          rw [hSt3Eq, hAmt2] at hLe
          rw [hSvPost4] at hDb
          omega
        -- `plan = none` forces `inputs.request.public = .PrivateTransfer pub`.
        cases hPub : inputs.request.public with
        | Withdrawal pub =>
          -- Impossible: `plan_terminal_withdrawal_v1` on `.Withdrawal` with `is_native = false` cannot return `none`!
          exfalso
          unfold pair_forest.plan_terminal_withdrawal_v1 at hPlanW
          rw [hPub] at hPlanW
          simp only [Bool.false_eq_true, ↓reduceIte, Aeneas.Std.lift, bind_ok] at hPlanW
          accepted_steps hPlanW
        | PrivateTransfer pub =>
          have hTfEq := terminal_fee_fields inputs.request
          rw [hPub] at hTfEq
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (hTf.symm.trans hTfEq))
          -- Relate `fp.vault_before` and `fp.destination_before` to `root.pre` via `hEntryData` and `hTokFrame`.
          have hI0Ex : ∃ i0, Aeneas.Std.Array.index_usize idxs 0#usize = .ok i0 :=
            ⟨idxs.val[0]'(by simp), by simp [Array.index_usize]⟩
          obtain ⟨i0, hi0⟩ := hI0Ex
          have hIdxsVals := spl_fee_indices_values layout.token_start inputs.withdrawal idxs i0 i1 i2 hSmall hIdxs hi0 hi1 hi2
          have hVaPost := (hTokFrame i1 va (by omega) hva).2
          have hPaPost := (hTokFrame i2 pa (by omega) hpa).2
          have hVCell : cellBytes va.data = (root.pre va.key).copied_data.deref := entry_data_sync_spl hEntryData hva
          have hDCell : cellBytes pa.data = (root.pre pa.key).copied_data.deref := entry_data_sync_spl hEntryData hpa
          rw [hVCell] at hVParse
          rw [hDCell] at hDParse
          have hVPreFacts := parse_legacy_token_account_facts (root.pre va.key) vp hVParse
          have hDPreFacts := parse_legacy_token_account_facts (root.pre pa.key) dp hDParse
          -- `fp.mint = sv.mint`, `asset_mint = sv.mint`, and `ms.decimals = fp.decimals` (SPL-F3).
          obtain ⟨maM, vaM, msM, vpM, hmaM, hvaM, hPmM, hDecM, hFpMintK, hAssetMint, hPvM, hVpMint⟩ :=
            spl_fee_plan_mint_decimals rows.eqRow rows.clone rows.hBorrowCarried pool accounts masterAcc
              inputs.master inputs.request layout.token_start inputs.hints inputs.withdrawal rent fp hSmall hRawPlan
          have hSvMintEq : fp.mint = sv.mint := by
            have hI1Eq : i1 = Std.Usize.wrapping_add layout.token_start 1#usize :=
              UScalar.eq_of_val_eq (by rw [hIdxsVals.2.1, usize_wrapping_add_small_spl layout.token_start 1#usize (by change layout.token_start.val + 1 < 2 ^ 32; omega)]; rfl)
            have hVaEq : vaM = va := Result.ok_injective (hvaM.symm.trans (hI1Eq ▸ hva)); subst vaM
            rw [hVCell] at hPvM
            have hVpEq : vpM = vp := core.result.Result.Ok.inj (Result.ok_injective (hPvM.symm.trans hVParse))
            subst vpM
            have hSvM := splVaultShape_mint_eq hValid hShape (by rw [hVkEq, hFpV]; exact hVParse)
            exact hVpMint.symm.trans hSvM
          have hMintCell : cellBytes maM.data = (root.pre sv.mint).copied_data.deref := by
            rw [← hSvMintEq, hFpMintK]
            exact entry_data_sync_spl hEntryData hmaM
          exact ⟨inputs, hLoad, hNat, fp.decimals, unit,
            by rw [← hSvMintEq]; exact hAssetMint,
            ⟨msM, by rw [← hMintCell]; exact hPmM, hDecM⟩,
            hUnit, Or.inr ⟨pub, pa.key, hPub,
            by
              unfold splExactDebit
              rw [hSvPost4, hVkEq, hStep.2.1, ← hFAmt, hFSub, ← hVAmt, ← hVPreFacts.2.2.1, ← hFpV, ← hVkEq],
            ⟨hFPos, by rw [hVkEq, hFpV]; exact hNeVP.symm, by rw [← hFpD]; exact hPayArr,
             ⟨dp, hDParse, by rw [hDMint, hSvMintEq], hDNat⟩,
             by
               obtain ⟨ds, hDsP, hDsM⟩ := hStep.2.2.2.1
               rw [hFpD] at hDsP
               exact ⟨ds, by rw [hPaPost]; exact hDsP, by rw [hDsM, hSvMintEq]⟩,
             by
               rw [hPaPost, ← hFpD, hStep.2.2.1, hFAdd, ← hDAmt, ← hDPreFacts.2.2.1, hFAmt, hFpD]⟩⟩⟩
  | some wpTp =>
    cases wpTp with
    | Native nw =>
      -- Native withdrawal (with or without native fee): `is_native = true`, so `feePlan` cannot be `.Spl`!
      obtain ⟨hNatTrue, vaW, daW, hvaW, hdaW, hNeW, hVLamW, hDLamW, hSubW, hAddW⟩ :=
        plan_withdrawal_native_bounds rows.eqRow pool accounts masterAcc inputs.master inputs.request
          layout.token_start inputs.hints is_native rent nw hPlanW
      subst is_native
      obtain ⟨vaW', daW', hvaW', hdaW', hTrW, hL3Eq⟩ :=
        settleTrace32_native_inv solana r1 r2 accounts masterAcc layout.token_start nw l2 l3 hs32
      have hEqVaW : vaW' = vaW := Result.ok_injective (hvaW'.symm.trans hvaW); subst vaW'
      have hEqDaW : daW' = daW := Result.ok_injective (hdaW'.symm.trans hdaW); subst daW'
      have hSt3Eq : st3 = rows.lamportPost vaW daW nw.amount st2 := by
        dsimp only [st3]; rw [hL3Eq, fold32_append]; rfl
      have hSt2Va : st2 vaW.key = root.pre vaW.key := (hTokFrame layout.token_start vaW (le_refl _) hvaW).1
      have hDaGe : layout.token_start.val ≤ (Std.Usize.wrapping_add layout.token_start 1#usize).val := by
        rw [usize_wrapping_add_small_spl _ _ (by change layout.token_start.val + 1 < 2 ^ 32; omega)]; omega
      have hSt2Da : st2 daW.key = root.pre daW.key := (hTokFrame _ daW hDaGe hdaW).1
      have hLamVW : (st2 vaW.key).copied_lamports = nw.vault_before := by
        rw [hSt2Va]; exact entry_lamports_sync_spl hEntryLamports rows.hLamportsCarried hvaW hVLamW
      have hLamDW : (st2 daW.key).copied_lamports = nw.destination_before := by
        rw [hSt2Da]; exact entry_lamports_sync_spl hEntryLamports rows.hLamportsCarried hdaW hDLamW
      have hSubWPre : nw.amount.val ≤ (st2 vaW.key).copied_lamports.val := by rw [hLamVW]; exact hSubW
      have hAddWPre : (st2 daW.key).copied_lamports.val + nw.amount.val < 2 ^ 64 := by rw [hLamDW]; exact hAddW
      have hNDW := transferLamports_preserves_spl (pool := pool) (token := token) (system := system) (sv := sv)
        rows.lamportBoundary vaW daW nw.amount st2 hNeW hSubWPre hAddWPre hTrW hShape2
      rw [← hSt3Eq] at hNDW
      cases feePlan with
      | none =>
        have hSt4Eq3 : st4 = st3 := by dsimp only [st4, st3]; rw [← hf32.2]
        refine ⟨hShapePost (hSt4Eq3 ▸ hNDW.1), fun hDb => ?_⟩
        rw [hSvPost4, hSt4Eq3] at hDb; omega
      | some fp =>
        cases fp with
        | Spl spF =>
          exfalso
          have hF := (spl_fee_after_withdrawal_spec _ _ _ _ _ _ _ _ _ _ _ _ _ hPlanF).2.1
          cases hF
        | Native nf =>
          obtain ⟨_, _, vaF, paF, hvaF, hpaF, hNeF, hPLamF, hAddF, vbF, hVLamF, hSumLe⟩ :=
            plan_fee_after_native_bounds rows.eqRow pool accounts masterAcc inputs.master inputs.request
              layout.token_start inputs.hints inputs.withdrawal inputs.has_fee true (some (.Native nw)) nf rent hPlanW hPlanF
          have hVaEq : vaF = vaW := Result.ok_injective (hvaF.symm.trans hvaW); subst vaF
          have hWdrTrue : inputs.withdrawal = true := by
            cases hPub : inputs.request.public with
            | PrivateTransfer pub =>
              have hNone := transfer_plan_none pool accounts masterAcc inputs.master inputs.request
                layout.token_start inputs.hints true rent pub hPub
              have := core.result.Result.Ok.inj (Result.ok_injective (hPlanW.symm.trans hNone))
              cases this
            | Withdrawal pub =>
              exact (load_terminal_inputs_fields pool accounts instruction_data inputs hLoad).1 pub hPub |>.1
          rw [hWdrTrue] at hpaF hf32; simp only [↓reduceIte] at hpaF
          obtain ⟨vaF', paF', hvaF', hpaF', hTrF, hL4Eq⟩ :=
            feeTrace32_native_inv solana r2 () accounts masterAcc layout.token_start true nf l3 l4 hf32
          simp only [↓reduceIte] at hpaF'
          have hEqVaF : vaF' = vaW := Result.ok_injective (hvaF'.symm.trans hvaW); subst vaF'
          have hEqPaF : paF' = paF := Result.ok_injective (hpaF'.symm.trans hpaF); subst paF'
          have hSt4Eq : st4 = rows.lamportPost vaW paF nf.amount st3 := by
            dsimp only [st4]; rw [hL4Eq, fold32_append]; rfl
          have hPaGe : layout.token_start.val ≤ (Std.Usize.wrapping_add layout.token_start 2#usize).val := by
            rw [usize_wrapping_add_small_spl _ _ (by change layout.token_start.val + 2 < 2 ^ 32; omega)]; omega
          have hSt2Pa : st2 paF.key = root.pre paF.key := (hTokFrame _ paF hPaGe hpaF).1
          have hLamVF : (st2 vaW.key).copied_lamports = vbF := by
            rw [hSt2Va]; exact entry_lamports_sync_spl hEntryLamports rows.hLamportsCarried hvaW hVLamF
          have hLamPF : (st2 paF.key).copied_lamports = nf.destination_before := by
            rw [hSt2Pa]; exact entry_lamports_sync_spl hEntryLamports rows.hLamportsCarried hpaF hPLamF
          have hEffW := rows.lamportBoundary vaW daW nw.amount st2 hNeW hSubWPre hAddWPre hTrW
          have hSubFRef : nf.amount.val ≤ (st3 vaW.key).copied_lamports.val := by
            rw [hSt3Eq]; have := hEffW.1; rw [hLamVF] at this; omega
          have hNeDP : daW.key ≠ paF.key := unique _ _ daW paF hdaW hpaF (by
            rw [usize_wrapping_add_small_spl _ 1#usize (by change layout.token_start.val + 1 < 2 ^ 32; omega),
                usize_wrapping_add_small_spl _ 2#usize (by change layout.token_start.val + 2 < 2 ^ 32; omega)]
            change layout.token_start.val + 1 ≠ layout.token_start.val + 2; omega)
          have hAddFRef : (st3 paF.key).copied_lamports.val + nf.amount.val < 2 ^ 64 := by
            rw [hSt3Eq, hEffW.2.2.2.2.2.2 paF.key hNeF.symm hNeDP.symm, hLamPF]; exact hAddF
          have hNDF := transferLamports_preserves_spl (pool := pool) (token := token) (system := system) (sv := sv)
            rows.lamportBoundary vaW paF nf.amount st3 hNeF hSubFRef hAddFRef hTrF hNDW.1
          rw [← hSt4Eq] at hNDF
          refine ⟨hShapePost hNDF.1, fun hDb => ?_⟩
          rw [hSvPost4] at hDb; omega
    | Spl wp =>
      -- SPL withdrawal (with or without SPL fee)!
      have hNotNat := terminal_plan_not_native_of_spl pool accounts masterAcc inputs.master inputs.request
        layout.token_start inputs.hints is_native rent wp hPlanW
      subst is_native
      obtain ⟨hWrap5, pub, tokens, destKey, vh, hPub, hRange, hDestArr, hVh, hIdPlan⟩ :=
        terminal_plan_calls pool accounts masterAcc inputs.master inputs.request
          layout.token_start inputs.hints rent wp hPlanW
      obtain ⟨vaW, daW, unitW, vpW, dpW, hVaTok, hDaTok, hWpV, hWpD, hDestEq, hNeW, hPosW,
        hUnitW, hAmtW, hSubW, hAddW, hVParseW, hVAmtW, hDParseW, hDAmtW, hDMintW, hDNatW,
        hTokIdW, hTag12W, hMeta0W, hOnlyWrW⟩ :=
        spl_identity_withdrawal_full_spec rows.eqRow rows.metas rows.hBorrowCarried pool masterAcc.key
          destKey inputs.master.identity tokens pub.amount (some vh) wp hIdPlan
      have hTokProgW : wp.instruction.program_id = token :=
        Result.ok_injective (hTokIdW.symm.trans rows.tokenId)
      have hStepW := spl_settle_single_step rows.eqRow rows.clone rows.frame hSplCpi accounts
        masterAcc layout.token_start wp hTokProgW hTag12W hMeta0W hOnlyWrW
        root.pre r1 r2 l2 l3 hs32 hRB3 (hExecMatch r1 r2)
      have hPresW := hStepW.1 sv hValid hShape2
      have hVaAcc : Slice.index_usize accounts (Std.Usize.wrapping_add layout.token_start 1#usize) = .ok vaW :=
        range_slice_index_spl accounts tokens layout.token_start _ 1#usize vaW hRange hVaTok
          (by change layout.token_start.val + 1 < 2 ^ 32; omega)
      have hDaAcc : Slice.index_usize accounts (Std.Usize.wrapping_add layout.token_start 2#usize) = .ok daW :=
        range_slice_index_spl accounts tokens layout.token_start _ 2#usize daW hRange hDaTok
          (by change layout.token_start.val + 2 < 2 ^ 32; omega)
      have hVaGe : layout.token_start.val ≤ (Std.Usize.wrapping_add layout.token_start 1#usize).val := by
        rw [usize_wrapping_add_small_spl _ _ (by change layout.token_start.val + 1 < 2 ^ 32; omega)]; omega
      have hDaGe : layout.token_start.val ≤ (Std.Usize.wrapping_add layout.token_start 2#usize).val := by
        rw [usize_wrapping_add_small_spl _ _ (by change layout.token_start.val + 2 < 2 ^ 32; omega)]; omega
      have hVCellW : cellBytes vaW.data = (root.pre vaW.key).copied_data.deref := entry_data_sync_spl hEntryData hVaAcc
      have hDCellW : cellBytes daW.data = (root.pre daW.key).copied_data.deref := entry_data_sync_spl hEntryData hDaAcc
      rw [hVCellW] at hVParseW; rw [hDCellW] at hDParseW
      have hVPreFactsW := parse_legacy_token_account_facts (root.pre vaW.key) vpW hVParseW
      have hDPreFactsW := parse_legacy_token_account_facts (root.pre daW.key) dpW hDParseW
      cases feePlan with
      | none =>
        have hSt4Eq3 : st4 = st3 := by dsimp only [st4, st3]; rw [← hf32.2]
        have hPostSv : root.post sv.vaultKey = st3 sv.vaultKey := by
          rw [hSvPost4, hSt4Eq3]
        refine ⟨hShapePost (hSt4Eq3 ▸ hPresW.1), fun hDb => ?_⟩
        have hVkEq : sv.vaultKey = wp.vault := by
          by_contra hNe
          have hLe : splVaultAmount (st2 sv.vaultKey) ≤ splVaultAmount (st3 sv.vaultKey) := hPresW.2 hNe
          rw [hAmt2] at hLe; rw [hPostSv] at hDb; omega
        -- `feePlan = none` forces `pub.fee_amount = 0#u32` (since `has_fee = false` when `feePlan = none`).
        have hFeeZero : pub.fee_amount = 0#u32 := by
          have hHf : inputs.has_fee = false := by
            by_contra hTrue
            have hT : inputs.has_fee = true := Bool.eq_true_of_not_eq_false hTrue
            unfold pair_forest.plan_terminal_fee_after_withdrawal_v1 at hPlanF
            rw [hT] at hPlanF; simp only [↓reduceIte] at hPlanF
            accepted_steps hPlanF
          have hShapeFee := (load_terminal_inputs_fields pool accounts instruction_data inputs hLoad).1 pub hPub
          have hz := hShapeFee.2
          rw [hHf] at hz
          simpa using hz.symm
        have hDaPost : root.post daW.key = st3 daW.key := by
          rw [(hTokFrame _ daW hDaGe hDaAcc).2, hSt4Eq3]
        obtain ⟨m0W, v0W, ms0W, vp0W, hm0W, hv0W, hPm0W, hDec0W, hWpMintK0, hAssetMintW, hPv0W, hVp0Mint⟩ :=
          spl_plan_decimals_from_mint rows.eqRow rows.hBorrowCarried pool masterAcc.key destKey
            inputs.master.identity tokens pub.amount (some vh) wp hIdPlan
        have hSvMintEq : wp.mint = sv.mint := by
          have hv0Eq : v0W = vaW := Result.ok_injective (hv0W.symm.trans hVaTok); subst v0W
          rw [hVCellW] at hPv0W
          have hVpEq : vp0W = vpW := core.result.Result.Ok.inj (Result.ok_injective (hPv0W.symm.trans hVParseW))
          subst vp0W
          exact hVp0Mint.symm.trans (splVaultShape_mint_eq hValid hShape (by rw [hVkEq, hWpV]; exact hVParseW))
        have hm0WAcc : Slice.index_usize accounts layout.token_start = .ok m0W := by
          have h0 := range_slice_index_spl accounts tokens layout.token_start _ 0#usize m0W hRange hm0W
            (by change layout.token_start.val + 0 < 2 ^ 32; omega)
          have hW0 : Std.Usize.wrapping_add layout.token_start 0#usize = layout.token_start :=
            UScalar.eq_of_val_eq (by
              rw [usize_wrapping_add_small_spl _ _ (by change layout.token_start.val + 0 < 2 ^ 32; omega)]
              change layout.token_start.val + 0 = layout.token_start.val; omega)
          rwa [hW0] at h0
        have hMintCellW : cellBytes m0W.data = (root.pre sv.mint).copied_data.deref := by
          rw [← hSvMintEq, hWpMintK0]
          exact entry_data_sync_spl hEntryData hm0WAcc
        exact ⟨inputs, hLoad, hNat, wp.decimals, unitW,
          by rw [← hSvMintEq]; exact hAssetMintW,
          ⟨ms0W, by rw [← hMintCellW]; exact hPm0W, hDec0W⟩,
          hUnitW, Or.inl ⟨pub, daW.key, hPub,
          by
            unfold splExactDebit
            rw [hFeeZero, show (0#u32).val = 0 from rfl, Nat.add_zero]
            rw [hPostSv, hVkEq, hStepW.2.1, ← hAmtW, hSubW, ← hVAmtW, ← hVPreFactsW.2.2.1, ← hWpV, ← hVkEq],
          ⟨hPosW, by rw [hVkEq, hWpV]; exact hNeW.symm, by rw [← hWpD, hDestEq]; exact hDestArr,
           ⟨dpW, hDParseW, by rw [hDMintW, hSvMintEq], hDNatW⟩,
           by
             obtain ⟨dsW, hDsPW, hDsMW⟩ := hStepW.2.2.2.1
             rw [hWpD] at hDsPW
             exact ⟨dsW, by rw [hDaPost]; exact hDsPW, by rw [hDsMW, hSvMintEq]⟩,
           by
             rw [hDaPost, ← hWpD, hStepW.2.2.1, hAddW, ← hDAmtW, ← hDPreFactsW.2.2.1, hAmtW, hWpD]⟩,
          Or.inl hFeeZero⟩⟩
      | some fpTp =>
        cases fpTp with
        | Native nf =>
          exfalso
          have hT := (plan_fee_after_native_bounds rows.eqRow pool accounts masterAcc inputs.master inputs.request
            layout.token_start inputs.hints inputs.withdrawal inputs.has_fee false (some (.Spl wp)) nf rent hPlanW hPlanF).1
          cases hT
        | Spl fp =>
          -- SPL withdrawal + SPL fee (double settlement)!
          obtain ⟨hHasFee, _, raw, hRawPlan, hM, hV, hD, hA, hDec, hAmtF, hDBF, hDAF, hIxF, hRes1, hRes2⟩ :=
            spl_fee_after_withdrawal_spec pool accounts masterAcc inputs.master inputs.request
              layout.token_start inputs.hints inputs.withdrawal inputs.has_fee false (some (.Spl wp)) fp rent hPlanF
          obtain ⟨feeAmt, payBytes, payKey, idxs, i1, i2, vaF, paF, unitF, vpF, dpF,
            hTf, hIdxs, hi1, hi2, hvaF, hpaF, hRawV, hRawD, hPayArr, hNeF, hPosF,
            hUnitF, hRawAmtF, hRawSubF, hRawAddF, hVParseF, hVAmtF, hDParseF, hDAmtF, hDMintF, hDNatF,
            hTokIdF, hTag12F, hMeta0F, hOnlyWrF⟩ :=
            spl_fee_plan_full_spec rows.eqRow rows.metas rows.clone rows.hBorrowCarried pool accounts
              masterAcc inputs.master inputs.request layout.token_start inputs.hints inputs.withdrawal rent raw hRawPlan
          have hTokProgF : fp.instruction.program_id = token := by
            rw [hIxF]; exact Result.ok_injective (hTokIdF.symm.trans rows.tokenId)
          have hTag12F' : fp.instruction.data.slice.val.head? = some 12#u8 := by rw [hIxF]; exact hTag12F
          have hMeta0F' : metaKey1 fp.instruction 0 = some fp.vault := by rw [hIxF, hV]; exact hMeta0F
          have hOnlyWrF' : ∀ k, instructionWritable fp.instruction k → k = fp.vault ∨ k = fp.destination := by
            rw [hIxF, hV, hD]; exact hOnlyWrF
          have hStepF := spl_fee_settle_single_step rows.eqRow rows.clone rows.frame hSplCpi accounts
            masterAcc layout.token_start inputs.withdrawal fp hTokProgF hTag12F' hMeta0F' hOnlyWrF'
            root.pre r2 () l3 l4 hf32 hRB4 (hExecMatch r2 ())
          have hPresF := hStepF.1 sv hValid hPresW.1
          -- Tie `vaF = vaW`, `fp.vault = wp.vault`, `fp.decimals = wp.decimals`, `unitF = unitW`, `daW.key ≠ paF.key`.
          have hWdrTrue : inputs.withdrawal = true :=
            ((load_terminal_inputs_fields pool accounts instruction_data inputs hLoad).1 pub hPub).1
          have hI0Ex : ∃ i0, Aeneas.Std.Array.index_usize idxs 0#usize = .ok i0 :=
            ⟨idxs.val[0]'(by simp), by simp [Array.index_usize]⟩
          obtain ⟨i0, hi0⟩ := hI0Ex
          have hIdxsVals := spl_fee_indices_values layout.token_start inputs.withdrawal idxs i0 i1 i2 hSmall hIdxs hi0 hi1 hi2
          have hI1Eq : i1 = Std.Usize.wrapping_add layout.token_start 1#usize :=
            UScalar.eq_of_val_eq (by
              rw [hIdxsVals.2.1, usize_wrapping_add_small_spl _ _ (by change layout.token_start.val + 1 < 2 ^ 32; omega)]; rfl)
          have hVaEq : vaF = vaW := Result.ok_injective ((hI1Eq ▸ hvaF).symm.trans hVaAcc); subst vaF
          have hFpVEq : fp.vault = wp.vault := by rw [hV, hRawV, hWpV]
          have hNeDP : daW.key ≠ paF.key := unique _ _ daW paF hDaAcc hpaF (by
            rw [usize_wrapping_add_small_spl _ 2#usize (by change layout.token_start.val + 2 < 2 ^ 32; omega),
                hIdxsVals.2.2, hWdrTrue]
            change layout.token_start.val + 2 ≠ layout.token_start.val + 5; omega)
          -- Same mint account `accounts[layout.token_start]` → `wp.decimals = fp.decimals`, `fp.mint = wp.mint`, and `unitW = unitF`!
          obtain ⟨mW, v0W, msW, vp0W, hmW, hv0W, hPmW, hDecW, hWpMintK, hAssetMintW, hPv0W, hVp0Mint⟩ :=
            spl_plan_decimals_from_mint rows.eqRow rows.hBorrowCarried pool masterAcc.key destKey
              inputs.master.identity tokens pub.amount (some vh) wp hIdPlan
          obtain ⟨mF, _, msF, _, hmF, _, hPmF, hDecF, hRawMintK, _, _, _⟩ :=
            spl_fee_plan_mint_decimals rows.eqRow rows.clone rows.hBorrowCarried pool accounts masterAcc
              inputs.master inputs.request layout.token_start inputs.hints inputs.withdrawal rent raw hSmall hRawPlan
          have hmWAcc : Slice.index_usize accounts layout.token_start = .ok mW := by
            have h0 := range_slice_index_spl accounts tokens layout.token_start _ 0#usize mW hRange hmW
              (by change layout.token_start.val + 0 < 2 ^ 32; omega)
            have hW0 : Std.Usize.wrapping_add layout.token_start 0#usize = layout.token_start :=
              UScalar.eq_of_val_eq (by
                rw [usize_wrapping_add_small_spl _ _ (by change layout.token_start.val + 0 < 2 ^ 32; omega)]
                change layout.token_start.val + 0 = layout.token_start.val; omega)
            rwa [hW0] at h0
          have hMEq : mF = mW := Result.ok_injective (hmF.symm.trans hmWAcc); subst mF
          have hMsEq : msF = msW := core.result.Result.Ok.inj (Result.ok_injective (hPmF.symm.trans hPmW))
          have hDecEq : fp.decimals = wp.decimals := by rw [hDec, ← hDecF, hMsEq, hDecW]
          have hUnitEq : unitF = unitW := by
            have hUF : vault.value_unit_from_decimals wp.decimals = .ok (.Ok unitF) := by
              rw [← hDecEq, hDec]; exact hUnitF
            exact core.result.Result.Ok.inj (Result.ok_injective (hUF.symm.trans hUnitW))
          subst unitF
          refine ⟨hShapePost hPresF.1, fun hDb => ?_⟩
          have hVkEq : sv.vaultKey = wp.vault := by
            by_contra hNe
            have hLeW : splVaultAmount (st2 sv.vaultKey) ≤ splVaultAmount (st3 sv.vaultKey) := hPresW.2 hNe
            have hLeF : splVaultAmount (st3 sv.vaultKey) ≤ splVaultAmount (st4 sv.vaultKey) := hPresF.2 (by rw [hFpVEq]; exact hNe)
            rw [hAmt2] at hLeW; rw [hSvPost4] at hDb; omega
          have hTfEq := terminal_fee_fields inputs.request
          rw [hPub] at hTfEq
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (hTf.symm.trans hTfEq))
          have hDaPost4 := (hTokFrame _ daW hDaGe hDaAcc).2
          have hPaPost4 := (hTokFrame i2 paF (by omega) hpaF).2
          have hDCellF : cellBytes paF.data = (root.pre paF.key).copied_data.deref := entry_data_sync_spl hEntryData hpaF
          rw [hVCellW] at hVParseF; rw [hDCellF] at hDParseF
          have hVpEq : vpF = vpW := core.result.Result.Ok.inj (Result.ok_injective (hVParseF.symm.trans hVParseW))
          have hRawVbEq : raw.vault_before = wp.vault_before := by rw [← hVAmtF, hVpEq, hVAmtW]
          have hDPreFactsF := parse_legacy_token_account_facts (root.pre paF.key) dpF hDParseF
          -- Step 2 leaves `daW.key` untouched because `daW.key ≠ fp.vault` and `daW.key ≠ fp.destination`!
          have hSt4Da : st4 daW.key = st3 daW.key :=
            hStepF.2.2.2.2 daW.key (by rw [hFpVEq, hWpV]; exact hNeW.symm) (by rw [hD, hRawD]; exact hNeDP)
          have hSvMintEq : wp.mint = sv.mint := by
            have hv0Eq : v0W = vaW := Result.ok_injective (hv0W.symm.trans hVaTok); subst v0W
            rw [hVCellW] at hPv0W
            have hVp0Eq : vp0W = vpW := core.result.Result.Ok.inj (Result.ok_injective (hPv0W.symm.trans hVParseW))
            subst vp0W
            exact hVp0Mint.symm.trans (splVaultShape_mint_eq hValid hShape (by rw [hVkEq, hWpV]; exact hVParseW))
          have hFpMintEq : fp.mint = sv.mint := by
            rw [hM, hRawMintK, ← hWpMintK, hSvMintEq]
          have hMintCellW : cellBytes mW.data = (root.pre sv.mint).copied_data.deref := by
            rw [← hSvMintEq, hWpMintK]
            exact entry_data_sync_spl hEntryData hmWAcc
          exact ⟨inputs, hLoad, hNat, wp.decimals, unitW,
            by rw [← hSvMintEq]; exact hAssetMintW,
            ⟨msW, by rw [← hMintCellW]; exact hPmW, hDecW⟩,
            hUnitW, Or.inl ⟨pub, daW.key, hPub,
            by
              unfold splExactDebit
              rw [hSvPost4, hVkEq, ← hFpVEq, hStepF.2.1, Nat.add_mul]
              have hA1 : fp.amount.val = pub.fee_amount.val * unitW.val := by rw [hAmtF]; exact hRawAmtF
              have hSubTot : fp.vault_after.val + (pub.amount.val * unitW.val + pub.fee_amount.val * unitW.val) =
                  raw.vault_before.val := by rw [← hAmtW, ← hA1]; omega
              rw [hSubTot, hRawVbEq, ← hVAmtW, ← hVPreFactsW.2.2.1, ← hWpV, ← hVkEq]
              rw [hVkEq, hFpVEq],
            ⟨hPosW, by rw [hVkEq, hWpV]; exact hNeW.symm, by rw [← hWpD, hDestEq]; exact hDestArr,
             ⟨dpW, hDParseW, by rw [hDMintW, hSvMintEq], hDNatW⟩,
             by
               obtain ⟨dsW, hDsPW, hDsMW⟩ := hStepW.2.2.2.1
               rw [hWpD] at hDsPW
               exact ⟨dsW, by rw [hDaPost4, hSt4Da]; exact hDsPW, by rw [hDsMW, hSvMintEq]⟩,
             by
               rw [hDaPost4, hSt4Da, ← hWpD, hStepW.2.2.1, hAddW, ← hDAmtW, ← hDPreFactsW.2.2.1, hAmtW, hWpD]⟩,
            Or.inr ⟨paF.key, hNeDP, hPosF, by rw [hVkEq, hWpV]; exact hNeF.symm,
              by rw [← hRawD]; exact hPayArr,
              ⟨dpF, hDParseF, by rw [hDMintF, ← hM, hFpMintEq], hDNatF⟩,
              by
                obtain ⟨dsF, hDsPF, hDsMF⟩ := hStepF.2.2.2.1
                rw [hD, hRawD] at hDsPF
                exact ⟨dsF, by rw [hPaPost4]; exact hDsPF, by rw [hDsMF, hFpMintEq]⟩,
              by
                rw [hPaPost4, ← hRawD, ← hD, hStepF.2.2.1, hDAF, hRawAddF, ← hDAmtF, ← hDPreFactsF.2.2.1, hRawAmtF, hD, hRawD]⟩⟩⟩

/-! ## 4. Transaction & Sequence Preservation of `SplVaultShape` -/

/-- Any classified root (`RootClassE2ENoG3`) preserves `SplVaultShape` for every valid SPL vault `sv`.
Furthermore, any debit of `sv` forces `root` to be a committed `ASQ8` Pool terminal root. -/
theorem spl_root_preserves_shape {sp : TerminalSpec}
    {pool token system : solana_pubkey.Pubkey}
    {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    (rows : DoubleSpendRowsE2ES sp pool token system cellBytes cellLamports)
    (hUnseeded : AspisE2E.PortH.L5.UnseededWritableRow)
    (hCopyOA : AspisE2E.Adopted20261213.CopyOwnerAndAccountFrame rows.signed)
    (hDataEmpty : ∀ ac, AspisE2E.Adopted20261213.DataIsEmptyLink cellBytes ac)
    (hTransferPres : ∀ st (log : List (Entry processor.SolanaPoolCpiRuntimeV1)),
      AspisE2E.PortH.L5.TransferPreservesRow system rows.unsigned rows.signed rows.verifier rows.writePost st log)
    (hTokOwner : TokenCpiOwnerWriteRow pool token system rows.unsigned rows.signed)
    (hSplCpi : SplTokenProgramPoolCpiRow pool token system rows.unsigned rows.signed)
    {root : Execution21}
    (hNonPool : NonPoolSplTokenCustodyRow pool token system root)
    (hNonSig : RootPdaNonSignerRow pool token system root)
    (rootEnv : Execution21 → InvocationSyscalls7)
    (hCls : RootClassE2ENoG3 sp pool cellBytes cellLamports rows.createExecute
      rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost root)
    (hPoolAtEnv : ∀ ix accounts sg b a ok body,
      root = .call ix accounts sg b a ok body → ix.program_id = pool →
      root.RootSuccess ∧
      PoolRootEntrypointNoG2 sp (rootEnv root) pool cellBytes cellLamports
        rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost root)
    (hReadback : ∀ ix accounts sg b a ok body log,
      root = .call ix accounts sg b a ok body → ix.program_id = pool →
      processTraceAt7S sp (rootEnv root) pool accounts ix.data.slice [] = .ok (.Ok (), log) →
      SignedCopyTwoCpiReadbackRow32 rows.execute rows.unsigned rows.signed rows.verifier
        rows.writePost rows.lamportPost root.pre log)
    (sv : SplVaultSpec) (hValid : SplVaultSpecValid pool token system sv)
    (hShape : SplVaultShape pool token system sv root.pre) :
    SplVaultShape pool token system sv root.post ∧
    (splVaultAmount (root.post sv.vaultKey) < splVaultAmount (root.pre sv.vaultKey) →
      terminalRoot pool root ∧
      ∃ ix accounts sg b a ok body inputs,
        root = .call ix accounts sg b a ok body ∧
        ix.program_id = pool ∧
        ix.data.slice.val.take 4 = [65#u8, 83#u8, 81#u8, 56#u8] ∧
        (processAt7V sp.host) (rootEnv root) pool accounts ix.data.slice = .ok (.Ok ()) ∧
        pair_forest.load_terminal_inputs_v1 pool accounts ix.data.slice = .ok (.Ok inputs) ∧
        vault.is_native_sol_identity_v1 inputs.master.identity = .ok false ∧
        splPaid root sv inputs) := by
  by_cases hTerm : terminalRoot pool root
  · cases root with
    | atom _ _ => exact False.elim hTerm
    | seq _ _ => exact False.elim hTerm
    | call ix infos sg b a ok body =>
      obtain ⟨hProg, hTake⟩ := hTerm
      obtain ⟨hSucc, hEp⟩ := hPoolAtEnv ix infos sg b a ok body rfl hProg
      cases hEp with
      | mk ix' infos' sg' b' a' ok' body' hEq _ hProc hFaith hRow hEntryOwner hEntryData hEntryLamports =>
        cases hEq
        have hStep := spl_terminal_shape_and_debit rows hTokOwner hSplCpi
          (rootEnv (.call ix infos sg b a ok body)) infos ix.data.slice
          (.call ix infos sg b a ok body) hSucc hProc hFaith hRow
          hEntryOwner
          (fun i acc hi => (hEntryData i acc hi).symm)
          (fun i acc hi => (hEntryLamports i acc hi).symm)
          hTake (fun log hLog => hReadback ix infos sg b a ok body log rfl hProg hLog)
          sv hValid hShape
        refine ⟨hStep.1, fun hDb => ?_⟩
        obtain ⟨inputs, hLoad, hNotNat, hPaid⟩ := hStep.2 hDb
        exact ⟨⟨hProg, hTake⟩, ix, infos, sg, b, a, ok, body, inputs, rfl, hProg, hTake, hProc, hLoad, hNotNat, hPaid⟩
  · have hND := spl_nonterminal_preserves rows hUnseeded hCopyOA hDataEmpty hTransferPres hTokOwner hSplCpi
      hNonPool hNonSig hCls hTerm sv hValid hShape
    exact ⟨hND.1, fun hDb => False.elim (Nat.not_lt_of_le hND.2 hDb)⟩

/-- Lift `SplVaultShape` across a threaded list of roots (`Thread21`). -/
private theorem spl_thread_preserves_shape {sp : TerminalSpec}
    {pool token system : solana_pubkey.Pubkey}
    {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    (rows : DoubleSpendRowsE2ES sp pool token system cellBytes cellLamports)
    (hUnseeded : AspisE2E.PortH.L5.UnseededWritableRow)
    (hCopyOA : AspisE2E.Adopted20261213.CopyOwnerAndAccountFrame rows.signed)
    (hDataEmpty : ∀ ac, AspisE2E.Adopted20261213.DataIsEmptyLink cellBytes ac)
    (hTransferPres : ∀ st (log : List (Entry processor.SolanaPoolCpiRuntimeV1)),
      AspisE2E.PortH.L5.TransferPreservesRow system rows.unsigned rows.signed rows.verifier rows.writePost st log)
    (hTokOwner : TokenCpiOwnerWriteRow pool token system rows.unsigned rows.signed)
    (hSplCpi : SplTokenProgramPoolCpiRow pool token system rows.unsigned rows.signed)
    (rootEnv : Execution21 → InvocationSyscalls7)
    (roots : List Execution21) (s0 s1 : PhysicalAccountState)
    (hTh : Thread21 roots s0 s1)
    (hNonPool : ∀ r ∈ roots, NonPoolSplTokenCustodyRow pool token system r)
    (hNonSig : ∀ r ∈ roots, RootPdaNonSignerRow pool token system r)
    (hCls : ∀ r ∈ roots, RootClassE2ENoG3 sp pool cellBytes cellLamports rows.createExecute
      rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost r)
    (hPoolAtEnv : ∀ r ∈ roots, ∀ ix accounts sg b a ok body,
      r = .call ix accounts sg b a ok body → ix.program_id = pool →
      r.RootSuccess ∧
      PoolRootEntrypointNoG2 sp (rootEnv r) pool cellBytes cellLamports
        rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost r)
    (hRB : ∀ r ∈ roots, ∀ ix accounts sg b a ok body log,
      r = .call ix accounts sg b a ok body → ix.program_id = pool →
      processTraceAt7S sp (rootEnv r) pool accounts ix.data.slice [] = .ok (.Ok (), log) →
      SignedCopyTwoCpiReadbackRow32 rows.execute rows.unsigned rows.signed rows.verifier
        rows.writePost rows.lamportPost r.pre log)
    (sv : SplVaultSpec) (hValid : SplVaultSpecValid pool token system sv)
    (hShape : SplVaultShape pool token system sv s0) :
    SplVaultShape pool token system sv s1 ∧
    (∀ r ∈ roots, SplVaultShape pool token system sv r.pre ∧ SplVaultShape pool token system sv r.post) := by
  induction roots generalizing s0 with
  | nil =>
    cases hTh
    exact ⟨hShape, fun _ h => by cases h⟩
  | cons r rest ih =>
    cases hTh with
    | cons _ _ _ _ hPre hRest =>
      rw [← hPre] at hShape
      have hR := (spl_root_preserves_shape rows hUnseeded hCopyOA hDataEmpty hTransferPres hTokOwner hSplCpi
        (hNonPool r List.mem_cons_self) (hNonSig r List.mem_cons_self) rootEnv
        (hCls r List.mem_cons_self) (hPoolAtEnv r List.mem_cons_self) (hRB r List.mem_cons_self)
        sv hValid hShape).1
      obtain ⟨hEnd, hTail⟩ := ih r.post hRest
        (fun x hx => hNonPool x (List.mem_cons_of_mem _ hx))
        (fun x hx => hNonSig x (List.mem_cons_of_mem _ hx))
        (fun x hx => hCls x (List.mem_cons_of_mem _ hx))
        (fun x hx => hPoolAtEnv x (List.mem_cons_of_mem _ hx))
        (fun x hx => hRB x (List.mem_cons_of_mem _ hx)) hR
      refine ⟨hEnd, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hxRest
      · exact ⟨hShape, hR⟩
      · exact hTail x hxRest

/-- Lift `SplVaultShape` across a `Transactions13` sequence of observed transactions.
Records both end-of-sequence `SplVaultShape` AND `SplVaultShape` before/after every instruction
root of every committed transaction in `ts`. -/
theorem spl_sequence_preserves_shape {sp : TerminalSpec}
    {pool token system : solana_pubkey.Pubkey}
    {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    (rows : DoubleSpendRowsE2ES sp pool token system cellBytes cellLamports)
    (hUnseeded : AspisE2E.PortH.L5.UnseededWritableRow)
    (hCopyOA : AspisE2E.Adopted20261213.CopyOwnerAndAccountFrame rows.signed)
    (hDataEmpty : ∀ ac, AspisE2E.Adopted20261213.DataIsEmptyLink cellBytes ac)
    (hTransferPres : ∀ st (log : List (Entry processor.SolanaPoolCpiRuntimeV1)),
      AspisE2E.PortH.L5.TransferPreservesRow system rows.unsigned rows.signed rows.verifier rows.writePost st log)
    (hTokOwner : TokenCpiOwnerWriteRow pool token system rows.unsigned rows.signed)
    (hSplCpi : SplTokenProgramPoolCpiRow pool token system rows.unsigned rows.signed)
    (rootEnv : Execution21 → InvocationSyscalls7)
    (ts : List ObservedTransaction13) (before after : PhysicalAccountState)
    (hSeq : Transactions13 ts before after)
    (hNonPool : ∀ t ∈ ts, t.1.committed = true → ∀ r ∈ t.1.instructions, NonPoolSplTokenCustodyRow pool token system r)
    (hNonSig : ∀ t ∈ ts, t.1.committed = true → ∀ r ∈ t.1.instructions, RootPdaNonSignerRow pool token system r)
    (hTx : ∀ t ∈ ts, TxClassSharedE2ENoG3 sp pool system cellBytes cellLamports rows.createExecute
      rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost t)
    (hPoolAtEnv : ∀ t ∈ ts, t.1.committed = true → ∀ r ∈ t.1.instructions,
      ∀ ix accounts sg b a ok body,
        r = .call ix accounts sg b a ok body → ix.program_id = pool →
        r.RootSuccess ∧
        PoolRootEntrypointNoG2 sp (rootEnv r) pool cellBytes cellLamports
          rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost r)
    (hRB : ∀ t ∈ ts, t.1.committed = true → ∀ r ∈ t.1.instructions,
      ∀ ix accounts sg b a ok body log,
        r = .call ix accounts sg b a ok body → ix.program_id = pool →
        processTraceAt7S sp (rootEnv r) pool accounts ix.data.slice [] = .ok (.Ok (), log) →
        SignedCopyTwoCpiReadbackRow32 rows.execute rows.unsigned rows.signed rows.verifier
          rows.writePost rows.lamportPost r.pre log)
    (sv : SplVaultSpec) (hValid : SplVaultSpecValid pool token system sv)
    (hInit : SplVaultShape pool token system sv before) :
    SplVaultShape pool token system sv after ∧
    (∀ t ∈ ts, t.1.committed = true → ∀ r ∈ t.1.instructions,
      SplVaultShape pool token system sv r.pre ∧ SplVaultShape pool token system sv r.post) := by
  have hSysNeTok : system ≠ token := rows.builders.2.2.2.2.2.2.2 system token rows.systemId rows.tokenId
  induction ts generalizing before with
  | nil =>
    cases hSeq
    exact ⟨hInit, fun _ h => by cases h⟩
  | cons t rest ih =>
    obtain ⟨hBef, hRest⟩ := hSeq
    rw [← hBef] at hInit
    have hPostT : SplVaultShape pool token system sv t.1.after ∧
        (t.1.committed = true → ∀ r ∈ t.1.instructions,
          SplVaultShape pool token system sv r.pre ∧ SplVaultShape pool token system sv r.post) := by
      cases hTx t List.mem_cons_self with
      | failed hFail hRow =>
        have hND := failedTx_nonDebitingSpl (pool := pool) (token := token) (system := system) (sv := sv) hRow hFail hSysNeTok.symm hInit
        exact ⟨hND.1, fun hc => False.elim (Bool.false_ne_true (hFail.symm.trans hc))⟩
      | committed hCom hPre hTh hRoots =>
        have hEntry := (preprocess13_nonDebitingSpl (pool := pool) (token := token) (system := system) (sv := sv) hPre hSysNeTok.symm hInit).1
        obtain ⟨hAft, hAll⟩ := spl_thread_preserves_shape rows hUnseeded hCopyOA hDataEmpty hTransferPres
          hTokOwner hSplCpi rootEnv t.1.instructions t.1.entry t.1.after hTh
          (hNonPool t List.mem_cons_self hCom) (hNonSig t List.mem_cons_self hCom) hRoots
          (hPoolAtEnv t List.mem_cons_self hCom) (hRB t List.mem_cons_self hCom) sv hValid hEntry
        exact ⟨hAft, fun _ => hAll⟩
    obtain ⟨hFinal, hTail⟩ := ih t.1.after hRest
      (fun x hx => hNonPool x (List.mem_cons_of_mem _ hx))
      (fun x hx => hNonSig x (List.mem_cons_of_mem _ hx))
      (fun x hx => hTx x (List.mem_cons_of_mem _ hx))
      (fun x hx => hPoolAtEnv x (List.mem_cons_of_mem _ hx))
      (fun x hx => hRB x (List.mem_cons_of_mem _ hx))
      hPostT.1
    refine ⟨hFinal, fun x hx hc r hr => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hxRest
    · exact hPostT.2 hc r hr
    · exact hTail x hxRest hc r hr

/-- **SPL2-F2 & SPL2-F4 Impossibility of the Third-Program Authority Attack on Real Aspis SPL Vaults**:
Starting from ANY committed single-instruction 14-account SPL `AS8I` genesis transaction `initTx`
(where the canonical vault authority PDA `authority` begins System-owned at Solana genesis,
`authority ≠ system`, and `authority ≠ SOLANA_INCINERATOR_ID`), followed by ANY sequence `rest` of
observed transactions (`Transactions13 rest initTx.1.after after`):
1. `SplVaultSpecValid pool token system sv` is PROVED from the pinned `AS8I` code (never assumed);
2. `SplVaultShape pool token system sv` holds at `initTx.1.after`, at every intermediate committed
   instruction boundary `r.pre`/`r.post` in `rest`, and at `after`;
3. For EVERY third program `thirdProg ∉ {system, pool, token}`, `thirdProg` NEVER owns `sv.authority`
   at `initTx.1.after`, at `after`, or at any intermediate committed root in `rest`. -/
theorem as8i_spl_third_program_attack_impossible {sp : TerminalSpec}
    {pool token system : solana_pubkey.Pubkey}
    {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    (rows : DoubleSpendRowsE2ES sp pool token system cellBytes cellLamports)
    (hUnseeded : AspisE2E.PortH.L5.UnseededWritableRow)
    (hCopyOA : AspisE2E.Adopted20261213.CopyOwnerAndAccountFrame rows.signed)
    (hDataEmpty : ∀ ac, AspisE2E.Adopted20261213.DataIsEmptyLink cellBytes ac)
    (hTransferPres : ∀ st (log : List (Entry processor.SolanaPoolCpiRuntimeV1)),
      AspisE2E.PortH.L5.TransferPreservesRow system rows.unsigned rows.signed rows.verifier rows.writePost st log)
    (hTokOwner : TokenCpiOwnerWriteRow pool token system rows.unsigned rows.signed)
    (hSplCpi : SplTokenProgramPoolCpiRow pool token system rows.unsigned rows.signed)
    (rootEnv : Execution21 → InvocationSyscalls7)
    (initTx : ObservedTransaction13) (initRoot : Execution21)
    (ixInit : solana_instruction.Instruction) (infosInit : Slice solana_account_info.AccountInfo)
    (sgInit : List solana_pubkey.Pubkey) (bInit aInit : PhysicalAccountState) (okInit : Bool) (bodyInit : Execution21)
    (hInitCom : initTx.1.committed = true)
    (hInitSingle : initTx.1.instructions = [initRoot])
    (hInitTxCls : TxClassSharedE2ENoG3 sp pool system cellBytes cellLamports rows.createExecute
      rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost initTx)
    (hInitEq : initRoot = .call ixInit infosInit sgInit bInit aInit okInit bodyInit)
    (_hInitProg : ixInit.program_id = pool)
    (hInitAtEnv : initRoot.RootSuccess ∧
      PoolRootEntrypointNoG2 sp (rootEnv initRoot) pool cellBytes cellLamports
        rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost initRoot)
    (hInitRB : ∀ log, processTraceAt7S sp (rootEnv initRoot) pool infosInit ixInit.data.slice [] = .ok (.Ok (), log) →
      SignedCopyTwoCpiReadbackRow32 rows.execute rows.unsigned rows.signed rows.verifier
        rows.writePost rows.lamportPost initRoot.pre log)
    (hInitMagic : ixInit.data.val.take 4 = [65#u8, 83#u8, 56#u8, 73#u8])
    (hInitLen14 : infosInit.val.length = 14)
    (hGenesisSys : ∀ masterAcc authority bump,
      Slice.index_usize infosInit 0#usize = .ok masterAcc →
      vault.pool_v1_vault_authority_address pool masterAcc.key = .ok (authority, bump) →
      (initTx.1.before authority).copied_owner = system ∧
      authority ≠ system ∧
      (∀ inc, SOLANA_INCINERATOR_ID = .ok inc → authority ≠ inc))
    (rest : List ObservedTransaction13) (after : PhysicalAccountState)
    (hRestSeq : Transactions13 rest initTx.1.after after)
    (hNonPool : ∀ t ∈ rest, t.1.committed = true → ∀ r ∈ t.1.instructions, NonPoolSplTokenCustodyRow pool token system r)
    (hNonSig : ∀ t ∈ rest, t.1.committed = true → ∀ r ∈ t.1.instructions, RootPdaNonSignerRow pool token system r)
    (hRestTx : ∀ t ∈ rest, TxClassSharedE2ENoG3 sp pool system cellBytes cellLamports rows.createExecute
      rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost t)
    (hRestPoolAtEnv : ∀ t ∈ rest, t.1.committed = true → ∀ r ∈ t.1.instructions,
      ∀ ix accounts sg b a ok body,
        r = .call ix accounts sg b a ok body → ix.program_id = pool →
        r.RootSuccess ∧
        PoolRootEntrypointNoG2 sp (rootEnv r) pool cellBytes cellLamports
          rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost r)
    (hRestRB : ∀ t ∈ rest, t.1.committed = true → ∀ r ∈ t.1.instructions,
      ∀ ix accounts sg b a ok body log,
        r = .call ix accounts sg b a ok body → ix.program_id = pool →
        processTraceAt7S sp (rootEnv r) pool accounts ix.data.slice [] = .ok (.Ok (), log) →
        SignedCopyTwoCpiReadbackRow32 rows.execute rows.unsigned rows.signed rows.verifier
          rows.writePost rows.lamportPost r.pre log) :
    ∃ (masterAcc mintAcc vaultAcc : solana_account_info.AccountInfo)
      (authority : solana_pubkey.Pubkey) (vaultBump authorityBump : U8),
      Slice.index_usize infosInit 0#usize = .ok masterAcc ∧
      Slice.index_usize infosInit 9#usize = .ok mintAcc ∧
      Slice.index_usize infosInit 10#usize = .ok vaultAcc ∧
      vault.pool_v1_vault_token_account_address pool masterAcc.key = .ok (vaultAcc.key, vaultBump) ∧
      vault.pool_v1_vault_authority_address pool masterAcc.key = .ok (authority, authorityBump) ∧
      let sv : SplVaultSpec := ⟨vaultAcc.key, mintAcc.key, authority, initTx.1.after vaultAcc.key⟩
      SplVaultSpecValid pool token system sv ∧
      SplVaultShape pool token system sv initTx.1.after ∧
      SplVaultShape pool token system sv after ∧
      (∀ t ∈ rest, t.1.committed = true → ∀ r ∈ t.1.instructions,
        SplVaultShape pool token system sv r.pre ∧ SplVaultShape pool token system sv r.post) ∧
      (∀ thirdProg, thirdProg ≠ system → thirdProg ≠ pool → thirdProg ≠ token →
        (initTx.1.after sv.authority).copied_owner ≠ thirdProg ∧
        (after sv.authority).copied_owner ≠ thirdProg ∧
        ∀ t ∈ rest, t.1.committed = true → ∀ r ∈ t.1.instructions,
          (r.pre sv.authority).copied_owner ≠ thirdProg ∧
          (r.post sv.authority).copied_owner ≠ thirdProg) := by
  have hPrePost : initRoot.pre = initTx.1.entry ∧ initRoot.post = initTx.1.after ∧
      AspisContracts.RUNTIME_CUSTODY21.preprocess13 system initTx.1 := by
    cases hInitTxCls with
    | failed hFail _ => exact False.elim (Bool.false_ne_true (hFail.symm.trans hInitCom))
    | committed _ hPre hTh _ =>
      rw [hInitSingle] at hTh
      cases hTh with
      | cons _ _ _ _ h1 hRest =>
        generalize hAf : initTx.1.after = af at hRest
        cases hRest
        exact ⟨h1, rfl, hPre⟩
  obtain ⟨hPreEq, hPostEq, hPrep13⟩ := hPrePost
  have hGenAtRoot : ∀ masterAcc authority bump,
      Slice.index_usize infosInit 0#usize = .ok masterAcc →
      vault.pool_v1_vault_authority_address pool masterAcc.key = .ok (authority, bump) →
      (initRoot.pre authority).copied_owner = system ∧ authority ≠ system ∧
        (∀ inc, SOLANA_INCINERATOR_ID = .ok inc → authority ≠ inc) := by
    intro mA auth b hM hA
    obtain ⟨hBefSys, hNeS, hNeI⟩ := hGenesisSys mA auth b hM hA
    rw [hPreEq]
    exact ⟨(hPrep13.2 auth).1.trans hBefSys, hNeS, hNeI⟩
  obtain ⟨masterAcc, mintAcc, vaultAcc, authority, vBump, aBump,
    hM0, hM9, hV10, hVAddr, hAuthAddr, hValid, hShapeInit, _⟩ :=
    as8i_spl_establishes_full_valid_and_shape rows hUnseeded hCopyOA hDataEmpty hTransferPres
      hTokOwner hSplCpi (rootEnv initRoot) initRoot ixInit infosInit sgInit bInit aInit okInit bodyInit
      hInitEq hInitAtEnv.1 hInitAtEnv.2 hInitRB hInitMagic hInitLen14 hGenAtRoot
  rw [hPostEq] at hValid hShapeInit
  let sv : SplVaultSpec := ⟨vaultAcc.key, mintAcc.key, authority, initTx.1.after vaultAcc.key⟩
  obtain ⟨hShapeAfter, hShapeAll⟩ := spl_sequence_preserves_shape rows hUnseeded hCopyOA hDataEmpty
    hTransferPres hTokOwner hSplCpi rootEnv rest initTx.1.after after hRestSeq hNonPool hNonSig
    hRestTx hRestPoolAtEnv hRestRB sv hValid hShapeInit
  have hNoThird : ∀ (st : PhysicalAccountState), SplVaultShape pool token system sv st →
      ∀ thirdProg, thirdProg ≠ system → thirdProg ≠ pool → thirdProg ≠ token →
        (st sv.authority).copied_owner ≠ thirdProg := by
    intro st hS tp h1 h2 h3 hEq
    rcases hS.2.2.2.1 with hSys | hPool | hTok
    · exact h1 (hEq.symm.trans hSys)
    · exact h2 (hEq.symm.trans hPool)
    · exact h3 (hEq.symm.trans hTok)
  exact ⟨masterAcc, mintAcc, vaultAcc, authority, vBump, aBump,
    hM0, hM9, hV10, hVAddr, hAuthAddr, hValid, hShapeInit, hShapeAfter, hShapeAll,
    fun tp h1 h2 h3 =>
      ⟨hNoThird _ hShapeInit tp h1 h2 h3,
       hNoThird _ hShapeAfter tp h1 h2 h3,
       fun t ht hc r hr =>
         ⟨hNoThird _ (hShapeAll t ht hc r hr).1 tp h1 h2 h3,
          hNoThird _ (hShapeAll t ht hc r hr).2 tp h1 h2 h3⟩⟩⟩

/-! ## 5. M-F2-7 SPL Payout Binding & SPL Failure Events -/

/-- Exact M-F2-7 payout binding between a physical SPL Token Pool debit on `root` and an
extracted valid spend witness `(decoded, w)` from an accepted campaign submission `r ∈ runs`
(exact mirror of `E2ETheoremAStatement.BoundNativePayoutWitness`). -/
def BoundSplPayoutWitness
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (pool : solana_pubkey.Pubkey) (sv : SplVaultSpec)
    (runs : List (Submission Bytes State EntryContext Bool))
    (coins : GSConcreteByteDecoderBank.RawCoins)
    (root : Execution21) : Prop :=
  match root with
  | .call ix accounts _ b _ _ _ =>
    ix.program_id = pool ∧
    ∃ (r : Submission Bytes State EntryContext Bool)
      (inputs : pair_forest.TerminalInputsV1)
      (decoded : R0P.Public AspisV8R15.ExactTowerBase.M31Exact)
      (w : Wspend)
      (decimals : U8) (unit : U64),
      r ∈ runs ∧
      r.reply = true ∧
      SemanticPublicWire.parsePublic (callerImage d r.context).statement.pubBytes = some decoded ∧
      AspisRR.RoundKS83.extractWords (view (rustRunView d r)).2.1.1
        (AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D (view (rustRunView d r)))
        coins = some w ∧
      SpendRelation.Rspend decoded w ∧
      pair_forest.load_terminal_inputs_v1 pool accounts ix.data.slice = .ok (.Ok inputs) ∧
      vault.is_native_sol_identity_v1 inputs.master.identity = .ok false ∧
      solana_pubkey.Pubkey.new_from_array inputs.master.identity.asset_mint = .ok sv.mint ∧
      (∃ ms : vault.LegacyMintV1,
        vault.parse_legacy_mint_v1 (b sv.mint).copied_data.deref = .ok (.Ok ms) ∧
        ms.decimals = decimals) ∧
      vault.value_unit_from_decimals decimals = .ok (.Ok unit) ∧
      (∃ ma ca,
        Slice.index_usize accounts 0#usize = .ok ma ∧
        Slice.index_usize accounts 1#usize = .ok ca ∧
        pair_forest.decode_terminal_checkpoint_box_v1 pool ma.key ca = .ok (.Ok inputs.checkpoint) ∧
        solana_pubkey.Pubkey.to_bytes ma.key = .ok inputs.master.identity.pool) ∧
      solana_pubkey.Pubkey.to_bytes pool = .ok inputs.request.pool_program ∧
      inputs.master.identity.pool = terminalPoolBytes inputs.request ∧
      inputs.master.identity.deployment_domain = terminalDeploymentDomain inputs.request ∧
      inputs.master.identity.asset_id = terminalAssetId inputs.request ∧
      inputs.checkpoint.master = inputs.master.identity.pool ∧
      inputs.checkpoint.deployment_domain = inputs.master.identity.deployment_domain ∧
      inputs.checkpoint.checkpoint_sequence = terminalAnchorSeq inputs.request ∧
      inputs.checkpoint.global_root = terminalAnchorRoot inputs.request ∧
      decoded.pool = bytes32List inputs.master.identity.pool ∧
      decoded.deploymentDomain = bytes32List inputs.master.identity.deployment_domain ∧
      decoded.assetId = m31ToExact inputs.master.identity.asset_id ∧
      decoded.anchor = digest12ToM31 inputs.checkpoint.global_root ∧
      decoded.nullifier = digest12ToM31 (terminalNullifier inputs.request) ∧
      ((∃ pub dest,
          inputs.request.public = .Withdrawal pub ∧
          decoded.variant = .withdrawal ∧
          splExactDebit root sv (w.outputValue.val + decoded.fee_amount.val) unit ∧
          splCredited root sv dest pub.destination_token_account pub.amount unit ∧
          decoded.destination = some (bytes32List pub.destination_token_account) ∧
          w.outputValue.val = pub.amount.val ∧
          decoded.fee_amount.val = pub.fee_amount.val ∧
          decoded.fee_payout_token_account = bytes32Fn pub.fee_payout_token_account ∧
          (pub.fee_amount = 0#u32 ∨
            ∃ payout, dest ≠ payout ∧
              splCredited root sv payout pub.fee_payout_token_account pub.fee_amount unit) ∧
          w.inputValue.val = pub.amount.val + w.changeValue.val + pub.fee_amount.val) ∨
       (∃ pub payout,
          inputs.request.public = .PrivateTransfer pub ∧
          decoded.variant = .privateTransfer ∧
          decoded.destination = none ∧
          decoded.withdrawalAmount = none ∧
          splExactDebit root sv decoded.fee_amount.val unit ∧
          splCredited root sv payout pub.fee_payout_token_account pub.fee_amount unit ∧
          decoded.fee_amount.val = pub.fee_amount.val ∧
          decoded.fee_payout_token_account = bytes32Fn pub.fee_payout_token_account ∧
          w.inputValue.val = w.outputValue.val + w.changeValue.val + pub.fee_amount.val))
  | _ => False

/-- Event A1-SPL (Unearned or unbound SPL token payout): exact mirror of `UnearnedNativePayout`. -/
def UnearnedSplPayout
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (adv : Adversary Bytes State EntryContext) (kV : Nat)
    (pool : solana_pubkey.Pubkey)
    (ts : (Bytes → State) → List ObservedTransaction13)
    (spls : List SplVaultSpec)
    (H : Bytes → State) (coins : GSConcreteByteDecoderBank.RawCoins) : Prop :=
  ∃ sv ∈ spls, ∃ t ∈ ts H, t.1.committed = true ∧
    ∃ e ∈ t.1.instructions,
      splVaultAmount (e.post sv.vaultKey) < splVaultAmount (e.pre sv.vaultKey) ∧
      ¬ BoundSplPayoutWitness D d pool sv (campaignRunsV D d adv kV H) coins e

/-- Core failure event of Theorem A5-SPL (no Poseidon2 assumption): exact mirror of `TheoremA3BadCore`. -/
def TheoremA3BadCoreSpl
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (adv : Adversary Bytes State EntryContext) (kV : Nat)
    (dc : DataCells) (lc : LamportCells)
    (cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8)
    (refBytes : AspisX1.core.cell.Ref (Slice U8) → Slice U8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes1 refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    (pool token system : solana_pubkey.Pubkey)
    (cellBytes : PoolCellBytes) (cellLamports : PoolCellLamports)
    (fullTs campTxs : (Bytes → State) → List ObservedTransaction13)
    (spls : List SplVaultSpec)
    (H : Bytes → State) (coins : GSConcreteByteDecoderBank.RawCoins) : Prop :=
  UnearnedSplPayout D d adv kV pool campTxs spls H coins ∨
  UnauthenticatedRootHistory D d ContractAny adv kV dc lc cellBytes1 refBytes
    borrow deref pool token system cellBytes cellLamports fullTs H coins ∨
  DuplicateNullifier pool fullTs H

/-- Full failure event of Theorem A5-SPL: exact mirror of `TheoremA3Bad`. -/
def TheoremA3BadSpl
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (adv : Adversary Bytes State EntryContext) (kV : Nat)
    (dc : DataCells) (lc : LamportCells)
    (cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8)
    (refBytes : AspisX1.core.cell.Ref (Slice U8) → Slice U8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes1 refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    (pool token system : solana_pubkey.Pubkey)
    (cellBytes : PoolCellBytes) (cellLamports : PoolCellLamports)
    (fullTs campTxs : (Bytes → State) → List ObservedTransaction13)
    (spls : List SplVaultSpec)
    (H : Bytes → State) (coins : GSConcreteByteDecoderBank.RawCoins) : Prop :=
  TheoremA3BadCoreSpl D d ContractAny adv kV dc lc cellBytes1 refBytes
    borrow deref pool token system cellBytes cellLamports fullTs campTxs spls H coins ∨
  SameNoteDoubleSpend D d ContractAny adv kV dc lc cellBytes1 refBytes
    borrow deref pool token system cellBytes cellLamports fullTs H coins

private theorem nat_eq_of_m31_cast_eq_spl {a b : Nat}
    (ha : a < 2147483647) (hb : b < 2147483647)
    (h : (a : AspisV8R15.ExactTowerBase.M31Exact) = (b : AspisV8R15.ExactTowerBase.M31Exact)) :
    a = b := by
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  have h1 : a % AspisV8R15.ExactTowerBase.P = a := Nat.mod_eq_of_lt ha
  have h2 : b % AspisV8R15.ExactTowerBase.P = b := Nat.mod_eq_of_lt hb
  rw [h1, h2] at hv
  exact hv

/-- **Main M-F2-7 SPL Payout Binding Theorem (`spl_payout_binding_of_debit`)**:
Exact SPL analogue of `E2ETheoremAPayoutBinding.payout_binding_of_debit`. -/
theorem spl_payout_binding_of_debit
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (H : Bytes → State)
    (pool : solana_pubkey.Pubkey) (sv : SplVaultSpec)
    (ix : solana_instruction.Instruction)
    (accounts : Slice solana_account_info.AccountInfo)
    (sg : List solana_pubkey.Pubkey)
    (b a : PhysicalAccountState) (ok : Bool) (body : Execution21)
    (inputs : pair_forest.TerminalInputsV1)
    (runs : List (Submission Bytes State EntryContext Bool))
    (coins : GSConcreteByteDecoderBank.RawCoins)
    (hProg : ix.program_id = pool)
    (hLoad : pair_forest.load_terminal_inputs_v1 pool accounts ix.data.slice = .ok (.Ok inputs))
    (hNotNat : vault.is_native_sol_identity_v1 inputs.master.identity = .ok false)
    (hPaid : splPaid (.call ix accounts sg b a ok body) sv inputs)
    (hSub : ∃ r ∈ runs, OracleTerminalVerifierCall H pool accounts ix.data.slice r.context)
    (hShadow : ∀ r ∈ runs, r.reply = rustVerdict H r.context)
    (hNoFail : ¬ AspisBlitzRustEmb.rustFails D d runs coins) :
    BoundSplPayoutWitness D d pool sv runs coins (.call ix accounts sg b a ok body) := by
  obtain ⟨hMaCa, hProgBytes, hMPool, hMDep, hMAsset, hCkM, hCkDep, hCkSeq, hCkRoot⟩ :=
    load_terminal_inputs_full_extract pool accounts ix.data.slice inputs hLoad
  obtain ⟨r, hrMem, hCall⟩ := hSub
  obtain ⟨inputs', requestBytes, bytes, hLoad', hEnc, hData, hStage⟩ := hCall
  have hInpEq : inputs' = inputs :=
    core.result.Result.Ok.inj (Result.ok_injective (hLoad'.symm.trans hLoad))
  subst inputs'
  obtain ⟨hVerd, _, himg⟩ :=
    stage2_entry_ok_rustVerdict_true D d ContractAny H r.context bytes hStage
  have hReply : r.reply = true := (hShadow r hrMem).trans hVerd
  have hNotNode : ¬ AspisRR.RoundKSC2.nodeFails D (rustRunView d r) coins :=
    fun hf => hNoFail ⟨r, hrMem, hf⟩
  have hExtNe : AspisRR.RoundKS83.extractWords (view (rustRunView d r)).2.1.1
      (AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D (view (rustRunView d r)))
      coins ≠ none := by
    intro hNone
    exact hNotNode ⟨hReply, hNone⟩
  cases hExt : AspisRR.RoundKS83.extractWords (view (rustRunView d r)).2.1.1
      (AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D (view (rustRunView d r)))
      coins with
  | none => exact absurd hExt hExtNe
  | some w =>
    obtain ⟨decoded, hParse, hRspend⟩ := extractWords_some_valid _ _ coins w hExt
    have hReqSub : RequestSubmittedAt H inputs.request r.context :=
      ⟨requestBytes, bytes, hEnc, hData, hStage⟩
    have hCore : CoreAgree decoded (terminalInputsToPublic inputs) :=
      decoded_coreAgree H inputs r.context hReqSub (callerImage d r.context) decoded himg hParse
    obtain ⟨hVar, hAnc, hNul, hAss, _hRec, _hChg, hWA, hDest, hPoolEq, hDepEq, hFeeEq, hFeePayEq⟩ := hCore
    have hPoolMatch : decoded.pool = bytes32List inputs.master.identity.pool := by
      rw [hPoolEq, hMPool]
      unfold terminalInputsToPublic terminalPoolBytes bytes32List
      cases inputs.request.public <;> rfl
    have hDepMatch : decoded.deploymentDomain = bytes32List inputs.master.identity.deployment_domain := by
      rw [hDepEq, hMDep]
      unfold terminalInputsToPublic terminalDeploymentDomain bytes32List
      cases inputs.request.public <;> rfl
    have hAssetMatch : decoded.assetId = m31ToExact inputs.master.identity.asset_id := by
      rw [hAss, hMAsset]
      unfold terminalInputsToPublic terminalAssetId
      cases inputs.request.public <;> rfl
    have hAnchorMatch : decoded.anchor = digest12ToM31 inputs.checkpoint.global_root := by
      rw [hAnc, hCkRoot]
      exact terminalInputsToPublic_anchor inputs
    have hNullMatch : decoded.nullifier = digest12ToM31 (terminalNullifier inputs.request) := by
      rw [hNul]
      unfold terminalInputsToPublic terminalNullifier
      cases inputs.request.public <;> rfl
    obtain ⟨decimals, unit, hAssetMint, hMintDec, hUnit, hPaidBody⟩ := hPaid
    refine ⟨hProg, r, inputs, decoded, w, decimals, unit, hrMem, hReply, hParse, hExt, hRspend,
      hLoad, hNotNat, hAssetMint, hMintDec, hUnit, hMaCa, hProgBytes, hMPool, hMDep, hMAsset, hCkM, hCkDep, hCkSeq, hCkRoot,
      hPoolMatch, hDepMatch, hAssetMatch, hAnchorMatch, hNullMatch, ?_⟩
    rcases hPaidBody with ⟨pub, dest, hPub, hExDb, hCredDest, hFeeCase⟩ | ⟨pub, payout, hPub, hExDb, hCredPay⟩
    · have hDecVar : decoded.variant = .withdrawal := by
        rw [hVar]; unfold terminalInputsToPublic; rw [hPub]
      have hDecDest : decoded.destination = some (bytes32List pub.destination_token_account) := by
        rw [hDest]; unfold terminalInputsToPublic; rw [hPub]; rfl
      have hDecWA : decoded.withdrawalAmount = some (m31ToExact pub.amount) := by
        rw [hWA]; unfold terminalInputsToPublic; rw [hPub]
      have hDecFee : decoded.fee_amount.val = pub.fee_amount.val := by
        have hf : decoded.fee_amount = ⟨pub.fee_amount.val, pub.fee_amount.hBounds⟩ := by
          rw [hFeeEq]; unfold terminalInputsToPublic; rw [hPub]
        exact congrArg Fin.val hf
      have hDecFeePay : decoded.fee_payout_token_account = bytes32Fn pub.fee_payout_token_account := by
        rw [hFeePayEq]; unfold terminalInputsToPublic; rw [hPub]; rfl
      have hCanonAmt : pub.amount.val < 2147483647 := by
        obtain ⟨s0, pub0, proof0, hci0, _⟩ :=
          AspisBlitzRustConvW5.entry_caller_inputs (finish (dig H))
            r.context.program_id r.context.accounts r.context.data r.context.current_slot bytes hStage
        obtain ⟨validated, hval_v, hs0, hpub_v⟩ := callerInputs_validate_eq r.context s0 pub0 proof0 hci0
        subst hs0
        obtain ⟨req_v, auth, scanned, _, hdec_v, _, hrecon, _⟩ :=
          AspisRefine.Adapter.validate_asq8_success r.context.program_id r.context.accounts r.context.data
            r.context.current_slot validated hval_v
        have hstmt_eq :=
          AspisRefine.Adapter.reconstruct_asq8_statement_success req_v auth scanned.candidate_afterstate
            validated.statement hrecon
        unfold AspisRefine.Adapter.reconstructedStatement at hstmt_eq
        have hreq_map : AspisRefine.Payment.Codecs.poolPoolV1PairForestTerminalRequestV1 req_v = inputs.request :=
          AspisE2E.CodecBridge.pool_encode_verifier_decode_eq inputs.request requestBytes
            r.context.data req_v hEnc hData hdec_v
        obtain ⟨s', pub', proof', hci', hinput_img⟩ := himg
        obtain ⟨val', hval', hs', hpub'⟩ := callerInputs_validate_eq _ s' pub' proof' hci'
        have hval_eq : val' = validated :=
          core.result.Result.Ok.inj (Result.ok_injective (hval'.symm.trans hval_v))
        subst hval_eq; subst hs'
        have hpub'_eq : pub' = pub0 := Result.ok_injective (hpub'.symm.trans hpub_v)
        subst hpub'_eq
        cases hrv : req_v.public with
        | PrivateTransfer pv =>
          have hcontra : inputs.request.public = .PrivateTransfer (poolPoolV1PrivateTransferPublicV1 pv) := by
            rw [← hreq_map]; simp [poolPoolV1PairForestTerminalRequestV1, poolPoolV1PairForestTerminalPaymentV1, hrv]
          rw [hPub] at hcontra; cases hcontra
        | Withdrawal pv =>
          have hpw : poolPoolV1WithdrawalPublicV1 pv = pub := by
            have heq : inputs.request.public = .Withdrawal (poolPoolV1WithdrawalPublicV1 pv) := by
              rw [← hreq_map]; simp [poolPoolV1PairForestTerminalRequestV1, poolPoolV1PairForestTerminalPaymentV1, hrv]
            rw [hPub] at heq; cases heq; rfl
          rw [hrv] at hstmt_eq
          have hpub_eq : pub' = .Withdrawal pv
              (AspisRefine.Adapter.authenticatedCommon auth scanned.candidate_afterstate).lane_transition := by
            rw [hstmt_eq] at hpub_v
            simp only [AspisX1.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalStatementV1.semantic_public] at hpub_v
            exact (Result.ok_injective hpub_v).symm
          rw [hpub_eq] at hinput_img
          obtain ⟨mpub, _, habs, _, _, hstmt_mpub, _⟩ := hinput_img
          have hParse' : SemanticPublicWire.parsePublic mpub.pubBytes = some decoded := by
            rw [← hstmt_mpub]; exact hParse
          have hc := (emitted_withdrawal_decoded_eq pv _ mpub decoded habs hParse').2
          have hAmtEq : pub.amount = pv.amount := by rw [← hpw]; rfl
          rw [hAmtEq]; exact hc
      have hOutEq : w.outputValue.val = pub.amount.val := by
        have hvout := hRspend.2.2.2.2.1
        unfold SpendRelation.variantOutput at hvout
        rw [hDecVar, hDecWA] at hvout
        have hM31Eq : (w.outputValue.val : AspisV8R15.ExactTowerBase.M31Exact) =
            (pub.amount.val : AspisV8R15.ExactTowerBase.M31Exact) := (Option.some.inj hvout).symm
        have hOutLt : w.outputValue.val < 2147483647 := by have := w.outputValue.isLt; omega
        exact nat_eq_of_m31_cast_eq_spl hOutLt hCanonAmt hM31Eq
      have hCons : w.inputValue.val = pub.amount.val + w.changeValue.val + pub.fee_amount.val := by
        have hb := hRspend.2.2.1
        rw [hOutEq, hDecFee] at hb
        exact hb
      refine Or.inl ⟨pub, dest, hPub, hDecVar, ?_, hCredDest, hDecDest, hOutEq, hDecFee, hDecFeePay, hFeeCase, hCons⟩
      rw [hOutEq, hDecFee]
      exact hExDb
    · have hDecVar : decoded.variant = .privateTransfer := by
        rw [hVar]; unfold terminalInputsToPublic; rw [hPub]
      have hDecDest : decoded.destination = none := by
        rw [hDest]; unfold terminalInputsToPublic; rw [hPub]
      have hDecWA : decoded.withdrawalAmount = none := by
        rw [hWA]; unfold terminalInputsToPublic; rw [hPub]
      have hDecFee : decoded.fee_amount.val = pub.fee_amount.val := by
        have hf : decoded.fee_amount = ⟨pub.fee_amount.val, pub.fee_amount.hBounds⟩ := by
          rw [hFeeEq]; unfold terminalInputsToPublic; rw [hPub]
        exact congrArg Fin.val hf
      have hDecFeePay : decoded.fee_payout_token_account = bytes32Fn pub.fee_payout_token_account := by
        rw [hFeePayEq]; unfold terminalInputsToPublic; rw [hPub]; rfl
      have hCons : w.inputValue.val = w.outputValue.val + w.changeValue.val + pub.fee_amount.val := by
        have hb := hRspend.2.2.1
        rw [hDecFee] at hb
        exact hb
      refine Or.inr ⟨pub, payout, hPub, hDecVar, hDecDest, hDecWA, ?_, hCredPay, hDecFee, hDecFeePay, hCons⟩
      rw [hDecFee]
      exact hExDb

#print axioms spl_fee_settle_single_step
#print axioms spl_terminal_frames
#print axioms spl_terminal_shape_and_debit
#print axioms spl_sequence_preserves_shape
#print axioms spl_payout_binding_of_debit

end AspisE2E.Spl
