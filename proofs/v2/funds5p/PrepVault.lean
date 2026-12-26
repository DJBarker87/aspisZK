import funds5.Terminal
import funds5.Deposit
import funds5.Creation
import funds5.Frame
import funds5.Sentinel
import funds5.Custody
import funds5.Credit
import funds4.Cost3Soundness24

/-!
# Vault Preparation Credit Exclusion, Preparation-Free Native Custody, and Proposed Unsigned Readback (`PrepVault`)

Attacks the first OPEN row of `FUNDS5.md` (`hPagePrepVaultSame`, `hMarkerPrepVaultSame`, and
unsigned `hReadback`) against the frozen `V2-PIN-3` Pool translation (`AspisV2Pool/Funs.lean`
SHA-256 `d9243c1d...`):

1. **Unconditional elimination of `hPagePrepVaultSame` and `hMarkerPrepVaultSame` from native
   funds conservation and solvency (CLOSED, zero new runtime rows)**:
   - On `AS2D`, `plan_native_deposit_transfer_from_identity_v1` snapshots `vault_before` at `pre`
     and `settle_deposit_transfer_24` checks `vault_after = vault_before + 1_000_000 * amount`
     directly against that pre-state value (`settle_deposit_transfer_native_from_pre`). Equality
     `(sPagePrep nv.vaultKey).copied_lamports = (pre nv.vaultKey).copied_lamports` cancels out
     and is never needed.
   - On `ASQ2`, `plan_custody_transfers_w24` runs at `pre` before `prepare_marker_account_24`
     (`pair_forest_w24.rs:1734-1759`), ensuring `nv.rentMin + debit ≤ (pre nv.vaultKey).lamports`.
     The owner-adopted `AtomPoolOwnerWriteRow24` across preparation and verifier CPI already gives
     `(pre nv.vaultKey).lamports ≤ (sMarkerPrep nv.vaultKey).lamports`. Splitting the vault
     transition into `[.neutral (pre → sMarkerPrep), .terminal wd fee (sMarkerPrep → post)]`
     constructs an exact `PinnedV2PoolRun24` (`prepFreeTrace_to_pinnedV2PoolRun24`) with zero
     `hPagePrepVaultSame`, zero `hMarkerPrepVaultSame`, and zero new runtime rows.
2. **Dispatch-and-ownership exclusion of vault accounts from preparation CPIs (frozen `d9243c1d`)**:
   - Unfolds `processor.require_payer_owner_and_system_program_v1`,
     `processor.fresh_account_creation_amounts_v1`,
     `pair_forest_w24.prepare_deposit_writable_page_24`,
     `pair_forest_w24.prepare_fresh_deposit_page_24`, and
     `pair_forest_w24.prepare_marker_account_24`.
   - Proves that whenever a System CPI runs during page or marker preparation, every account in
     its CPI slice has key distinct from `nv.vaultKey` (`payer.owner = system ≠ program_id`,
     `page/marker.owner = system ≠ program_id`, `master` data length `384 ≠ 0`, and
     `system_acct.key = system ≠ nv.vaultKey`).
3. **Guarded, `AS2D`-scoped unsigned `hReadback` (`NativeCopy` and SPL `CreditReadback`, PROPOSED ONLY)**:
   - Defines **PROPOSED ONLY** `UnsignedCopyTwoCallReadbackParam24` with embedded Agave 4.2.1
     pairwise-distinct-keys (`SliceDistinctKeys24`) and writability (`InstructionAccountWritable24`)
     guards, and scopes `UnsignedCopyTwoCallReadbackProposed24` explicitly to `AS2D`
     `pair_forest_w24.settle_deposit_transfer_24` call occurrences (`As2dSettleDepositCallSite24`),
     matching V1's owner-adopted `UnsignedCopyTwoVaultReadback`.
   - Proves pairwise-distinct keys directly on frozen `d9243c1d`
     `exact_native_deposit_transfer_account_infos_v1` and `exact_transfer_account_infos_v1`,
     retains non-vacuous two-deposit, transition-function, same-`ix`/distinct-`infos`, and
     refutability witnesses, and derives both `NativeCopy` and `CreditReadback`.
4. **PIN-3 wire-consistent import cone**:
   - Legacy `prepFree_conditional_funds_Q96` (which routed through unported PIN-2 `refine/` and
     `iff/TopIff` `.olean`s via `funds5.Bound`) is excluded from this module and marked PIN-2
     evidence only; the PIN-3 conditional funds headline is `V2.Funds5P.Pin3Bridge.pin3_conditional_funds_Q96`.

Zero `sorry`, zero `native_decide`, zero new Lean `axiom` declarations.
-/

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option linter.constructorNameAsVariable false

namespace V2.Funds5P

open scoped Classical V2.Sound.Concrete
open Aeneas Aeneas.Std Aeneas.Std.Result
open AspisV2Pool
open AspisV2Pool.pair_forest_w24
open AspisV2Pool.aspis_statement.pool_v1.f5w24_types
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Cost2.Security V2.Cost3 V2.Cost3.Security
open V2.Funds.DoubleSpend V2.Funds.BoundedCollision V2.Funds.MerkleForest24 V2.Funds.UtxoConservation24
open V2.Funds2.RuntimeRows24 V2.Funds2.MarkerUniqueness24 V2.Funds2.VaultCustody24
open V2.Funds2.CheckpointProvenance24 V2.Funds2.SoundnessReduction24 V2.Funds2.TheoremA5V2Pin2
open V2.Funds3.Poseidon24Match V2.Funds3.AirToSpend24 V2.Funds3.CpiBridgeO5 V2.Funds3.WholeDispatch24
open V2.Funds4.Cost3Soundness24 V2.Funds4.NativePoolHandlers24
open V2.Funds5

/-! ## 1. Unconditional Elimination of `hPagePrepVaultSame` and `hMarkerPrepVaultSame` (Zero New Rows) -/

/-- Native-SOL deposit settlement without `hPagePrepVaultSame`: `plan.vault_before` is snapshotted
at `sBeforePrep` (the instruction entry state), and `validate_exact_native_deposit_delta_v1` checks
`sPost(nv).lamports = plan.vault_before + 1_000_000 * amt` directly against `sBeforePrep`. -/
theorem settle_deposit_transfer_native_from_pre
    {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (hEq : PoolPubkeyEqRow) (program_id : solana_pubkey.Pubkey)
    (runtime runtime' : R)
    (accounts : Slice solana_account_info.AccountInfo) (token_start : Usize)
    (plan : vault.NativeDepositTransferPlanV1)
    (amt : Nat)
    {natives : List NativeVaultSpec24} {nv : NativeVaultSpec24}
    (sBeforePrep sPagePrep sPost : PhysicalAccountState24)
    (hPlanVault : plan.vault = nv.vaultKey)
    (hPlanBef : plan.vault_before = (sBeforePrep nv.vaultKey).copied_lamports)
    (hPlanAmt : plan.amount.val = amt * NATIVE_SOL_UNIT)
    (hPlanAdd : plan.vault_after.val = plan.vault_before.val + plan.amount.val)
    (hPrepCpi : AtomPoolOwnerWriteRow24 program_id sBeforePrep sPagePrep)
    (hSettle : pair_forest_w24.settle_deposit_transfer_24 inst program_id runtime accounts
      token_start (pair_forest_w24.DepositTransferPlan24.Native plan) = .ok (.Ok (), runtime'))
    (hSysCpi : AtomPoolOwnerWriteRow24 program_id sPagePrep sPost)
    (hReadback : ∀ (src_after vault_after : account_write.AccountCopyV1),
      (∃ slice v,
        core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
          solana_account_info.AccountInfo) accounts
          { start := token_start, «end» := Usize.wrapping_add token_start 3#usize } = .ok slice ∧
        (∃ back, vault.exact_native_deposit_transfer_account_infos_v1 slice = .ok (.Ok v, back)) ∧
        inst.invoke_copy_two_v1 runtime plan.instruction (Array.to_slice v) 0#usize 1#usize =
          .ok (.Ok (src_after, vault_after), runtime')) →
      SignedCopyCpiReadbackRow24 sPost plan.vault vault_after) :
    (∀ k, MarkerOccupied24 program_id sBeforePrep k → MarkerOccupied24 program_id sPost k) ∧
    (∀ nv' ∈ natives, NativeVaultAccountSafe24 program_id nv' sBeforePrep →
      NativeVaultAccountSafe24 program_id nv' sPost ∧
      if nv' = nv then
        (sBeforePrep nv'.vaultKey).copied_lamports.val + NATIVE_SOL_UNIT * amt ≤
          (sPost nv'.vaultKey).copied_lamports.val
      else
        (sBeforePrep nv'.vaultKey).copied_lamports.val ≤
          (sPost nv'.vaultKey).copied_lamports.val) := by
  unfold pair_forest_w24.settle_deposit_transfer_24 at hSettle
  dsimp only at hSettle
  rw [result_lift_eq_ok, bind_ok] at hSettle
  rw [std_bind_eq_ok_iff] at hSettle; obtain ⟨slice, hSlice, hSettle⟩ := hSettle
  rw [std_bind_eq_ok_iff] at hSettle; obtain ⟨⟨rV, backV⟩, hrV, hSettle⟩ := hSettle
  dsimp only [Aeneas.Std.uncurry] at hSettle
  cases rV with
  | Err e => simp at hSettle
  | Ok v =>
    dsimp only at hSettle
    rw [result_lift_eq_ok, bind_ok] at hSettle
    rw [std_bind_eq_ok_iff] at hSettle; obtain ⟨⟨r1, rt1⟩, hr1, hSettle⟩ := hSettle
    dsimp only [Aeneas.Std.uncurry] at hSettle
    rw [std_bind_eq_ok_iff] at hSettle; obtain ⟨cf, hcf, hSettle⟩ := hSettle
    cases r1 with
    | Err e =>
      rw [try_branch_err] at hcf
      rw [show cf = .Break (.Err e) by simpa using hcf.symm] at hSettle
      rw [std_bind_eq_ok_iff] at hSettle; obtain ⟨r2, hr2, hPair⟩ := hSettle
      have hOkEq : r2 = .Ok () := congrArg Prod.fst (Result.ok_injective hPair)
      exact False.elim (from_residual_err_ne_ok _ e () (hr2.trans (by rw [hOkEq])))
    | Ok pairAfter =>
      obtain ⟨src_after, vault_after⟩ := pairAfter
      rw [try_branch_ok] at hcf
      rw [show cf = .Continue (src_after, vault_after) by simpa using hcf.symm] at hSettle
      dsimp only [Aeneas.Std.uncurry] at hSettle
      rw [std_bind_eq_ok_iff] at hSettle; obtain ⟨r2, hr2, hPair⟩ := hSettle
      have hRtEq : rt1 = runtime' := congrArg Prod.snd (Result.ok_injective hPair)
      have hR2Ok : r2 = .Ok () := congrArg Prod.fst (Result.ok_injective hPair)
      subst hRtEq; subst hR2Ok
      have ⟨hLampEq, hOwnEq, hEmpEq⟩ :=
        validate_exact_native_deposit_delta_sound hEq program_id slice plan src_after vault_after hr2
      have hRb : vault_after = sPost plan.vault :=
        hReadback src_after vault_after ⟨slice, v, hSlice, ⟨backV, hrV⟩, hr1⟩
      rw [hPlanVault] at hRb
      refine ⟨fun k hk => markerOccupied_preserved_nonPool hSysCpi (markerOccupied_preserved_nonPool hPrepCpi hk), ?_⟩
      intro nv' _ hSafePre
      by_cases hEqNv : nv' = nv
      · subst hEqNv
        have hPostLamp : (sPost nv'.vaultKey).copied_lamports = plan.vault_after := by
          rw [← hRb]; exact hLampEq
        have hPostOwn : (sPost nv'.vaultKey).copied_owner = program_id := by
          rw [← hRb]; exact hOwnEq
        have hPostEmp : (sPost nv'.vaultKey).copied_data.val.length = 0 := by
          rw [← hRb]; exact hEmpEq
        have hCredit : (sPost nv'.vaultKey).copied_lamports.val =
            (sBeforePrep nv'.vaultKey).copied_lamports.val + NATIVE_SOL_UNIT * amt := by
          rw [hPostLamp, hPlanAdd, hPlanBef, hPlanAmt, Nat.mul_comm]
        have hRent : nv'.rentMin ≤ (sPost nv'.vaultKey).copied_lamports.val := by
          have := hSafePre.2.2; omega
        exact ⟨⟨hPostOwn, hPostEmp, hRent⟩, by simp only [↓reduceIte]; omega⟩
      · have ⟨hSafe1, hGe1⟩ := nativeVault_preserved_nonPool hPrepCpi hSafePre
        have ⟨hSafe2, hGe2⟩ := nativeVault_preserved_nonPool hSysCpi hSafe1
        exact ⟨hSafe2, by simp only [hEqNv, ↓reduceIte]; omega⟩

/-- Native-SOL terminal custody settlement without `hMarkerPrepVaultSame`:
`plan_custody_transfers_w24` runs at `sPre` (before `prepare_marker_account_24` and verifier CPI),
giving `nv.rentMin + debit ≤ (sPre nv.vaultKey).copied_lamports`. Owner-adopted
`AtomPoolOwnerWriteRow24` across preparation/verifier CPI gives
`(sPre nv.vaultKey).copied_lamports ≤ (sPrep nv.vaultKey).copied_lamports`. Debiting from `sPrep`
preserves `nv.rentMin` and satisfies exact equality relative to `sPrep`. -/
theorem settle_custody_w24_native_after_prep
    {program_id : solana_pubkey.Pubkey}
    {cellBytes : PoolCellBytes24} {cellLamports : PoolCellLamports24}
    (hEq : PoolPubkeyEqRow) (hLamp : PoolLamportsCarried24 cellLamports)
    (hEmpty : DataIsEmptyLinkRow24 cellBytes)
    (rent : solana_rent.Rent)
    {natives : List NativeVaultSpec24} {nv : NativeVaultSpec24}
    (hRentRow : ClusterRentMinRow24 rent nv.rentMin)
    (hRentZeroPos : ∀ r0, solana_rent.Rent.minimum_balance rent 0#usize = .ok r0 → 1 ≤ r0.val)
    (hDistinct : ∀ nv' ∈ natives, nv' ≠ nv → nv'.vaultKey ≠ nv.vaultKey)
    (accounts : Slice solana_account_info.AccountInfo)
    (master_acct : solana_account_info.AccountInfo)
    (master : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1)
    (req : aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24)
    (token_start : Usize) (vault_hints : vault.VaultBumpHintsV1)
    (wdOpt feeOpt : Option pair_forest_w24.CustodyPlan24)
    (sPre sPrep sPost : PhysicalAccountState24)
    (hPrepCpi : AtomPoolOwnerWriteRow24 program_id sPre sPrep)
    (hVaultMatchPre : ∀ vaultAi, Slice.index_usize accounts token_start = .ok vaultAi →
      vaultAi.key = nv.vaultKey ∧ AccountMatchesState24 cellBytes cellLamports sPre vaultAi)
    (hPlan : pair_forest_w24.plan_custody_transfers_w24
      program_id accounts master_acct master req token_start vault_hints true rent =
      .ok (.Ok (wdOpt, feeOpt)))
    (hSettleLink : SettleCustodyNativeEffectLink24 accounts token_start
      (match req.payment with | .Withdrawal _ => true | .PrivateTransfer _ => false)
      wdOpt feeOpt sPrep sPost) :
    (∀ k, MarkerOccupied24 program_id sPrep k → MarkerOccupied24 program_id sPost k) ∧
    (∀ nv' ∈ natives, NativeVaultAccountSafe24 program_id nv' sPre →
      NativeVaultAccountSafe24 program_id nv' sPost ∧
      if nv' = nv then
        (sPost nv'.vaultKey).copied_lamports.val +
          NATIVE_SOL_UNIT *
            ((match req.payment with | .Withdrawal w => w.amount.val | .PrivateTransfer _ => 0) +
             (match req.payment with | .Withdrawal w => w.fee_amount.val | .PrivateTransfer pt => pt.fee_amount.val)) =
          (sPrep nv'.vaultKey).copied_lamports.val
      else
        (sPrep nv'.vaultKey).copied_lamports.val ≤ (sPost nv'.vaultKey).copied_lamports.val) := by
  have hRentMin : ∀ (r0 : U64), solana_rent.Rent.minimum_balance rent 0#usize = .ok r0 →
      nv.rentMin ≤ r0.val := by
    intro r0 hr0
    have hMax := hRentRow.2.1 r0 hr0
    have hPos := hRentZeroPos r0 hr0
    rw [← hMax]; exact Nat.max_le.mpr ⟨le_rfl, hPos⟩
  cases hPay : req.payment with
  | PrivateTransfer pt =>
    rw [hPay] at hSettleLink
    have ⟨hWdNone, hFeeZero, hFeePos⟩ :=
      plan_custody_transfers_w24_private_transfer_native_sound hEq hLamp hEmpty
        program_id accounts master_acct master req pt hPay token_start vault_hints rent wdOpt feeOpt hPlan
    subst hWdNone
    by_cases hF0 : pt.fee_amount = 0#u32
    · have hFeeNone := hFeeZero hF0
      subst hFeeNone
      have hEqSt : sPost = sPrep := hSettleLink
      subst hEqSt
      have hF0v : pt.fee_amount.val = 0 := by rw [hF0]; rfl
      refine ⟨fun _ h => h, fun nv' _ hSafePre => ?_⟩
      have ⟨hSafePrep, _⟩ := nativeVault_preserved_nonPool hPrepCpi hSafePre
      exact ⟨hSafePrep, by split_ifs <;> simp [hF0v]⟩
    · have hFGt : pt.fee_amount > 0#u32 := by
        have hNz : pt.fee_amount.val ≠ 0 := fun h0 => hF0 (UScalar.eq_of_val_eq h0)
        change 0 < pt.fee_amount.val; omega
      obtain ⟨vaultAi, feePlan, hVIdx, _, _, hFeeSome, hFKey, hFAmt, hFBef, hFSub, r0, hr0, hFRent⟩ :=
        hFeePos hFGt
      subst hFeeSome
      obtain ⟨vAi, feeDst, hVIdx2, _, hEff⟩ := hSettleLink
      have hVEq : vAi = vaultAi := Result.ok_injective (hVIdx2.symm.trans hVIdx)
      subst hVEq
      obtain ⟨hKeyEq, hMatchPre⟩ := hVaultMatchPre vAi hVIdx
      refine ⟨fun k hk => markerOccupied_preserved_transfer_lamports hEff hk, fun nv' hMem' hSafePre => ?_⟩
      have ⟨hSafePrep, hPrepGe⟩ := nativeVault_preserved_nonPool hPrepCpi hSafePre
      by_cases hEqNv : nv' = nv
      · subst hEqNv
        have hPreLamp : (sPre nv'.vaultKey).copied_lamports.val = feePlan.vault_before.val := by
          rw [hFBef, hMatchPre.2.1, hKeyEq]
        have hRMin := hRentMin r0 hr0
        have hFloor : nv'.rentMin + feePlan.amount.val ≤ (sPrep nv'.vaultKey).copied_lamports.val := by omega
        have ⟨hSafePost, hDeb⟩ := nativeVault_after_debit hSafePrep hKeyEq hEff hFloor
        refine ⟨hSafePost, ?_⟩
        simp only [↓reduceIte, Nat.zero_add]
        rw [hFAmt, Nat.mul_comm] at hDeb
        exact hDeb
      · have hNeSrc : nv'.vaultKey ≠ vAi.key := by
          rw [hKeyEq]; exact hDistinct nv' hMem' hEqNv
        have ⟨hSafePost, hGe⟩ := transfer_lamports_preserves_other_nativeVault hEff hNeSrc hSafePrep
        exact ⟨hSafePost, by simp only [hEqNv, ↓reduceIte]; exact hGe⟩
  | Withdrawal w =>
    rw [hPay] at hSettleLink
    obtain ⟨vaultAi, wdPlan, hVIdx, _, _, hWdSome, hWKey, hWAmt, hWBef, hWSub,
      hFeeZero, hFeePos⟩ :=
      plan_custody_transfers_w24_withdrawal_native_sound hEq hLamp hEmpty
        program_id accounts master_acct master req w hPay token_start vault_hints rent wdOpt feeOpt hPlan
    subst hWdSome
    obtain ⟨hKeyEq, hMatchPre⟩ := hVaultMatchPre vaultAi hVIdx
    by_cases hF0 : w.fee_amount = 0#u32
    · obtain ⟨hFeeNone, r0, hr0, hWRent⟩ := hFeeZero hF0
      subst hFeeNone
      have hRMin := hRentMin r0 hr0
      obtain ⟨vAi, wdDst, hVIdx2, _, hEff⟩ := hSettleLink
      have hVEq : vAi = vaultAi := Result.ok_injective (hVIdx2.symm.trans hVIdx)
      subst hVEq
      have hF0v : w.fee_amount.val = 0 := by rw [hF0]; rfl
      refine ⟨fun k hk => markerOccupied_preserved_transfer_lamports hEff hk, fun nv' hMem' hSafePre => ?_⟩
      have ⟨hSafePrep, hPrepGe⟩ := nativeVault_preserved_nonPool hPrepCpi hSafePre
      by_cases hEqNv : nv' = nv
      · subst hEqNv
        have hPreLamp : (sPre nv'.vaultKey).copied_lamports.val = wdPlan.vault_before.val := by
          rw [hWBef, hMatchPre.2.1, hKeyEq]
        have hFloor : nv'.rentMin + wdPlan.amount.val ≤ (sPrep nv'.vaultKey).copied_lamports.val := by omega
        have ⟨hSafePost, hDeb⟩ := nativeVault_after_debit hSafePrep hKeyEq hEff hFloor
        refine ⟨hSafePost, ?_⟩
        simp only [↓reduceIte, hF0v, Nat.add_zero]
        rw [hWAmt, Nat.mul_comm] at hDeb
        exact hDeb
      · have hNeSrc : nv'.vaultKey ≠ vAi.key := by
          rw [hKeyEq]; exact hDistinct nv' hMem' hEqNv
        have ⟨hSafePost, hGe⟩ := transfer_lamports_preserves_other_nativeVault hEff hNeSrc hSafePrep
        exact ⟨hSafePost, by simp only [hEqNv, ↓reduceIte]; exact hGe⟩
    · have hFGt : w.fee_amount > 0#u32 := by
        have hNz : w.fee_amount.val ≠ 0 := fun h0 => hF0 (UScalar.eq_of_val_eq h0)
        change 0 < w.fee_amount.val; omega
      obtain ⟨feePlan, hFeeSome, _, hFAmt, hFBef, hFSub, r0f, hr0f, hFRent⟩ := hFeePos hFGt
      subst hFeeSome
      obtain ⟨vAi, wdDst, feeDst, sMid, hVIdx2, _, _, hEff1, hEff2⟩ := hSettleLink
      have hVEq : vAi = vaultAi := Result.ok_injective (hVIdx2.symm.trans hVIdx)
      subst hVEq
      have hRMinF : nv.rentMin ≤ Nat.max r0f.val 1 := by
        rw [hRentRow.2.1 r0f hr0f]
      have hRentLe : nv.rentMin ≤ feePlan.vault_after.val := le_trans hRMinF hFRent
      refine ⟨fun k hk => markerOccupied_preserved_transfer_lamports hEff2 (markerOccupied_preserved_transfer_lamports hEff1 hk),
        fun nv' hMem' hSafePre => ?_⟩
      have ⟨hSafePrep, hPrepGe⟩ := nativeVault_preserved_nonPool hPrepCpi hSafePre
      by_cases hEqNv : nv' = nv
      · subst hEqNv
        have hPreLamp : (sPre nv'.vaultKey).copied_lamports.val = wdPlan.vault_before.val := by
          rw [hWBef, hMatchPre.2.1, hKeyEq]
        have hFloor : nv'.rentMin + wdPlan.amount.val + feePlan.amount.val ≤
            (sPrep nv'.vaultKey).copied_lamports.val := by omega
        have ⟨hSafePost, hDeb⟩ := nativeVault_after_withdrawal_and_fee hSafePrep hKeyEq hEff1 hEff2 hFloor
        refine ⟨hSafePost, ?_⟩
        simp only [↓reduceIte]
        have hMul : NATIVE_SOL_UNIT * (w.amount.val + w.fee_amount.val) =
            wdPlan.amount.val + feePlan.amount.val := by
          rw [hWAmt, hFAmt, Nat.mul_add, Nat.mul_comm NATIVE_SOL_UNIT w.amount.val,
            Nat.mul_comm NATIVE_SOL_UNIT w.fee_amount.val]
        rw [hMul]; exact hDeb
      · have hNeSrc : nv'.vaultKey ≠ vAi.key := by
          rw [hKeyEq]; exact hDistinct nv' hMem' hEqNv
        have ⟨hSafe1, hGe1⟩ := transfer_lamports_preserves_other_nativeVault hEff1 hNeSrc hSafePrep
        have ⟨hSafe2, hGe2⟩ := transfer_lamports_preserves_other_nativeVault hEff2 hNeSrc hSafe1
        exact ⟨hSafe2, by simp only [hEqNv, ↓reduceIte]; omega⟩

/-- **Preparation-Free Root Witness (`PrepFreeRootWitness24`)**:
identical to `RefinedRootWitness24`, except:
- `as2d` drops `hPagePrepVaultSame` completely;
- `asq2` drops `hMarkerPrepVaultSame` completely and matches `hVaultMatch` at `pre` (matching
  actual Rust execution order `pair_forest_w24.rs:1734` before `1748`).
Uses zero new runtime rows. -/
inductive PrepFreeRootWitness24 (program_id masterKey : solana_pubkey.Pubkey)
    (natives : List NativeVaultSpec24) (nv : NativeVaultSpec24)
    (nfToBytes : Digest24 → Array U8 40#usize)
    (cellBytes : PoolCellBytes24) (refBytes : PoolRefBytes24) (cellLamports : PoolCellLamports24)
    (rent : solana_rent.Rent) :
    PhysicalAccountState24 → PhysicalAccountState24 → WholeRootKind24 poseidon24Ops → Type where
  | nonPool {pre post}
      (hNonPool : AtomPoolOwnerWriteRow24 program_id pre post) :
      PrepFreeRootWitness24 program_id masterKey natives nv nfToBytes cellBytes refBytes cellLamports
        rent pre post .neutral
  | as2i {pre post}
      (accounts : Slice solana_account_info.AccountInfo) (ix : Slice U8)
      (hProc : processor.process_instruction program_id accounts ix = .ok (.Ok ()))
      (hMagic : classifyPoolMagic ix = .as2i)
      (sCreated : PhysicalAccountState24)
      (hCreateCpi : AtomPoolOwnerWriteRow24 program_id pre sCreated)
      (created : pair_forest_w24.InitCreated24) (master_image : Array U8 384#usize)
      (lane_images : Slice (Array U8 928#usize))
      (hWrite : pair_forest_w24.write_initialize_accounts_24 accounts created master_image lane_images = .ok (.Ok ()))
      (hEffLink : InitWrites sCreated post accounts master_image lane_images) :
      PrepFreeRootWitness24 program_id masterKey natives nv nfToBytes cellBytes refBytes cellLamports
        rent pre post .neutral
  | otherPoolOrV1 {pre post}
      (hFrame : OtherPoolOrV1FrameOpenPremise program_id natives pre post) :
      PrepFreeRootWitness24 program_id masterKey natives nv nfToBytes cellBytes refBytes cellLamports
        rent pre post .neutral
  | as2d {pre post} (laneId : Fin 8) (owner : Digest24) (amount : Fin (2 ^ 30))
      (assetId : M24) (salt : Digest24)
      (accounts : Slice solana_account_info.AccountInfo) (ix : Slice U8)
      (hProc : processor.process_instruction program_id accounts ix = .ok (.Ok ()))
      (hMagic : classifyPoolMagic ix = .as2d)
      (sPagePrep sSettled : PhysicalAccountState24)
      (hPagePrepCpi : AtomPoolOwnerWriteRow24 program_id pre sPagePrep)
      (token_start : Usize) (amountU32 : U32) (hAmtEq : amountU32.val = amount.val)
      (identity : aspis_statement.pool_v1.format.PoolIdentityV1)
      (nativeSlice : Slice solana_account_info.AccountInfo)
      (plan0 planAdj : vault.NativeDepositTransferPlanV1) (upd : Option U64)
      (hPlan : vault.plan_native_deposit_transfer_from_identity_v1 program_id masterKey identity
        nativeSlice amountU32 rent = .ok (.Ok plan0))
      (hVaultMatch : ∀ three ai1,
        (∃ back, vault.exact_three_native_deposit_accounts nativeSlice = .ok (.Ok three, back)) →
        Array.index_usize three 1#usize = .ok ai1 →
        ai1.key = nv.vaultKey ∧ AccountMatchesState24 cellBytes cellLamports pre ai1)
      (hAdj : pair_forest_w24.adjust_deposit_transfer_plan_24
        (pair_forest_w24.DepositTransferPlan24.Native plan0) upd =
        .ok (.Ok (pair_forest_w24.DepositTransferPlan24.Native planAdj)))
      (hSettle : pair_forest_w24.settle_deposit_transfer_24
        processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
        program_id () accounts token_start
        (pair_forest_w24.DepositTransferPlan24.Native planAdj) = .ok (.Ok (), ()))
      (hSysCpi : AtomPoolOwnerWriteRow24 program_id sPagePrep sSettled)
      (hReadback : ∀ (src_after vault_after : account_write.AccountCopyV1),
        (∃ slice v,
          core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
            solana_account_info.AccountInfo) accounts
            { start := token_start, «end» := Usize.wrapping_add token_start 3#usize } = .ok slice ∧
          (∃ back, vault.exact_native_deposit_transfer_account_infos_v1 slice = .ok (.Ok v, back)) ∧
          processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_copy_two_v1
            () planAdj.instruction (Array.to_slice v) 0#usize 1#usize =
            .ok (.Ok (src_after, vault_after), ())) →
        SignedCopyCpiReadbackRow24 sSettled planAdj.vault vault_after)
      (writable_page_idx : Usize) (created_page_data_len : Option Usize)
      (mode : pair_forest_w24.DepositPageMode24) (inputs : pair_forest_w24.DepositInputs24)
      (hWrite : pair_forest_w24.write_deposit_accounts_24 accounts writable_page_idx
        created_page_data_len mode inputs = .ok (.Ok ()))
      (hWriteLink : DepositWrites accounts mode writable_page_idx inputs sSettled post) :
      PrepFreeRootWitness24 program_id masterKey natives nv nfToBytes cellBytes refBytes cellLamports
        rent pre post (.as2d laneId owner amount assetId salt)
  | as2c {pre post} (seq : U64)
      (accounts : Slice solana_account_info.AccountInfo) (ix : Slice U8)
      (hProc : processor.process_instruction program_id accounts ix = .ok (.Ok ()))
      (hMagic : classifyPoolMagic ix = .as2c)
      (sCreated : PhysicalAccountState24)
      (hCreateCpi : AtomPoolOwnerWriteRow24 program_id pre sCreated)
      (checkpoint master : solana_account_info.AccountInfo) (ckLen : Usize)
      (ckImg : Array U8 200#usize) (mImg : Array U8 384#usize)
      (hWrite : pair_forest_w24.write_checkpoint_accounts_24 checkpoint master ckLen ckImg mImg = .ok (.Ok ()))
      (hWriteLink : ∃ sMid,
        WriteAccountDataEffect24 sCreated sMid checkpoint 0#usize 200#usize (Array.to_slice ckImg) ∧
        WriteAccountDataEffect24 sMid post master 0#usize 384#usize (Array.to_slice mImg)) :
      PrepFreeRootWitness24 program_id masterKey natives nv nfToBytes cellBytes refBytes cellLamports
        rent pre post (.as2c seq)
  | asq2 {pre post} (laneId : Fin 8) (pub : PublicPayment24) (reqSeq : U64)
      (hPair : (terminalPairLeaf24 poseidon24Ops pub).isSome)
      (accounts : Slice solana_account_info.AccountInfo) (ix : Slice U8)
      (hProc : processor.process_instruction program_id accounts ix = .ok (.Ok ()))
      (hMagic : classifyPoolMagic ix = .asq2)
      (sMarkerPrep sSettled : PhysicalAccountState24)
      (hMarkerPrepCpi : AtomPoolOwnerWriteRow24 program_id pre sMarkerPrep)
      (master_acct : solana_account_info.AccountInfo)
      (hMasterKey : master_acct.key = masterKey)
      (master : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1)
      (req : aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24)
      (hPayMatch :
        (match req.payment with | .Withdrawal w => w.amount.val | .PrivateTransfer _ => 0) =
          pub.withdrawnAmount.val ∧
        (match req.payment with | .Withdrawal w => w.fee_amount.val | .PrivateTransfer pt => pt.fee_amount.val) =
          pub.feeAmount.val)
      (token_start : Usize) (vault_hints : vault.VaultBumpHintsV1)
      (wdOpt feeOpt : Option pair_forest_w24.CustodyPlan24)
      (hPlan : pair_forest_w24.plan_custody_transfers_w24
        program_id accounts master_acct master req token_start vault_hints true rent =
        .ok (.Ok (wdOpt, feeOpt)))
      (hVaultMatchPre : ∀ vaultAi, Slice.index_usize accounts token_start = .ok vaultAi →
        vaultAi.key = nv.vaultKey ∧
        AccountMatchesState24 cellBytes cellLamports pre vaultAi)
      (hSettle : pair_forest_w24.settle_custody_w24 accounts master_acct token_start
        (match req.payment with | .Withdrawal _ => true | .PrivateTransfer _ => false)
        wdOpt feeOpt = .ok (.Ok ()))
      (hSettleLink : SettleCustodyNativeEffectLink24 accounts token_start
        (match req.payment with | .Withdrawal _ => true | .PrivateTransfer _ => false)
        wdOpt feeOpt sMarkerPrep sSettled)
      (payer marker sys : solana_account_info.AccountInfo)
      (created_marker_len : Option Usize)
      (hMarkerMatch : AccountMatchesState24 cellBytes cellLamports pre marker)
      (hPrep : pair_forest_w24.prepare_marker_account_24
        processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
        () program_id master_acct master.identity.asset_mint master.bump
        (nfToBytes pub.nullifier) payer marker sys rent = .ok (.Ok created_marker_len, ()))
      (lane_old_root : Array aspis_core.field.M31 10#usize)
      (lane_bytes : Array U8 928#usize)
      (next_root : Array aspis_core.field.M31 10#usize) (next_pair_index : U64)
      (page_mode : pair_forest_w24.SpendPageMode24) (marker_index : Usize)
      (hMarkerIdx : Slice.index_usize accounts marker_index = .ok marker)
      (hWrite : pair_forest_w24.write_terminal_state_w24 accounts lane_old_root lane_bytes
        next_root next_pair_index page_mode (nfToBytes pub.nullifier) marker_index
        created_marker_len = .ok (.Ok ()))
      (hMarkerShape : MarkerShape program_id marker.key sMarkerPrep)
      (hWriteLink : TerminalWrites accounts marker_index lane_bytes (nfToBytes pub.nullifier)
        page_mode lane_old_root next_root next_pair_index sSettled post) :
      PrepFreeRootWitness24 program_id masterKey natives nv nfToBytes cellBytes refBytes cellLamports
        rent pre post (.asq2 laneId pub reqSeq hPair)

structure PrepFreeProcessorRoot24 (program_id masterKey : solana_pubkey.Pubkey)
    (natives : List NativeVaultSpec24) (nv : NativeVaultSpec24)
    (nfToBytes : Digest24 → Array U8 40#usize)
    (cellBytes : PoolCellBytes24) (refBytes : PoolRefBytes24) (cellLamports : PoolCellLamports24)
    (rent : solana_rent.Rent) where
  pre : PhysicalAccountState24
  post : PhysicalAccountState24
  kind : WholeRootKind24 poseidon24Ops
  witness : PrepFreeRootWitness24 program_id masterKey natives nv nfToBytes
    cellBytes refBytes cellLamports rent pre post kind

structure PrepFreeProcessorTx24 (program_id system masterKey : solana_pubkey.Pubkey)
    (natives : List NativeVaultSpec24) (nv : NativeVaultSpec24)
    (nfToBytes : Digest24 → Array U8 40#usize)
    (cellBytes : PoolCellBytes24) (refBytes : PoolRefBytes24) (cellLamports : PoolCellLamports24)
    (rent : solana_rent.Rent) where
  pre : PhysicalAccountState24
  entry : PhysicalAccountState24
  tentative : PhysicalAccountState24
  post : PhysicalAccountState24
  committed : Bool
  roots : List (PrepFreeProcessorRoot24 program_id masterKey natives nv nfToBytes
    cellBytes refBytes cellLamports rent)
  hPreprocess : committed = true → PreprocessFeePayerOwnerRow24 system pre entry
  hCommitAfter : committed = true → post = tentative
  hRootsThread : committed = true → Sequence (·.pre) (·.post) roots entry tentative
  hRollback : committed = false → FailedTransactionRollbackRow24 system pre post

def prepFreeTraceForestSteps {p sys m vs nv enc cb rb cl rent}
    (txs : List (PrepFreeProcessorTx24 p sys m vs nv enc cb rb cl rent)) :
    List (PinnedForestStep24 poseidon24Ops) :=
  (txs.flatMap fun tx => if tx.committed then tx.roots.map fun r => r.kind.toForestStep else [])

def prepFreeTraceEvents24 {p sys m vs nv enc cb rb cl rent}
    (txs : List (PrepFreeProcessorTx24 p sys m vs nv enc cb rb cl rent)) : List LedgerEvent24 :=
  forestTraceEvents24 poseidon24Ops (genesisForestSnapshot24 poseidon24Ops) (prepFreeTraceForestSteps txs)

structure PrepFreeImageRun (program_id system masterKey : solana_pubkey.Pubkey)
    (natives : List NativeVaultSpec24) (nv : NativeVaultSpec24)
    (cellBytes : PoolCellBytes24) (refBytes : PoolRefBytes24) (cellLamports : PoolCellLamports24)
    (rent : solana_rent.Rent) where
  hNvMem : nv ∈ natives
  hDistinctVaultKeys : ∀ nv' ∈ natives, nv' ≠ nv → nv'.vaultKey ≠ nv.vaultKey
  sInit : PhysicalAccountState24
  sAfter : PhysicalAccountState24
  nfToBytes : Digest24 → Array U8 40#usize
  hNfToBytesInj : Function.Injective nfToBytes
  txs : List (PrepFreeProcessorTx24 program_id system masterKey natives nv nfToBytes
    cellBytes refBytes cellLamports rent)
  hThread : Sequence (·.pre) (·.post) txs sInit sAfter
  hVaultInitSafe : AllNativeVaultsSafe24 program_id natives sInit
  images : ImageTrace (genesisForestSnapshot24 poseidon24Ops) [] (prepFreeTraceForestSteps txs)

/-- Marker step projection of one `PrepFreeProcessorRoot24` (no `hPagePrepVaultSame`,
no `hMarkerPrepVaultSame`). -/
noncomputable def prepFreeRoot_to_markerRoot
    {program_id system masterKey : solana_pubkey.Pubkey}
    {natives : List NativeVaultSpec24} {nv : NativeVaultSpec24}
    {nfToBytes : Digest24 → Array U8 40#usize}
    {cellBytes : PoolCellBytes24} {refBytes : PoolRefBytes24} {cellLamports : PoolCellLamports24}
    {rent : solana_rent.Rent}
    (sdk : AdoptedV1SdkRows24 program_id system cellBytes refBytes cellLamports)
    (hRentRow : ClusterRentMinRow24 rent nv.rentMin)
    (hRentZeroPos : ∀ r0, solana_rent.Rent.minimum_balance rent 0#usize = .ok r0 → 1 ≤ r0.val)
    (hDistinctVaultKeys : ∀ nv' ∈ natives, nv' ≠ nv → nv'.vaultKey ≠ nv.vaultKey)
    (r : PrepFreeProcessorRoot24 program_id masterKey natives nv nfToBytes
      cellBytes refBytes cellLamports rent) :
    PinnedPoolRootStep24 program_id masterKey := by
  rcases r with ⟨rPre, rPost, rKind, rWit⟩
  refine ⟨rPre, rPost, rKind.spentNf nfToBytes, ?_⟩
  cases rWit with
  | nonPool hNonPool =>
    exact fun k hk => markerOccupied_preserved_nonPool hNonPool hk
  | as2i accounts ix _ _ sCreated hCreateCpi created master_image lane_images hWrite hEffLink =>
    obtain ⟨mAi, l0, l1, l2, l3, l4, l5, l6, l7, a0, a1, a2, a3, a4, a5, a6, a7,
      pm, pl0, pb0, pl1, pb1, pl2, pb2, pl3, pb3, pl4, pb4, pl5, pb5, pl6, pb6, pl7, pb7,
      hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9, hPres⟩ :=
      write_initialize_accounts_24_unfold_and_preserve (program_id := program_id)
        accounts created master_image lane_images hWrite
    obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, e0, e1, e2, e3, e4, e5, e6, e7, e8⟩ :=
      hEffLink mAi l0 l1 l2 l3 l4 l5 l6 l7 a0 a1 a2 a3 a4 a5 a6 a7
        pm pl0 pb0 pl1 pb1 pl2 pb2 pl3 pb3 pl4 pb4 pl5 pb5 pl6 pb6 pl7 pb7
        hr1 hr2 hr3 hr4 hr5 hr6 hr7 hr8 hr9
    have ⟨hM, _⟩ := hPres sCreated s1 s2 s3 s4 s5 s6 s7 s8 rPost
      (e0 hr1) (e1 hr2) (e2 hr3) (e3 hr4) (e4 hr5) (e5 hr6) (e6 hr7) (e7 hr8) (e8 hr9)
    exact fun k hk => hM k (markerOccupied_preserved_nonPool hCreateCpi hk)
  | otherPoolOrV1 hFrame => exact hFrame.1
  | as2d laneId owner amount assetId salt accounts ix _ _ sPagePrep sSettled hPagePrepCpi
      token_start amountU32 hAmtEq identity nativeSlice plan0 planAdj upd
      hPlan hVaultMatch hAdj hSettle hSysCpi hReadback wIdx cLen mode inputs hWrite hWriteLink =>
    obtain ⟨three, ai1, hThree, hAi1, _, _, hP0Vault, hP0Amt, hP0Bef, hP0Add⟩ :=
      plan_native_deposit_transfer_sound sdk.pubkeyEq sdk.lamportsCarried sdk.dataIsEmpty
        program_id masterKey identity nativeSlice amountU32 rent plan0 hPlan
    obtain ⟨hKeyEq, hMatchPre⟩ := hVaultMatch three ai1 hThree hAi1
    obtain ⟨p', hPEq, hPV, hPA, hPB, hPAdd⟩ :=
      adjust_deposit_transfer_plan_native_preserves_vault plan0 upd _ hAdj
    cases hPEq
    have ⟨hMSettle, _⟩ := settle_deposit_transfer_native_from_pre
      processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
      sdk.pubkeyEq program_id () () accounts token_start planAdj amount.val (natives := natives)
      (nv := nv) rPre sPagePrep sSettled (hPV.trans (hP0Vault.trans hKeyEq))
      (by rw [hPB, hP0Bef, hMatchPre.2.1, hKeyEq])
      (by rw [hPA, hP0Amt, hAmtEq]) (by rw [hPAdd, hPB, hPA]; exact hP0Add)
      hPagePrepCpi hSettle hSysCpi hReadback
    obtain ⟨laneAi, pageAi, page_idx, page_write, hLIdx, hPick, hPIdx, hWL, hWP, hWPres⟩ :=
      write_deposit_accounts_24_unfold_and_preserve (program_id := program_id)
        accounts wIdx cLen mode inputs hWrite
    obtain ⟨sMid, hEffL, hEffP⟩ := hWriteLink laneAi pageAi page_idx page_write hLIdx hPick hPIdx hWL hWP
    have ⟨hMW, _⟩ := hWPres sSettled sMid rPost (hEffL hWL) (page_effect hWP hEffP)
    exact fun k hk => hMW k (hMSettle k hk)
  | as2c seq accounts ix _ _ sCreated hCreateCpi checkpoint master ckLen ckImg mImg hWrite hWriteLink =>
    have ⟨_, _, hPres⟩ := write_checkpoint_accounts_24_unfold_and_preserve (program_id := program_id)
      checkpoint master ckLen ckImg mImg hWrite
    obtain ⟨sMid, hEffC, hEffM⟩ := hWriteLink
    have ⟨hMW, _⟩ := hPres sCreated sMid rPost hEffC hEffM
    exact fun k hk => hMW k (markerOccupied_preserved_nonPool hCreateCpi hk)
  | asq2 laneId pub reqSeq hPair accounts ix _ _ sMarkerPrep sSettled hMarkerPrepCpi
      master_acct hMasterKey master req hPayMatch token_start vault_hints
      wdOpt feeOpt hPlan hVaultMatchPre hSettle hSettleLink payer marker sys created_marker_len
      hMarkerMatch hPrep lane_old_root lane_bytes next_root next_pair_index page_mode
      marker_index hMarkerIdx hWrite hMarkerShape hWriteLink =>
    have ⟨hDerived, _, hNotOccPre⟩ :=
      prepare_marker_account_24_sound
        processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
        sdk.pubkeyEq sdk.borrowCarried rPre () () program_id master_acct
        master.identity.asset_mint master.bump (nfToBytes pub.nullifier)
        payer marker sys rent created_marker_len hMarkerMatch hPrep
    rw [hMasterKey] at hDerived
    have ⟨hMCustody, _⟩ :=
      settle_custody_w24_native_after_prep sdk.pubkeyEq sdk.lamportsCarried sdk.dataIsEmpty
        rent hRentRow hRentZeroPos hDistinctVaultKeys accounts master_acct master req
        token_start vault_hints wdOpt feeOpt rPre sMarkerPrep sSettled
        hMarkerPrepCpi hVaultMatchPre hPlan hSettleLink
    obtain ⟨laneAi, pageAi, markerAi, page_idx, page_write, mSlice,
      hLIdx, hPick, hPIdx, hMIdx2, hImgEq, hWL, hWP, hWM, _⟩ :=
      write_terminal_state_w24_s1_s2_and_vaults (program_id := program_id)
        accounts lane_old_root lane_bytes next_root next_pair_index page_mode
        (nfToBytes pub.nullifier) marker_index created_marker_len hWrite
    have hMEq : markerAi = marker := Result.ok_injective (hMIdx2.symm.trans hMarkerIdx)
    subst hMEq
    obtain ⟨s1, s2, hEffL, hEffP, hEffM⟩ :=
      hWriteLink laneAi pageAi markerAi page_idx page_write mSlice
        hLIdx hPick hPIdx hMIdx2 hImgEq hWL hWP hWM
    have hEL := hEffL hWL
    have hEP := page_effect hWP hEffP
    have hEM := hEffM hWM
    have hSafeShape : MarkerShape program_id markerAi.key s2 :=
      page_shape hEP (write_shape hEL (settle_shape hSettleLink hMarkerShape))
    have ⟨hOccPost, _, _⟩ := write_marker_image_sets_occupied hSafeShape.1 hSafeShape.2 hImgEq hEM
    have ⟨hMP, _⟩ := write_root_page_24_preserves_markers_and_vaults (program_id := program_id) hEP
    refine ⟨markerAi.key, hDerived, hNotOccPre, hOccPost, ?_⟩
    intro k hkPre
    have hNe : k ≠ markerAi.key := fun hEq => hNotOccPre (hEq ▸ hkPre)
    have hk1 := markerOccupied_preserved_nonPool hMarkerPrepCpi hkPre
    have hk2 := hMCustody k hk1
    have hk3 := write_gt48_preserves_markerOccupied (by decide) hEL hk2
    have hk4 := hMP k hk3
    exact markerOccupied_preserved_other_write hEM hNe hk4

/-- **Two-step vault projection (`prepFreeRoot_to_vaultRoots`)**:
projects every `PrepFreeProcessorRoot24` to a `List (PinnedVaultRootStep24 program_id natives)`:
- for `asq2`, emits `[.neutral (pre → sMarkerPrep), .terminal wd fee (sMarkerPrep → post)]`,
  requiring ONLY `AtomPoolOwnerWriteRow24` (zero `hMarkerPrepVaultSame`!);
- for `as2d`, emits `[.deposit amount (pre → post)]` directly from `pre` (zero `hPagePrepVaultSame`!);
- for all other roots, emits `[.neutral (pre → post)]`. -/
noncomputable def prepFreeRoot_to_vaultRoots
    {program_id system masterKey : solana_pubkey.Pubkey}
    {natives : List NativeVaultSpec24} {nv : NativeVaultSpec24}
    {nfToBytes : Digest24 → Array U8 40#usize}
    {cellBytes : PoolCellBytes24} {refBytes : PoolRefBytes24} {cellLamports : PoolCellLamports24}
    {rent : solana_rent.Rent}
    (sdk : AdoptedV1SdkRows24 program_id system cellBytes refBytes cellLamports)
    (hRentRow : ClusterRentMinRow24 rent nv.rentMin)
    (hRentZeroPos : ∀ r0, solana_rent.Rent.minimum_balance rent 0#usize = .ok r0 → 1 ≤ r0.val)
    (hDistinctVaultKeys : ∀ nv' ∈ natives, nv' ≠ nv → nv'.vaultKey ≠ nv.vaultKey)
    (r : PrepFreeProcessorRoot24 program_id masterKey natives nv nfToBytes
      cellBytes refBytes cellLamports rent) :
    List (PinnedVaultRootStep24 program_id natives) := by
  rcases r with ⟨rPre, rPost, rKind, rWit⟩
  cases rWit with
  | nonPool hNonPool =>
    exact [⟨rPre, rPost, fun _ => .neutral, fun nv' _ hS => nativeVault_preserved_nonPool hNonPool hS⟩]
  | as2i accounts ix _ _ sCreated hCreateCpi created master_image lane_images hWrite hEffLink =>
    refine [⟨rPre, rPost, fun _ => .neutral, fun nv' _ hSafePre => ?_⟩]
    have ⟨hSafe1, hGe1⟩ := nativeVault_preserved_nonPool hCreateCpi hSafePre
    obtain ⟨mAi, l0, l1, l2, l3, l4, l5, l6, l7, a0, a1, a2, a3, a4, a5, a6, a7,
      pm, pl0, pb0, pl1, pb1, pl2, pb2, pl3, pb3, pl4, pb4, pl5, pb5, pl6, pb6, pl7, pb7,
      hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9, hPres⟩ :=
      write_initialize_accounts_24_unfold_and_preserve (program_id := program_id)
        accounts created master_image lane_images hWrite
    obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, e0, e1, e2, e3, e4, e5, e6, e7, e8⟩ :=
      hEffLink mAi l0 l1 l2 l3 l4 l5 l6 l7 a0 a1 a2 a3 a4 a5 a6 a7
        pm pl0 pb0 pl1 pb1 pl2 pb2 pl3 pb3 pl4 pb4 pl5 pb5 pl6 pb6 pl7 pb7
        hr1 hr2 hr3 hr4 hr5 hr6 hr7 hr8 hr9
    have ⟨_, hVW⟩ := hPres sCreated s1 s2 s3 s4 s5 s6 s7 s8 rPost
      (e0 hr1) (e1 hr2) (e2 hr3) (e3 hr4) (e4 hr5) (e5 hr6) (e6 hr7) (e7 hr8) (e8 hr9)
    have ⟨hSafe2, hL2⟩ := hVW nv' hSafe1
    exact ⟨hSafe2, by rw [hL2]; exact hGe1⟩
  | otherPoolOrV1 hFrame =>
    exact [⟨rPre, rPost, fun _ => .neutral, fun nv' hMem hS => hFrame.2 nv' hMem hS⟩]
  | as2d laneId owner amount assetId salt accounts ix _ _ sPagePrep sSettled hPagePrepCpi
      token_start amountU32 hAmtEq identity nativeSlice plan0 planAdj upd
      hPlan hVaultMatch hAdj hSettle hSysCpi hReadback wIdx cLen mode inputs hWrite hWriteLink =>
    refine [⟨rPre, rPost, fun nv' => if nv' = nv then .deposit amount.val else .neutral,
      fun nv' hMem hSafePre => ?_⟩]
    obtain ⟨three, ai1, hThree, hAi1, _, _, hP0Vault, hP0Amt, hP0Bef, hP0Add⟩ :=
      plan_native_deposit_transfer_sound sdk.pubkeyEq sdk.lamportsCarried sdk.dataIsEmpty
        program_id masterKey identity nativeSlice amountU32 rent plan0 hPlan
    obtain ⟨hKeyEq, hMatchPre⟩ := hVaultMatch three ai1 hThree hAi1
    obtain ⟨p', hPEq, hPV, hPA, hPB, hPAdd⟩ :=
      adjust_deposit_transfer_plan_native_preserves_vault plan0 upd _ hAdj
    cases hPEq
    have ⟨_, hVSettle⟩ := settle_deposit_transfer_native_from_pre
      processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
      sdk.pubkeyEq program_id () () accounts token_start planAdj amount.val (natives := natives)
      (nv := nv) rPre sPagePrep sSettled (hPV.trans (hP0Vault.trans hKeyEq))
      (by rw [hPB, hP0Bef, hMatchPre.2.1, hKeyEq])
      (by rw [hPA, hP0Amt, hAmtEq]) (by rw [hPAdd, hPB, hPA]; exact hP0Add)
      hPagePrepCpi hSettle hSysCpi hReadback
    have ⟨hSafe2, hBal2⟩ := hVSettle nv' hMem hSafePre
    obtain ⟨laneAi, pageAi, page_idx, page_write, hLIdx, hPick, hPIdx, hWL, hWP, hWPres⟩ :=
      write_deposit_accounts_24_unfold_and_preserve (program_id := program_id)
        accounts wIdx cLen mode inputs hWrite
    obtain ⟨sMid, hEffL, hEffP⟩ := hWriteLink laneAi pageAi page_idx page_write hLIdx hPick hPIdx hWL hWP
    have ⟨_, hVW⟩ := hWPres sSettled sMid rPost (hEffL hWL) (page_effect hWP hEffP)
    have ⟨hSafe3, hL3⟩ := hVW nv' hSafe2
    refine ⟨hSafe3, ?_⟩
    by_cases hEqNv : nv' = nv
    · subst hEqNv; simp only [↓reduceIte] at hBal2 ⊢; rw [hL3]; exact hBal2
    · simp only [hEqNv, ↓reduceIte] at hBal2 ⊢; rw [hL3]; exact hBal2
  | as2c seq accounts ix _ _ sCreated hCreateCpi checkpoint master ckLen ckImg mImg hWrite hWriteLink =>
    refine [⟨rPre, rPost, fun _ => .neutral, fun nv' _ hSafePre => ?_⟩]
    have ⟨hSafe1, hGe1⟩ := nativeVault_preserved_nonPool hCreateCpi hSafePre
    have ⟨_, _, hPres⟩ := write_checkpoint_accounts_24_unfold_and_preserve (program_id := program_id)
      checkpoint master ckLen ckImg mImg hWrite
    obtain ⟨sMid, hEffC, hEffM⟩ := hWriteLink
    have ⟨_, hVW⟩ := hPres sCreated sMid rPost hEffC hEffM
    have ⟨hSafe2, hL2⟩ := hVW nv' hSafe1
    exact ⟨hSafe2, by rw [hL2]; exact hGe1⟩
  | asq2 laneId pub reqSeq hPair accounts ix _ _ sMarkerPrep sSettled hMarkerPrepCpi
      master_acct hMasterKey master req hPayMatch token_start vault_hints
      wdOpt feeOpt hPlan hVaultMatchPre hSettle hSettleLink payer marker sys created_marker_len
      hMarkerMatch hPrep lane_old_root lane_bytes next_root next_pair_index page_mode
      marker_index hMarkerIdx hWrite hMarkerShape hWriteLink =>
    -- Split `rPre → sMarkerPrep → rPost` into `[neutral, terminal]`:
    -- Step 1 (`rPre → sMarkerPrep`): `.neutral` via `AtomPoolOwnerWriteRow24` (NO `hMarkerPrepVaultSame`!).
    -- Step 2 (`sMarkerPrep → rPost`): `.terminal` with exact debit equality relative to `sMarkerPrep`!
    let stepPrep : PinnedVaultRootStep24 program_id natives :=
      ⟨rPre, sMarkerPrep, fun _ => .neutral,
        fun nv' _ hS => nativeVault_preserved_nonPool hMarkerPrepCpi hS⟩
    let stepSettle : PinnedVaultRootStep24 program_id natives :=
      ⟨sMarkerPrep, rPost,
        fun nv' => if nv' = nv then .terminal pub.withdrawnAmount.val pub.feeAmount.val else .neutral,
        fun nv' hMem hSafePrep => by
          -- Derive `sSettled` safety and exact debit from `sMarkerPrep` using `hPlan` at `rPre`
          -- and `hMarkerPrepCpi` (`rPre ≤ sMarkerPrep`).
          have hRentMin : ∀ (r0 : U64), solana_rent.Rent.minimum_balance rent 0#usize = .ok r0 →
              nv.rentMin ≤ r0.val := by
            intro r0 hr0
            have hMax := hRentRow.2.1 r0 hr0
            have hPos := hRentZeroPos r0 hr0
            rw [← hMax]; exact Nat.max_le.mpr ⟨le_rfl, hPos⟩
          -- Note: `hSafePrep` already holds for `sMarkerPrep`; we need `hSafePre` only to invoke
          -- `settle_custody_w24_native_after_prep`, or prove directly from `hSafePrep` + `hPrepCpi`!
          have hStep2 : NativeVaultAccountSafe24 program_id nv' sSettled ∧
              (if nv' = nv then
                (sSettled nv'.vaultKey).copied_lamports.val +
                  NATIVE_SOL_UNIT * (pub.withdrawnAmount.val + pub.feeAmount.val) =
                  (sMarkerPrep nv'.vaultKey).copied_lamports.val
              else
                (sMarkerPrep nv'.vaultKey).copied_lamports.val ≤
                  (sSettled nv'.vaultKey).copied_lamports.val) := by
            cases hPay : req.payment with
            | PrivateTransfer pt =>
              rw [hPay] at hSettleLink hPayMatch
              have ⟨hWdNone, hFeeZero, hFeePos⟩ :=
                plan_custody_transfers_w24_private_transfer_native_sound
                  sdk.pubkeyEq sdk.lamportsCarried sdk.dataIsEmpty
                  program_id accounts master_acct master req pt hPay token_start vault_hints rent wdOpt feeOpt hPlan
              subst hWdNone
              by_cases hF0 : pt.fee_amount = 0#u32
              · have hFeeNone := hFeeZero hF0; subst hFeeNone
                have hEqSt : sSettled = sMarkerPrep := hSettleLink; subst hEqSt
                have hF0v : pt.fee_amount.val = 0 := by rw [hF0]; rfl
                exact ⟨hSafePrep, by split_ifs <;> simp [← hPayMatch.1, ← hPayMatch.2, hF0v]⟩
              · have hFGt : pt.fee_amount > 0#u32 := by
                  have hNz : pt.fee_amount.val ≠ 0 := fun h0 => hF0 (UScalar.eq_of_val_eq h0)
                  change 0 < pt.fee_amount.val; omega
                obtain ⟨vaultAi, feePlan, hVIdx, hOwnV, _, hFeeSome, _, hFAmt, hFBef, hFSub, r0, hr0, hFRent⟩ :=
                  hFeePos hFGt
                subst hFeeSome
                obtain ⟨vAi, feeDst, hVIdx2, _, hEff⟩ := hSettleLink
                have hVEq : vAi = vaultAi := Result.ok_injective (hVIdx2.symm.trans hVIdx)
                subst hVEq
                obtain ⟨hKeyEq, hMatchPre⟩ := hVaultMatchPre vAi hVIdx
                by_cases hEqNv : nv' = nv
                · subst hEqNv
                  have hOwnPre : (rPre nv'.vaultKey).copied_owner = program_id := by
                    rw [← hKeyEq, ← hMatchPre.1]; exact hOwnV
                  have hPrepGe := (hMarkerPrepCpi nv'.vaultKey hOwnPre).2.2
                  have hPreLamp : (rPre nv'.vaultKey).copied_lamports.val = feePlan.vault_before.val := by
                    rw [hFBef, hMatchPre.2.1, hKeyEq]
                  have hRMin := hRentMin r0 hr0
                  have hFloor : nv'.rentMin + feePlan.amount.val ≤ (sMarkerPrep nv'.vaultKey).copied_lamports.val := by omega
                  have ⟨hSafePost, hDeb⟩ := nativeVault_after_debit hSafePrep hKeyEq hEff hFloor
                  refine ⟨hSafePost, ?_⟩
                  simp only [↓reduceIte, ← hPayMatch.1, ← hPayMatch.2, Nat.zero_add]
                  rw [hFAmt, Nat.mul_comm] at hDeb; exact hDeb
                · have hNeSrc : nv'.vaultKey ≠ vAi.key := by
                    rw [hKeyEq]; exact hDistinctVaultKeys nv' hMem hEqNv
                  have ⟨hSafePost, hGe⟩ := transfer_lamports_preserves_other_nativeVault hEff hNeSrc hSafePrep
                  exact ⟨hSafePost, by simp only [hEqNv, ↓reduceIte]; exact hGe⟩
            | Withdrawal w =>
              rw [hPay] at hSettleLink hPayMatch
              obtain ⟨vaultAi, wdPlan, hVIdx, hOwnV, _, hWdSome, _, hWAmt, hWBef, hWSub,
                hFeeZero, hFeePos⟩ :=
                plan_custody_transfers_w24_withdrawal_native_sound
                  sdk.pubkeyEq sdk.lamportsCarried sdk.dataIsEmpty
                  program_id accounts master_acct master req w hPay token_start vault_hints rent wdOpt feeOpt hPlan
              subst hWdSome
              obtain ⟨hKeyEq, hMatchPre⟩ := hVaultMatchPre vaultAi hVIdx
              have hOwnPre : (rPre nv.vaultKey).copied_owner = program_id := by
                rw [← hKeyEq, ← hMatchPre.1]; exact hOwnV
              have hPrepGe := (hMarkerPrepCpi nv.vaultKey hOwnPre).2.2
              by_cases hF0 : w.fee_amount = 0#u32
              · obtain ⟨hFeeNone, r0, hr0, hWRent⟩ := hFeeZero hF0
                subst hFeeNone
                have hRMin := hRentMin r0 hr0
                obtain ⟨vAi, wdDst, hVIdx2, _, hEff⟩ := hSettleLink
                have hVEq : vAi = vaultAi := Result.ok_injective (hVIdx2.symm.trans hVIdx)
                subst hVEq
                have hF0v : w.fee_amount.val = 0 := by rw [hF0]; rfl
                by_cases hEqNv : nv' = nv
                · subst hEqNv
                  have hPreLamp : (rPre nv'.vaultKey).copied_lamports.val = wdPlan.vault_before.val := by
                    rw [hWBef, hMatchPre.2.1, hKeyEq]
                  have hFloor : nv'.rentMin + wdPlan.amount.val ≤ (sMarkerPrep nv'.vaultKey).copied_lamports.val := by omega
                  have ⟨hSafePost, hDeb⟩ := nativeVault_after_debit hSafePrep hKeyEq hEff hFloor
                  refine ⟨hSafePost, ?_⟩
                  simp only [↓reduceIte, ← hPayMatch.1, ← hPayMatch.2, hF0v, Nat.add_zero]
                  rw [hWAmt, Nat.mul_comm] at hDeb; exact hDeb
                · have hNeSrc : nv'.vaultKey ≠ vAi.key := by
                    rw [hKeyEq]; exact hDistinctVaultKeys nv' hMem hEqNv
                  have ⟨hSafePost, hGe⟩ := transfer_lamports_preserves_other_nativeVault hEff hNeSrc hSafePrep
                  exact ⟨hSafePost, by simp only [hEqNv, ↓reduceIte]; exact hGe⟩
              · have hFGt : w.fee_amount > 0#u32 := by
                  have hNz : w.fee_amount.val ≠ 0 := fun h0 => hF0 (UScalar.eq_of_val_eq h0)
                  change 0 < w.fee_amount.val; omega
                obtain ⟨feePlan, hFeeSome, _, hFAmt, hFBef, hFSub, r0f, hr0f, hFRent⟩ := hFeePos hFGt
                subst hFeeSome
                obtain ⟨vAi, wdDst, feeDst, sMid, hVIdx2, _, _, hEff1, hEff2⟩ := hSettleLink
                have hVEq : vAi = vaultAi := Result.ok_injective (hVIdx2.symm.trans hVIdx)
                subst hVEq
                have hRMinF : nv.rentMin ≤ Nat.max r0f.val 1 := by
                  rw [hRentRow.2.1 r0f hr0f]
                have hRentLe : nv.rentMin ≤ feePlan.vault_after.val := le_trans hRMinF hFRent
                by_cases hEqNv : nv' = nv
                · subst hEqNv
                  have hPreLamp : (rPre nv'.vaultKey).copied_lamports.val = wdPlan.vault_before.val := by
                    rw [hWBef, hMatchPre.2.1, hKeyEq]
                  have hFloor : nv'.rentMin + wdPlan.amount.val + feePlan.amount.val ≤
                      (sMarkerPrep nv'.vaultKey).copied_lamports.val := by omega
                  have ⟨hSafePost, hDeb⟩ := nativeVault_after_withdrawal_and_fee hSafePrep hKeyEq hEff1 hEff2 hFloor
                  refine ⟨hSafePost, ?_⟩
                  simp only [↓reduceIte, ← hPayMatch.1, ← hPayMatch.2]
                  have hMul : NATIVE_SOL_UNIT * (w.amount.val + w.fee_amount.val) =
                      wdPlan.amount.val + feePlan.amount.val := by
                    rw [hWAmt, hFAmt, Nat.mul_add, Nat.mul_comm NATIVE_SOL_UNIT w.amount.val,
                      Nat.mul_comm NATIVE_SOL_UNIT w.fee_amount.val]
                  rw [hMul]; exact hDeb
                · have hNeSrc : nv'.vaultKey ≠ vAi.key := by
                    rw [hKeyEq]; exact hDistinctVaultKeys nv' hMem hEqNv
                  have ⟨hSafe1, hGe1⟩ := transfer_lamports_preserves_other_nativeVault hEff1 hNeSrc hSafePrep
                  have ⟨hSafe2, hGe2⟩ := transfer_lamports_preserves_other_nativeVault hEff2 hNeSrc hSafe1
                  exact ⟨hSafe2, by simp only [hEqNv, ↓reduceIte]; omega⟩
          obtain ⟨hSafe2, hBal2⟩ := hStep2
          obtain ⟨laneAi, pageAi, markerAi, page_idx, page_write, mSlice,
            hLIdx, hPick, hPIdx, hMIdx2, hImgEq, hWL, hWP, hWM, _⟩ :=
            write_terminal_state_w24_s1_s2_and_vaults (program_id := program_id)
              accounts lane_old_root lane_bytes next_root next_pair_index page_mode
              (nfToBytes pub.nullifier) marker_index created_marker_len hWrite
          have hMEq : markerAi = marker := Result.ok_injective (hMIdx2.symm.trans hMarkerIdx)
          subst hMEq
          obtain ⟨s1, s2, hEffL, hEffP, hEffM⟩ :=
            hWriteLink laneAi pageAi markerAi page_idx page_write mSlice
              hLIdx hPick hPIdx hMIdx2 hImgEq hWL hWP hWM
          have ⟨_, hVP⟩ := write_root_page_24_preserves_markers_and_vaults (program_id := program_id)
            (page_effect hWP hEffP)
          have ⟨hSafe3, hL3⟩ := write_pos_preserves_nativeVault (by decide) (hEffL hWL) hSafe2
          have ⟨hSafe4, hL4⟩ := hVP nv' hSafe3
          have ⟨hSafe5, hL5⟩ := write_pos_preserves_nativeVault (by decide) (hEffM hWM) hSafe4
          refine ⟨hSafe5, ?_⟩
          by_cases hEqNv : nv' = nv
          · subst hEqNv; simp only [↓reduceIte] at hBal2 ⊢; rw [hL5, hL4, hL3]; exact hBal2
          · simp only [hEqNv, ↓reduceIte] at hBal2 ⊢; rw [hL5, hL4, hL3]; exact hBal2⟩
    exact [stepPrep, stepSettle]

private theorem sequence_append {α β : Type} {f g : α → β} {xs ys : List α} {a b c : β}
    (hx : V2.Funds.DoubleSpend.Sequence f g xs a b)
    (hy : V2.Funds.DoubleSpend.Sequence f g ys b c) :
    V2.Funds.DoubleSpend.Sequence f g (xs ++ ys) a c := by
  induction xs generalizing a with
  | nil => cases hx; exact hy
  | cons x rest ih => exact ⟨hx.1, ih hx.2⟩

private theorem prepFreeRoot_vaultRoots_thread
    {program_id system masterKey : solana_pubkey.Pubkey}
    {natives : List NativeVaultSpec24} {nv : NativeVaultSpec24}
    {nfToBytes : Digest24 → Array U8 40#usize}
    {cellBytes : PoolCellBytes24} {refBytes : PoolRefBytes24} {cellLamports : PoolCellLamports24}
    {rent : solana_rent.Rent}
    (sdk : AdoptedV1SdkRows24 program_id system cellBytes refBytes cellLamports)
    (hRentRow : ClusterRentMinRow24 rent nv.rentMin)
    (hRentZeroPos : ∀ r0, solana_rent.Rent.minimum_balance rent 0#usize = .ok r0 → 1 ≤ r0.val)
    (hDistinctVaultKeys : ∀ nv' ∈ natives, nv' ≠ nv → nv'.vaultKey ≠ nv.vaultKey)
    (r : PrepFreeProcessorRoot24 program_id masterKey natives nv nfToBytes
      cellBytes refBytes cellLamports rent) :
    V2.Funds.DoubleSpend.Sequence (·.pre) (·.post)
      (prepFreeRoot_to_vaultRoots sdk hRentRow hRentZeroPos hDistinctVaultKeys r) r.pre r.post := by
  rcases r with ⟨rPre, rPost, rKind, rWit⟩
  cases rWit <;> simp [prepFreeRoot_to_vaultRoots, V2.Funds.DoubleSpend.Sequence]

private theorem prepFreeRoot_vaultRoots_units
    {program_id system masterKey : solana_pubkey.Pubkey}
    {natives : List NativeVaultSpec24} {nv : NativeVaultSpec24}
    {nfToBytes : Digest24 → Array U8 40#usize}
    {cellBytes : PoolCellBytes24} {refBytes : PoolRefBytes24} {cellLamports : PoolCellLamports24}
    {rent : solana_rent.Rent}
    (sdk : AdoptedV1SdkRows24 program_id system cellBytes refBytes cellLamports)
    (hRentRow : ClusterRentMinRow24 rent nv.rentMin)
    (hRentZeroPos : ∀ r0, solana_rent.Rent.minimum_balance rent 0#usize = .ok r0 → 1 ≤ r0.val)
    (hDistinctVaultKeys : ∀ nv' ∈ natives, nv' ≠ nv → nv'.vaultKey ≠ nv.vaultKey)
    (r : PrepFreeProcessorRoot24 program_id masterKey natives nv nfToBytes
      cellBytes refBytes cellLamports rent) :
    rootsDepositedUnits nv (prepFreeRoot_to_vaultRoots sdk hRentRow hRentZeroPos hDistinctVaultKeys r) =
      r.kind.toVaultKind.depositedUnits ∧
    rootsWithdrawnUnits nv (prepFreeRoot_to_vaultRoots sdk hRentRow hRentZeroPos hDistinctVaultKeys r) =
      r.kind.toVaultKind.withdrawnUnits ∧
    rootsFeeUnits nv (prepFreeRoot_to_vaultRoots sdk hRentRow hRentZeroPos hDistinctVaultKeys r) =
      r.kind.toVaultKind.feeUnits := by
  rcases r with ⟨rPre, rPost, rKind, rWit⟩
  cases rWit <;>
    simp [prepFreeRoot_to_vaultRoots, rootsDepositedUnits, rootsWithdrawnUnits, rootsFeeUnits,
      WholeRootKind24.toVaultKind, VaultStepKind24.depositedUnits,
      VaultStepKind24.withdrawnUnits, VaultStepKind24.feeUnits]

private theorem prepFreeRoots_thread
    {p sys m vs nv enc cb rb cl rent}
    (sdk : AdoptedV1SdkRows24 p sys cb rb cl)
    (hRentRow : ClusterRentMinRow24 rent nv.rentMin)
    (hRentZeroPos : ∀ r0, solana_rent.Rent.minimum_balance rent 0#usize = .ok r0 → 1 ≤ r0.val)
    (hDistinct : ∀ nv' ∈ vs, nv' ≠ nv → nv'.vaultKey ≠ nv.vaultKey)
    (rs : List (PrepFreeProcessorRoot24 p m vs nv enc cb rb cl rent)) (a b : State)
    (h : V2.Funds.DoubleSpend.Sequence (·.pre) (·.post) rs a b) :
    V2.Funds.DoubleSpend.Sequence (·.pre) (·.post)
      (rs.flatMap (prepFreeRoot_to_vaultRoots sdk hRentRow hRentZeroPos hDistinct)) a b := by
  induction rs generalizing a with
  | nil => cases h; rfl
  | cons r rest ih =>
    obtain ⟨hPre, hRest⟩ := h
    rw [List.flatMap_cons, ← hPre]
    exact sequence_append
      (prepFreeRoot_vaultRoots_thread sdk hRentRow hRentZeroPos hDistinct r)
      (ih r.post hRest)

private theorem rootsUnits_append {p vs} (nv : NativeVaultSpec24)
    (xs ys : List (PinnedVaultRootStep24 p vs)) :
    rootsDepositedUnits nv (xs ++ ys) = rootsDepositedUnits nv xs + rootsDepositedUnits nv ys ∧
    rootsWithdrawnUnits nv (xs ++ ys) = rootsWithdrawnUnits nv xs + rootsWithdrawnUnits nv ys ∧
    rootsFeeUnits nv (xs ++ ys) = rootsFeeUnits nv xs + rootsFeeUnits nv ys := by
  simp [rootsDepositedUnits, rootsWithdrawnUnits, rootsFeeUnits, List.map_append, List.sum_append]

private theorem forestStep_units_eq (st : ForestSnapshot24) (steps : List (PinnedForestStep24 poseidon24Ops)) :
    (steps.map fun s => match s with | .deposit _ _ amt _ _ => amt.val | _ => 0).sum =
      totalDeposited24 (forestTraceEvents24 poseidon24Ops st steps) ∧
    (steps.map fun s => match s with | .terminal _ pub _ _ => pubWithdrawnAmount24 pub | _ => 0).sum =
      totalWithdrawn24 (forestTraceEvents24 poseidon24Ops st steps) ∧
    (steps.map fun s => match s with | .terminal _ pub _ _ => pub.feeAmount.val | _ => 0).sum =
      totalFees24 (forestTraceEvents24 poseidon24Ops st steps) := by
  induction steps generalizing st with
  | nil => simp [forestTraceEvents24, totalDeposited24, totalWithdrawn24, totalFees24]
  | cons step rest ih =>
    have hRest := ih (stepForest24 poseidon24Ops st step).1
    cases step with
    | deposit l o amt asset salt =>
      simp only [forestTraceEvents24, stepForest24,
        totalDeposited24, totalWithdrawn24, totalFees24, List.map_cons, List.sum_cons,
        Nat.zero_add, hRest.1, hRest.2.1, hRest.2.2, and_self]
    | checkpoint seq =>
      simp only [forestTraceEvents24, stepForest24,
        totalDeposited24, totalWithdrawn24, totalFees24, List.map_cons, List.sum_cons,
        Nat.zero_add, hRest.1, hRest.2.1, hRest.2.2, and_self]
    | terminal l pub seq hp =>
      simp only [forestTraceEvents24, stepForest24,
        totalDeposited24, totalWithdrawn24, totalFees24, pubWithdrawnAmount24, pubFeeAmount24,
        List.map_cons, List.sum_cons, Nat.zero_add] at hRest ⊢
      exact ⟨hRest.1, by rw [hRest.2.1], by rw [hRest.2.2]⟩
    | neutral =>
      simp only [forestTraceEvents24, stepForest24,
        List.map_cons, List.sum_cons, Nat.zero_add, hRest.1, hRest.2.1, hRest.2.2, and_self]

private theorem sequence_map {α β γ : Type} {f1 g1 : α → γ} {f2 g2 : β → γ}
    (h : α → β) (hf : ∀ x, f2 (h x) = f1 x) (hg : ∀ x, g2 (h x) = g1 x)
    (xs : List α) (a b : γ)
    (hs : V2.Funds.DoubleSpend.Sequence f1 g1 xs a b) :
    V2.Funds.DoubleSpend.Sequence f2 g2 (xs.map h) a b := by
  induction xs generalizing a with
  | nil => exact hs
  | cons x rest ih => exact ⟨(hf x).trans hs.1, by rw [hg]; exact ih (g1 x) hs.2⟩

/-- **Headline Preparation-Free Run Builder (`prepFreeTrace_to_pinnedV2PoolRun24`)**:
turns any `PrepFreeImageRun` (ZERO `hPagePrepVaultSame`, ZERO `hMarkerPrepVaultSame`, ZERO new
runtime rows) into an exact `PinnedV2PoolRun24` ready for `theoremA5_V2_pin2_deterministic` and
the full `Q = 2^96` probabilistic funds theorem. -/
noncomputable def prepFreeTrace_to_pinnedV2PoolRun24
    {program_id system masterKey : solana_pubkey.Pubkey}
    {natives : List NativeVaultSpec24} {nv : NativeVaultSpec24}
    {cellBytes : PoolCellBytes24} {refBytes : PoolRefBytes24} {cellLamports : PoolCellLamports24}
    {rent : solana_rent.Rent}
    (sdk : AdoptedV1SdkRows24 program_id system cellBytes refBytes cellLamports)
    (hRentRow : ClusterRentMinRow24 rent nv.rentMin)
    (hRentZeroPos : ∀ r0, solana_rent.Rent.minimum_balance rent 0#usize = .ok r0 → 1 ≤ r0.val)
    (r : PrepFreeImageRun program_id system masterKey natives nv
      cellBytes refBytes cellLamports rent) :
    PinnedV2PoolRun24 program_id system poseidon24Ops masterKey natives nv := by
  let toMarkerTx : PrepFreeProcessorTx24 program_id system masterKey natives nv r.nfToBytes
      cellBytes refBytes cellLamports rent → PinnedPoolTxStep24 program_id system masterKey :=
    fun tx => {
      pre := tx.pre, entry := tx.entry, tentative := tx.tentative, post := tx.post,
      committed := tx.committed,
      roots := tx.roots.map (prepFreeRoot_to_markerRoot sdk hRentRow hRentZeroPos r.hDistinctVaultKeys),
      hPreprocess := tx.hPreprocess, hCommitAfter := tx.hCommitAfter,
      hRootsThread := fun hc => sequence_map
        (prepFreeRoot_to_markerRoot sdk hRentRow hRentZeroPos r.hDistinctVaultKeys)
        (fun x => by rcases x with ⟨_, _, _, _⟩; rfl)
        (fun x => by rcases x with ⟨_, _, _, _⟩; rfl)
        tx.roots tx.entry tx.tentative (tx.hRootsThread hc),
      hRollback := tx.hRollback }
  let toVaultTx : PrepFreeProcessorTx24 program_id system masterKey natives nv r.nfToBytes
      cellBytes refBytes cellLamports rent → PinnedVaultTxStep24 program_id system natives :=
    fun tx => {
      pre := tx.pre, entry := tx.entry, tentative := tx.tentative, post := tx.post,
      committed := tx.committed,
      roots := tx.roots.flatMap (prepFreeRoot_to_vaultRoots sdk hRentRow hRentZeroPos r.hDistinctVaultKeys),
      hPreprocess := tx.hPreprocess, hCommitAfter := tx.hCommitAfter,
      hRootsThread := fun hc => prepFreeRoots_thread sdk hRentRow hRentZeroPos r.hDistinctVaultKeys
        tx.roots tx.entry tx.tentative (tx.hRootsThread hc),
      hRollback := tx.hRollback }
  have hMThread : V2.Funds.DoubleSpend.Sequence (·.pre) (·.post) (r.txs.map toMarkerTx) r.sInit r.sAfter :=
    sequence_map toMarkerTx (fun _ => rfl) (fun _ => rfl) r.txs r.sInit r.sAfter r.hThread
  have hVThread : V2.Funds.DoubleSpend.Sequence (·.pre) (·.post) (r.txs.map toVaultTx) r.sInit r.sAfter :=
    sequence_map toVaultTx (fun _ => rfl) (fun _ => rfl) r.txs r.sInit r.sAfter r.hThread
  have hNfAlign : (forestStepNullifiers24 (prepFreeTraceForestSteps r.txs)).map r.nfToBytes =
      committedMarkerNullifiers24 (r.txs.map toMarkerTx) := by
    unfold prepFreeTraceForestSteps committedMarkerNullifiers24 committedNullifiersMulti
    induction r.txs with
    | nil => rfl
    | cons tx rest ih =>
      simp only [List.flatMap_cons, List.map_cons, forestStepNullifiers24, List.filterMap_append,
        List.map_append] at ih ⊢
      rw [ih]
      congr 1
      cases hc : tx.committed with
      | false => simp [toMarkerTx, hc]
      | true =>
        simp only [toMarkerTx, hc, ↓reduceIte, rootsNullifiers]
        induction tx.roots with
        | nil => rfl
        | cons rt tl ihr =>
          rcases rt with ⟨_, _, rk, _⟩
          simp only [List.map_cons, List.filterMap_cons]
          cases rk <;>
            simp only [WholeRootKind24.toForestStep, WholeRootKind24.spentNf,
              prepFreeRoot_to_markerRoot, List.map_cons]
          · exact ihr
          · exact ihr
          · exact congrArg _ ihr
          · exact ihr
  have hUnitsAlign :
      txsDepositedUnits nv (r.txs.map toVaultTx) =
        ((prepFreeTraceForestSteps r.txs).map fun s => match s with | .deposit _ _ amt _ _ => amt.val | _ => 0).sum ∧
      txsWithdrawnUnits nv (r.txs.map toVaultTx) =
        ((prepFreeTraceForestSteps r.txs).map fun s => match s with | .terminal _ pub _ _ => pubWithdrawnAmount24 pub | _ => 0).sum ∧
      txsFeeUnits nv (r.txs.map toVaultTx) =
        ((prepFreeTraceForestSteps r.txs).map fun s => match s with | .terminal _ pub _ _ => pub.feeAmount.val | _ => 0).sum := by
    unfold prepFreeTraceForestSteps
    induction r.txs with
    | nil => simp [txsDepositedUnits, txsWithdrawnUnits, txsFeeUnits]
    | cons tx rest ih =>
      simp only [List.map_cons, List.flatMap_cons, List.map_append, List.sum_append] at ih ⊢
      cases hc : tx.committed with
      | false =>
        simp only [txsDepositedUnits, txsWithdrawnUnits, txsFeeUnits, List.map_cons, List.sum_cons,
          toVaultTx, hc, Bool.false_eq_true, ↓reduceIte, List.map_nil, List.sum_nil, Nat.zero_add] at ih ⊢
        exact ih
      | true =>
        have hRootsEq :
            rootsDepositedUnits nv (tx.roots.flatMap (prepFreeRoot_to_vaultRoots sdk hRentRow hRentZeroPos r.hDistinctVaultKeys)) =
              ((tx.roots.map fun rt => rt.kind.toForestStep).map fun s => match s with | .deposit _ _ amt _ _ => amt.val | _ => 0).sum ∧
            rootsWithdrawnUnits nv (tx.roots.flatMap (prepFreeRoot_to_vaultRoots sdk hRentRow hRentZeroPos r.hDistinctVaultKeys)) =
              ((tx.roots.map fun rt => rt.kind.toForestStep).map fun s => match s with | .terminal _ pub _ _ => pubWithdrawnAmount24 pub | _ => 0).sum ∧
            rootsFeeUnits nv (tx.roots.flatMap (prepFreeRoot_to_vaultRoots sdk hRentRow hRentZeroPos r.hDistinctVaultKeys)) =
              ((tx.roots.map fun rt => rt.kind.toForestStep).map fun s => match s with | .terminal _ pub _ _ => pub.feeAmount.val | _ => 0).sum := by
          induction tx.roots with
          | nil => simp [rootsDepositedUnits, rootsWithdrawnUnits, rootsFeeUnits]
          | cons rt tl ihr =>
            rw [List.flatMap_cons, (rootsUnits_append nv _ _).1, (rootsUnits_append nv _ _).2.1,
              (rootsUnits_append nv _ _).2.2]
            have hu := prepFreeRoot_vaultRoots_units sdk hRentRow hRentZeroPos r.hDistinctVaultKeys rt
            rcases rt with ⟨_, _, rk, _⟩
            cases rk with
            | as2d _ _ _ _ _ | as2c _ | neutral =>
              simp only [List.map_cons, List.sum_cons, WholeRootKind24.toVaultKind,
                WholeRootKind24.toForestStep, VaultStepKind24.depositedUnits,
                VaultStepKind24.withdrawnUnits, VaultStepKind24.feeUnits] at hu ihr ⊢
              omega
            | asq2 _ pub _ _ =>
              have hWdr : pubWithdrawnAmount24 pub = pub.withdrawnAmount.val := by
                cases hk : pub.kind with
                | privateTransfer =>
                  have hShape := pub.kindShape
                  simp only [pubWithdrawnAmount24, hk] at hShape ⊢
                  exact hShape.2.symm
                | withdrawal => simp [pubWithdrawnAmount24, hk]
              simp only [List.map_cons, List.sum_cons, WholeRootKind24.toVaultKind,
                WholeRootKind24.toForestStep, VaultStepKind24.depositedUnits,
                VaultStepKind24.withdrawnUnits, VaultStepKind24.feeUnits, hWdr] at hu ihr ⊢
              omega
        simp only [txsDepositedUnits, txsWithdrawnUnits, txsFeeUnits, List.map_cons, List.sum_cons,
          toVaultTx, hc, ↓reduceIte] at ih ⊢
        omega
  have hStepEv := forestStep_units_eq (genesisForestSnapshot24 poseidon24Ops) (prepFreeTraceForestSteps r.txs)
  exact {
    hNvMem := r.hNvMem, sInit := r.sInit, sAfter := r.sAfter,
    nfToBytes := r.nfToBytes, hNfToBytesInj := r.hNfToBytesInj,
    markerTxs := r.txs.map toMarkerTx, hMarkerThread := hMThread,
    vaultTxs := r.txs.map toVaultTx, hVaultThread := hVThread,
    hVaultInitSafe := r.hVaultInitSafe,
    forestSteps := prepFreeTraceForestSteps r.txs,
    hForestValid := physical_forest r.images,
    hNullifierAlign := hNfAlign,
    hDepositAlign := hUnitsAlign.1.trans hStepEv.1,
    hWithdrawnAlign := hUnitsAlign.2.1.trans hStepEv.2.1,
    hFeeAlign := hUnitsAlign.2.2.trans hStepEv.2.2 }

/-- Preparation-free deposit root builder (upgrades `funds5.Deposit.deposit_root` by dropping
`(prep nv.vaultKey).copied_lamports = (pre nv.vaultKey).copied_lamports`). -/
theorem prepFree_deposit_root {p : PK} {a : Slice AI} {ix : Slice U8}
    {vs : List NativeVaultSpec24} {nv : NativeVaultSpec24}
    {enc : Digest24 → Array U8 40#usize} {cb : PoolCellBytes24} {rb : PoolRefBytes24}
    {cl : PoolCellLamports24} {pre post : State}
    (proc : processor.process_instruction p a ix = .ok (.Ok ()))
    (magic : classifyPoolMagic ix = .as2d) (ma : AccountsMatchState24 cb cl pre a)
    (native : ∀ i, load_deposit_inputs_24 p a ix = .ok (.Ok i) →
      vault.is_native_sol_identity_v1 i.master.identity = .ok true) :
    ∃ rent m inputs d start slice plan page len mode,
      solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok rent) ∧
      Slice.index_usize a 0#usize = .ok m ∧
      load_deposit_inputs_24 p a ix = .ok (.Ok inputs) ∧
      decode_pair_forest_deposit_w24_instruction ix = .ok (.Ok d) ∧
      nativeRange a start = .ok slice ∧
      settle_deposit_transfer_24 rt p () a start (.Native plan) = .ok (.Ok (), ()) ∧
      write_deposit_accounts_24 a page len mode inputs = .ok (.Ok ()) ∧
      ∃ (small : d.lane_id.val < 8) (amt : inputs.amount.val < 2^30),
      ∀ prep settled, AtomPoolOwnerWriteRow24 p pre prep →
      (∀ v, Slice.index_usize slice 1#usize = .ok v → v.key = nv.vaultKey) →
      AtomPoolOwnerWriteRow24 p prep settled → NativeCopy slice plan settled →
      DepositWrites a mode page inputs settled post →
      Nonempty (PrepFreeRootWitness24 p m.key vs nv enc cb rb cl rent pre post
        (.as2d ⟨d.lane_id.val,small⟩ (digest24OfArray d.owner_key) ⟨inputs.amount.val,amt⟩
          (inputs.master.identity.asset_id.val : M24)
          (saltDigest d.lane_id.val inputs.lane.tree.next_leaf_index.val))) := by
  obtain ⟨_,length,run⟩ := process_instruction_complete_dispatch _ _ _ proc
  have dispatch := dispatch_pool_instruction_v1_exact _ _ _ length run
  rw [magic] at dispatch
  obtain ⟨rent,⟨⟩,hRent,h⟩ := dispatch
  obtain ⟨inputs,kind,start,expected,pl,upd,adj,page,len,mode,load,hn,plan,adjust,settle,write⟩ :=
    deposit_calls h
  rw [native _ load] at hn
  cases Result.ok_injective hn
  obtain ⟨m,slice,raw,hm,range,plan0,rfl⟩ := native_plan plan
  obtain ⟨final,rfl,_⟩ := adjust_deposit_transfer_plan_native_preserves_vault _ _ _ adjust
  obtain ⟨d,_,_,_,hd,small,_,_,amt,_⟩ := deposit_leaf load
  refine ⟨rent,m,inputs,d,start,slice,final,page,len,mode,hRent,hm,load,hd,range,settle,write,small,amt,?_⟩
  intro prep settled cpi key sys copied writes
  refine ⟨.as2d _ _ _ _ _ a ix proc magic prep settled cpi start inputs.amount rfl
    inputs.master.identity slice raw final upd plan0 ?_ adjust settle sys ?_ page len mode inputs write writes⟩
  · rintro three v ⟨back,exact3⟩ idx
    have read := native_vault_index exact3 idx
    exact ⟨key _ read,indexed_match (native_match ma range) read⟩
  · rintro src dest ⟨s,v,hs,⟨back,hv⟩,invoke⟩
    change nativeRange a start = .ok s at hs
    rw [range] at hs
    cases Result.ok_injective hs
    exact copied v back src dest hv invoke

/-- Preparation-free checkpoint root builder (lifting `funds5.Creation.checkpoint_root`
into `PrepFreeRootWitness24.as2c` while retaining `Rent::get` and `Publication`). -/
theorem prepFree_checkpoint_root {p : PK} {a : Slice AI} {ix : Slice U8}
    {vs : List NativeVaultSpec24} {nv : NativeVaultSpec24}
    {enc : Digest24 → Array U8 40#usize} {cb : PoolCellBytes24} {rb : PoolRefBytes24}
    {cl : PoolCellLamports24} {pre post : State}
    (st : ForestSnapshot24)
    (proc : processor.process_instruction p a ix = .ok (.Ok ()))
    (magic : classifyPoolMagic ix = .as2c)
    (ma : AccountsMatchState24 cb cl pre a) (row : PoolBorrowCarried24 cb rb) :
    ∃ rent m c master lanes ck len bytes image,
      solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok rent) ∧
      Slice.index_usize a 0#usize = .ok m ∧ Slice.index_usize a 9#usize = .ok c ∧
      aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_master_v1 (bytesAt pre m.key) =
        .ok (.Ok master) ∧
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice AI) a
        { start := 1#usize, «end» := 9#usize } = .ok lanes ∧
      encode_checkpoint_24 ck = .ok bytes ∧ ck.sequence = master.next_checkpoint_sequence ∧
      write_checkpoint_accounts_24 c m len bytes image = .ok (.Ok ()) ∧
      (TracksLanes lanes pre st → PairForestCheckpoint24.decode (Array.to_slice bytes) = .ok (.Ok ck) →
        Publication st master.next_checkpoint_sequence (Array.to_slice bytes)) ∧
      ∀ created mid, AtomPoolOwnerWriteRow24 p pre created →
        WriteAt created mid c 0#usize 200#usize (Array.to_slice bytes) →
        WriteAt mid post m 0#usize 384#usize (Array.to_slice image) →
        Nonempty (PrepFreeRootWitness24 p m.key vs nv enc cb rb cl rent pre post
          (.as2c master.next_checkpoint_sequence)) := by
  obtain ⟨_,length,run⟩ := process_instruction_complete_dispatch _ _ _ proc
  have dispatch := dispatch_pool_instruction_v1_exact _ _ _ length run
  rw [magic] at dispatch
  obtain ⟨rent,⟨⟩,hRent,h⟩ := dispatch
  obtain ⟨m,c,len,bytes,img,ref,back,s,master,lanes,ck,hm,hc,borrow,deref,decode,range,read,
    seq,encode,write⟩ := checkpoint_calls h
  rw [borrowed_bytes ma row hm borrow deref] at decode
  refine ⟨rent,m,c,master,lanes,ck,len,bytes,img,hRent,hm,hc,decode,range,encode,seq,write,?_,?_⟩
  · intro inv round
    have sub : AccountsMatchState24 cb cl pre lanes := by
      simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice.index] at range
      split at range
      · rw [← Result.ok_injective range]
        intro i hi
        simp only [Slice.from_val,List.slice,List.getElem_take,List.getElem_drop]
        apply ma
      · simp at range
    obtain ⟨roots,eq,links⟩ := all_lanes sub row inv read
    exact ⟨roots,ck,round,seq,eq,links⟩
  · intro created mid cpi first second
    obtain ⟨f,g,_⟩ := write_checkpoint_accounts_24_unfold_and_preserve (program_id := p) _ _ _ _ _ write
    exact ⟨.as2c _ a ix proc magic created cpi c m len bytes img write ⟨mid,first f,second g⟩⟩

/-- Preparation-free terminal root builder (upgrades `funds5.Terminal.terminal_root` by dropping
`(prep nv.vaultKey).copied_lamports = (pre nv.vaultKey).copied_lamports`). -/
theorem prepFree_terminal_root {p : PK} {a : Slice AI} {ix : Slice U8}
    {vs : List NativeVaultSpec24} {nv : NativeVaultSpec24}
    {enc : Digest24 → Array U8 40#usize} {cb : PoolCellBytes24} {rb : PoolRefBytes24}
    {cl : PoolCellLamports24} {pre post : State}
    (proc : processor.process_instruction p a ix = .ok (.Ok ()))
    (magic : classifyPoolMagic ix = .asq2) (ma : AccountsMatchState24 cb cl pre a)
    (keys : PoolPubkeyEqRow) (row : PoolBorrowCarried24 cb rb)
    (clones : PoolAccountInfoCloneRow24) :
    ∃ rent m n reqBytes req master lane native wd layout w f marker nf nfBytes bytes,
      solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok rent) ∧
      Slice.index_usize a 0#usize = .ok m ∧
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
        ix { «end» := n } = .ok reqBytes ∧
      PairForestTerminalRequest24.decode reqBytes = .ok (.Ok req) ∧
      decode_and_validate_inputs_w24 p a req = .ok (.Ok (master,lane)) ∧
      vault.is_native_sol_identity_v1 master.identity = .ok native ∧
      PaymentPublic24.nullifier req.payment = .ok nf ∧
      aspis_statement.poseidon24.encode_digest24_canonical nf = .ok nfBytes ∧
      Slice.index_usize a (layout : SpendLayout24).marker_index = .ok marker ∧
      is_withdrawal_24 req.payment = .ok wd ∧
      (∃ hints, plan_custody_transfers_w24 p a m master req layout.token_start hints native rent =
        .ok (.Ok (w,f))) ∧
      settle_custody_w24 a m layout.token_start wd w f = .ok (.Ok ()) ∧
      ∃ root i len, write_terminal_state_w24 a lane.tree.root bytes root i layout.page nfBytes
        layout.marker_index len = .ok (.Ok ()) ∧
      ∃ (event : Preparation p pre marker) (fit : PaymentFits req.payment) (small : req.output_lane.val < 8),
      ∀ prep settled, native = true → enc (digest24OfArray nf) = nfBytes →
      AtomPoolOwnerWriteRow24 p pre prep → event.read prep →
      (∀ v, Slice.index_usize a layout.token_start = .ok v → v.key = nv.vaultKey) →
      DebitSteps a layout.token_start wd w f prep settled →
      TerminalWrites a layout.marker_index bytes nfBytes layout.page lane.tree.root root i settled post →
      Nonempty (PrepFreeRootWitness24 p m.key vs nv enc cb rb cl rent pre post
        (.asq2 ⟨req.output_lane.val,small⟩ (poolPayment req.payment fit)
          req.checkpoint_sequence (pay_match fit).2.2)) := by
  obtain ⟨_,length,run⟩ := process_instruction_complete_dispatch _ _ _ proc
  have dispatch := dispatch_pool_instruction_v1_exact _ _ _ length run
  rw [magic] at dispatch
  obtain ⟨clock,rent,⟨⟩,_,hRent,ht⟩ := dispatch
  obtain ⟨r,n,q,master,lane,native,wd,layout,m,marker,payer,sys,hints,w,f,nf,b,len,ret,bytes,root,i,
    slice,dec,inputs,hn,hw,hm,hk,_,_,plan,hnf,he,create,verify,settle,write⟩ := terminal_calls ht
  have fit := payment_of_return verify
  obtain ⟨event⟩ := prepared keys row clones (indexed_match ma hk) create
  refine ⟨rent,m,n,r,q,master,lane,native,wd,layout,w,f,marker,nf,b,bytes,hRent,hm,slice,dec,inputs,hn,hnf,he,hk,
    hw,⟨hints,plan⟩,settle,root,i,len,write,
    event,fit,output_lane_bound dec,?_⟩
  intro prep settled isNative encode cpi read vaultKey steps writes
  have shape := prepared_shape read
  subst native
  have null : (poolPayment q.payment fit).nullifier = digest24OfArray nf := by
    generalize q.payment = pay at fit hnf ⊢
    cases pay <;> unfold PaymentPublic24.nullifier at hnf <;> cases Result.ok_injective hnf <;> rfl
  have how : wd = (match q.payment with | .Withdrawal _ => true | .PrivateTransfer _ => false) := by
    cases e : q.payment <;> rw [e] at hw <;> exact (Result.ok_injective hw).symm
  have eff := custody_effect settle steps
  rw [how] at settle eff
  refine ⟨.asq2 _ _ _ _ a ix proc magic prep settled cpi m rfl master q
    (by generalize q.payment = pay at fit ⊢; cases pay <;> exact ⟨rfl,rfl⟩) layout.token_start hints w f plan
    (fun v hv => ⟨vaultKey _ hv, indexed_match ma hv⟩) settle eff
    payer marker sys len (indexed_match ma hk) ?_ lane.tree.root bytes root i layout.page
    layout.marker_index hk ?_ shape ?_⟩
  · rw [null,encode]; exact create
  · rw [null,encode]; exact write
  · rw [null,encode]; exact writes

/-- Exact deterministic unfolding of `process_pair_forest_deposit_w24` (`d9243c1d` line 41990),
retaining every intermediate call equation so callers can pin a single executed `AS2D` call
without universally quantifying over arbitrary transfer plans or write modes. -/
theorem deposit_calls_exact {p : PK} {a : Slice AI} {ix : Slice U8} {rent : solana_rent.Rent}
    (h : process_pair_forest_deposit_w24 rt p a ix rent () = .ok (.Ok (), ())) :
    ∃ inputs laneAcc curPage native mode start expected plan page len updated adjusted,
      load_deposit_inputs_24 p a ix = .ok (.Ok inputs) ∧
      Slice.index_usize a 1#usize = .ok laneAcc ∧
      Slice.index_usize a 2#usize = .ok curPage ∧
      vault.is_native_sol_identity_v1 inputs.master.identity = .ok native ∧
      select_deposit_page_mode_24 p a laneAcc curPage inputs.lane inputs.next_seq native =
        .ok (.Ok (mode, start, expected)) ∧
      plan_deposit_transfer_24 p a inputs start expected native rent = .ok (.Ok plan) ∧
      prepare_deposit_writable_page_24 rt p a laneAcc curPage mode native start rent () =
        .ok (.Ok (page, len, updated), ()) ∧
      adjust_deposit_transfer_plan_24 plan updated = .ok (.Ok adjusted) ∧
      settle_deposit_transfer_24 rt p () a start adjusted = .ok (.Ok (), ()) ∧
      write_deposit_accounts_24 a page len mode inputs = .ok (.Ok ()) := by
  unfold process_pair_forest_deposit_w24 at h
  takeCall h r load
  cases r with
  | Err => cases Result.ok_injective h
  | Ok inputs =>
    takeCall h laneAcc hl
    takeCall h curPage hp
    takeCall h native hn
    takeCall h r1 hm
    cases r1 with
    | Err => cases Result.ok_injective h
    | Ok v =>
      obtain ⟨mode, start, expected⟩ := v
      takeCall h r2 plan
      cases r2 with
      | Err => cases Result.ok_injective h
      | Ok pl =>
        takePair h r3 prep
        cases r3 with
        | Err => cases Result.ok_injective h
        | Ok v =>
          obtain ⟨page, len, updated⟩ := v
          takeCall h r4 adj
          cases r4 with
          | Err => cases Result.ok_injective h
          | Ok adjusted =>
            takePair h r5 settle
            cases r5 with
            | Err => cases Result.ok_injective h
            | Ok u =>
              cases u
              takeCall h r6 write
              refine ⟨inputs, laneAcc, curPage, native, mode, start, expected, pl, page, len,
                updated, adjusted, load, hl, hp, hn, hm, plan, prep, adj, settle, ?_⟩
              finishPair h write

/-- Preparation-free deposit root builder retaining all exact per-call deterministic equations
for the executed `AS2D` instruction. -/
theorem prepFree_deposit_root_exact {p : PK} {a : Slice AI} {ix : Slice U8}
    {vs : List NativeVaultSpec24} {nv : NativeVaultSpec24}
    {enc : Digest24 → Array U8 40#usize} {cb : PoolCellBytes24} {rb : PoolRefBytes24}
    {cl : PoolCellLamports24} {pre post : State}
    (proc : processor.process_instruction p a ix = .ok (.Ok ()))
    (magic : classifyPoolMagic ix = .as2d) (ma : AccountsMatchState24 cb cl pre a)
    (native : ∀ i, load_deposit_inputs_24 p a ix = .ok (.Ok i) →
      vault.is_native_sol_identity_v1 i.master.identity = .ok true) :
    ∃ rent m inputs d laneAcc curPage mode start expected slice pl page len upd plan,
      solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok rent) ∧
      Slice.index_usize a 0#usize = .ok m ∧
      load_deposit_inputs_24 p a ix = .ok (.Ok inputs) ∧
      decode_pair_forest_deposit_w24_instruction ix = .ok (.Ok d) ∧
      Slice.index_usize a 1#usize = .ok laneAcc ∧
      Slice.index_usize a 2#usize = .ok curPage ∧
      select_deposit_page_mode_24 p a laneAcc curPage inputs.lane inputs.next_seq true =
        .ok (.Ok (mode, start, expected)) ∧
      nativeRange a start = .ok slice ∧
      plan_deposit_transfer_24 p a inputs start expected true rent = .ok (.Ok pl) ∧
      prepare_deposit_writable_page_24 rt p a laneAcc curPage mode true start rent () =
        .ok (.Ok (page, len, upd), ()) ∧
      adjust_deposit_transfer_plan_24 pl upd = .ok (.Ok (.Native plan)) ∧
      settle_deposit_transfer_24 rt p () a start (.Native plan) = .ok (.Ok (), ()) ∧
      write_deposit_accounts_24 a page len mode inputs = .ok (.Ok ()) ∧
      ∃ (small : d.lane_id.val < 8) (amt : inputs.amount.val < 2^30),
      ∀ prep settled, AtomPoolOwnerWriteRow24 p pre prep →
      (∀ v, Slice.index_usize slice 1#usize = .ok v → v.key = nv.vaultKey) →
      AtomPoolOwnerWriteRow24 p prep settled → NativeCopy slice plan settled →
      DepositWrites a mode page inputs settled post →
      Nonempty (PrepFreeRootWitness24 p m.key vs nv enc cb rb cl rent pre post
        (.as2d ⟨d.lane_id.val,small⟩ (digest24OfArray d.owner_key) ⟨inputs.amount.val,amt⟩
          (inputs.master.identity.asset_id.val : M24)
          (saltDigest d.lane_id.val inputs.lane.tree.next_leaf_index.val))) := by
  obtain ⟨_, length, run⟩ := process_instruction_complete_dispatch _ _ _ proc
  have dispatch := dispatch_pool_instruction_v1_exact _ _ _ length run
  rw [magic] at dispatch
  obtain ⟨rent, ⟨⟩, hRent, h⟩ := dispatch
  obtain ⟨inputs, laneAcc, curPage, kind, mode, start, expected, pl, page, len, upd, adj,
    load, hl, hp, hn, hsel, plan, hprep, adjust, settle, write⟩ := deposit_calls_exact h
  rw [native _ load] at hn
  cases Result.ok_injective hn
  obtain ⟨m, slice, raw, hm, range, plan0, rfl⟩ := native_plan plan
  obtain ⟨final, rfl, _⟩ := adjust_deposit_transfer_plan_native_preserves_vault _ _ _ adjust
  obtain ⟨d, _, _, _, hd, small, _, _, amt, _⟩ := deposit_leaf load
  refine ⟨rent, m, inputs, d, laneAcc, curPage, mode, start, expected, slice, .Native raw,
    page, len, upd, final, hRent, hm, load, hd, hl, hp, hsel, range, plan, hprep, adjust,
    settle, write, small, amt, ?_⟩
  intro prep settled cpi key sys copied writes
  refine ⟨.as2d _ _ _ _ _ a ix proc magic prep settled cpi start inputs.amount rfl
    inputs.master.identity slice raw final upd plan0 ?_ adjust settle sys ?_ page len mode inputs write writes⟩
  · rintro three v ⟨back, exact3⟩ idx
    have read := native_vault_index exact3 idx
    exact ⟨key _ read, indexed_match (native_match ma range) read⟩
  · rintro src dest ⟨s, v, hs, ⟨back, hv⟩, invoke⟩
    change nativeRange a start = .ok s at hs
    rw [range] at hs
    cases Result.ok_injective hs
    exact copied v back src dest hv invoke

/-- Exact deterministic unfolding of `process_pair_forest_checkpoint_w24` (`d9243c1d` line 42460),
retaining every field equation pinning `ck`, `bytes`, and `masterImage` uniquely to `(p, a, pre)`. -/
theorem checkpoint_calls_exact {p : PK} {a : Slice AI} {ix : Slice U8} {rent : solana_rent.Rent}
    (h : process_pair_forest_checkpoint_w24 rt p a ix rent () = .ok (.Ok (), ())) :
    ∃ m c len bytes masterImage ref back s master lanes,
      ∃ (ck : aspis_statement.pool_v1.f5w24_types.PairForestCheckpoint24),
      Slice.index_usize a 0#usize = .ok m ∧ Slice.index_usize a 9#usize = .ok c ∧
      AspisV2Pool.solana_account_info.AccountInfo.try_borrow_data m = .ok (.Ok ref, back) ∧
      AspisV2Pool.core.cell.Ref.Insts.CoreOpsDerefDeref.deref ref = .ok s ∧
      aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_master_v1 s =
        .ok (.Ok master) ∧
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice AI) a
        { start := 1#usize, «end» := 9#usize } = .ok lanes ∧
      read_checkpoint_lanes_w24 p m.key master lanes = .ok (.Ok (ck.global_root, ck.lane_sequences)) ∧
      AspisV2Pool.solana_pubkey.Pubkey.to_bytes m.key = .ok ck.master ∧
      ck.deployment_domain = master.identity.deployment_domain ∧
      ck.sequence = master.next_checkpoint_sequence ∧
      (∃ addr, pair_forest.pool_v1_pair_forest_checkpoint_address p m.key
        master.next_checkpoint_sequence = .ok (addr, ck.bump)) ∧
      encode_checkpoint_24 ck = .ok bytes ∧
      (∃ nextSeq, U64.checked_add master.next_checkpoint_sequence 1#u64 = some nextSeq ∧
        aspis_statement.pool_v1.pair_forest_accounts.encode_pool_v1_pair_forest_master_v1
          { master with
            has_checkpoint := true,
            next_checkpoint_sequence := nextSeq,
            last_checkpoint_lane_sequences := ck.lane_sequences } = .ok (.Ok masterImage)) ∧
      write_checkpoint_accounts_24 c m len bytes masterImage = .ok (.Ok ()) := by
  unfold process_pair_forest_checkpoint_w24 at h
  takeTry h req hr
  takeTry h count hcount
  takeTry h unique hu
  takeCall h m hm
  takeCall h c hc
  takeCall h payer hp
  takeCall h sys hs
  takeTry h pay hpay
  takeTry h prog hprog
  try dsimp only at h
  split at h
  · cases Result.ok_injective h
  takeCall h data hd
  obtain ⟨r, back⟩ := data
  rcases r with ref | err
  case Err => cases Result.ok_injective h
  takeCall h s hdata
  takeCall h decoded hdecoded
  takeTry h master hmaster
  unfold core.result.Result.map_err at hmaster
  rcases decoded with val | error
  case Err =>
    rw [result_bind_eq_ok_iff] at hmaster
    obtain ⟨_, _, he⟩ := hmaster
    cases Result.ok_injective he
  cases core.result.Result.Ok.inj (Result.ok_injective hmaster)
  takeCall h s1 hs1
  takeCall h s2 hs2
  takeCall h s3 hs3
  takeCall h b hb
  split at h
  case isFalse => rejectPair h
  takeCall h key hk
  takeCall h ne hne
  split at h
  · rejectPair h
  split at h
  · rejectPair h
  takeCall h lanes hl
  takeCall h read hr8
  rcases read with ⟨root, seqs⟩ | err
  case Err => cases Result.ok_injective h
  takeCall h next hnext
  rw [result_lift_eq_ok] at hnext
  have hnextEq : U64.checked_add master.next_checkpoint_sequence 1#u64 = next :=
    Result.ok_injective hnext
  cases next
  case none => rejectPair h
  case some nextSeq =>
    takeCall h address ha
    obtain ⟨addr, bump⟩ := address
    takeTry h plan hplan
    takeCall h bytes hbytes
    takeCall h enc he
    takeTry h image him
    have hEncOk : enc = .Ok image := by
      cases enc with
      | Ok v =>
        unfold core.result.Result.map_err at him
        cases core.result.Result.Ok.inj (Result.ok_injective him)
        rfl
      | Err e =>
        unfold core.result.Result.map_err at him
        rw [result_bind_eq_ok_iff] at him
        obtain ⟨_, _, herr⟩ := him
        cases Result.ok_injective herr
    have hMasterImg :
        aspis_statement.pool_v1.pair_forest_accounts.encode_pool_v1_pair_forest_master_v1
          { master with
            has_checkpoint := true,
            next_checkpoint_sequence := nextSeq,
            last_checkpoint_lane_sequences := seqs } = .ok (.Ok image) :=
      he.trans (congrArg Result.ok hEncOk)
    takeCall h fresh hf
    split at h
    · takeCall h seq hseq
      takeCall h seed hseed
      takeCall h s6 hs6
      takeCall h s7 hs7
      takeCall h seeds hseeds
      takeTryPair h created hcr
      takeCall h checked hcheck
      rcases checked with len | err
      case Err => cases Result.ok_injective h
      takeCall h w hw
      refine ⟨m, c, len, bytes, image, ref, back, s, master, lanes,
        ⟨key, master.identity.deployment_domain, master.next_checkpoint_sequence, root, seqs, bump⟩,
        hm, hc, hd, hdata, hdecoded, hl, hr8, hk, rfl, rfl, ⟨addr, ha⟩, hbytes,
        ⟨nextSeq, hnextEq, hMasterImg⟩, ?_⟩
      finishPair h hw
    · takeCall h checked hcheck
      rcases checked with len | err
      case Err => cases Result.ok_injective h
      takeCall h w hw
      refine ⟨m, c, len, bytes, image, ref, back, s, master, lanes,
        ⟨key, master.identity.deployment_domain, master.next_checkpoint_sequence, root, seqs, bump⟩,
        hm, hc, hd, hdata, hdecoded, hl, hr8, hk, rfl, rfl, ⟨addr, ha⟩, hbytes,
        ⟨nextSeq, hnextEq, hMasterImg⟩, ?_⟩
      finishPair h hw

/-- Preparation-free checkpoint root builder retaining all exact per-call deterministic equations
pinning `ck`, `bytes`, and `image` uniquely to the executed `AS2C` instruction. -/
theorem prepFree_checkpoint_root_exact {p : PK} {a : Slice AI} {ix : Slice U8}
    {vs : List NativeVaultSpec24} {nv : NativeVaultSpec24}
    {enc : Digest24 → Array U8 40#usize} {cb : PoolCellBytes24} {rb : PoolRefBytes24}
    {cl : PoolCellLamports24} {pre post : State}
    (st : ForestSnapshot24)
    (proc : processor.process_instruction p a ix = .ok (.Ok ()))
    (magic : classifyPoolMagic ix = .as2c)
    (ma : AccountsMatchState24 cb cl pre a) (row : PoolBorrowCarried24 cb rb) :
    ∃ rent m c master lanes ck len bytes image,
      solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok rent) ∧
      Slice.index_usize a 0#usize = .ok m ∧ Slice.index_usize a 9#usize = .ok c ∧
      aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_master_v1 (bytesAt pre m.key) =
        .ok (.Ok master) ∧
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice AI) a
        { start := 1#usize, «end» := 9#usize } = .ok lanes ∧
      read_checkpoint_lanes_w24 p m.key master lanes = .ok (.Ok (ck.global_root, ck.lane_sequences)) ∧
      AspisV2Pool.solana_pubkey.Pubkey.to_bytes m.key = .ok ck.master ∧
      ck.deployment_domain = master.identity.deployment_domain ∧
      ck.sequence = master.next_checkpoint_sequence ∧
      (∃ addr, pair_forest.pool_v1_pair_forest_checkpoint_address p m.key
        master.next_checkpoint_sequence = .ok (addr, ck.bump)) ∧
      encode_checkpoint_24 ck = .ok bytes ∧
      (∃ nextSeq, U64.checked_add master.next_checkpoint_sequence 1#u64 = some nextSeq ∧
        aspis_statement.pool_v1.pair_forest_accounts.encode_pool_v1_pair_forest_master_v1
          { master with
            has_checkpoint := true,
            next_checkpoint_sequence := nextSeq,
            last_checkpoint_lane_sequences := ck.lane_sequences } = .ok (.Ok image)) ∧
      write_checkpoint_accounts_24 c m len bytes image = .ok (.Ok ()) ∧
      (TracksLanes lanes pre st → PairForestCheckpoint24.decode (Array.to_slice bytes) = .ok (.Ok ck) →
        Publication st master.next_checkpoint_sequence (Array.to_slice bytes)) ∧
      ∀ created mid, AtomPoolOwnerWriteRow24 p pre created →
        WriteAt created mid c 0#usize 200#usize (Array.to_slice bytes) →
        WriteAt mid post m 0#usize 384#usize (Array.to_slice image) →
        Nonempty (PrepFreeRootWitness24 p m.key vs nv enc cb rb cl rent pre post
          (.as2c master.next_checkpoint_sequence)) := by
  obtain ⟨_, length, run⟩ := process_instruction_complete_dispatch _ _ _ proc
  have dispatch := dispatch_pool_instruction_v1_exact _ _ _ length run
  rw [magic] at dispatch
  obtain ⟨rent, ⟨⟩, hRent, h⟩ := dispatch
  obtain ⟨m, c, len, bytes, img, ref, back, s, master, lanes, ck,
    hm, hc, borrow, deref, decode, range, read, hkey, hdom, seq, hpda, encode, hmasterImg, write⟩ :=
    checkpoint_calls_exact h
  rw [borrowed_bytes ma row hm borrow deref] at decode
  refine ⟨rent, m, c, master, lanes, ck, len, bytes, img,
    hRent, hm, hc, decode, range, read, hkey, hdom, seq, hpda, encode, hmasterImg, write, ?_, ?_⟩
  · intro inv round
    have sub : AccountsMatchState24 cb cl pre lanes := by
      simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice.index] at range
      split at range
      · rw [← Result.ok_injective range]
        intro i hi
        simp only [Slice.from_val, List.slice, List.getElem_take, List.getElem_drop]
        apply ma
      · simp at range
    obtain ⟨roots, eq, links⟩ := all_lanes sub row inv read
    exact ⟨roots, ck, round, seq, eq, links⟩
  · intro created mid cpi first second
    obtain ⟨f, g, _⟩ := write_checkpoint_accounts_24_unfold_and_preserve (program_id := p) _ _ _ _ _ write
    exact ⟨.as2c _ a ix proc magic created cpi c m len bytes img write ⟨mid, first f, second g⟩⟩

/-- Exact deterministic verifier-CPI return-data call inside `process_pair_forest_terminal_w24`
(`d9243c1d` lines 38862–38928). Because every sub-step is a deterministic Lean function of
`(a, reqBytes, layout)`, `retBytes` is uniquely determined. -/
def TerminalVerifierCpiReturn24 (a : Slice AI) (reqBytes : Slice U8)
    (layout : SpendLayout24) (retBytes : Slice U8) : Prop :=
  ∃ (ai ai1 ai2 ai6 ai7 ai8 ai9 ai10 : AI)
    (am am1 am2 am3 am4 am5 am6 : solana_instruction.account_meta.AccountMeta)
    (v : alloc.vec.Vec U8)
    (c0 c1 c2 c3 c4 c5 c6 c7 : AI × (AI → Unit))
    (ret_prog : PK) (ret_vec : alloc.vec.Vec U8),
    Slice.index_usize a 0#usize = .ok ai ∧
    Slice.index_usize a 1#usize = .ok ai1 ∧
    Slice.index_usize a 2#usize = .ok ai2 ∧
    Slice.index_usize a layout.registry_start = .ok ai6 ∧
    Slice.index_usize a (Usize.wrapping_add layout.registry_start 1#usize) = .ok ai7 ∧
    Slice.index_usize a layout.verifier_index = .ok ai8 ∧
    Slice.index_usize a layout.proof_index = .ok ai9 ∧
    Slice.index_usize a layout.vcheck_index = .ok ai10 ∧
    solana_instruction.account_meta.AccountMeta.new_readonly ai9.key false = .ok am ∧
    solana_instruction.account_meta.AccountMeta.new_readonly ai.key false = .ok am1 ∧
    solana_instruction.account_meta.AccountMeta.new_readonly ai1.key false = .ok am2 ∧
    solana_instruction.account_meta.AccountMeta.new_readonly ai2.key false = .ok am3 ∧
    solana_instruction.account_meta.AccountMeta.new_readonly ai6.key false = .ok am4 ∧
    solana_instruction.account_meta.AccountMeta.new_readonly ai7.key false = .ok am5 ∧
    solana_instruction.account_meta.AccountMeta.new_readonly ai10.key false = .ok am6 ∧
    alloc.slice.Slice.to_vec core.clone.CloneU8 reqBytes = .ok v ∧
    solana_account_info.AccountInfo.Insts.CoreCloneClone.clone ai9 = .ok c0 ∧
    solana_account_info.AccountInfo.Insts.CoreCloneClone.clone ai = .ok c1 ∧
    solana_account_info.AccountInfo.Insts.CoreCloneClone.clone ai1 = .ok c2 ∧
    solana_account_info.AccountInfo.Insts.CoreCloneClone.clone ai2 = .ok c3 ∧
    solana_account_info.AccountInfo.Insts.CoreCloneClone.clone ai6 = .ok c4 ∧
    solana_account_info.AccountInfo.Insts.CoreCloneClone.clone ai7 = .ok c5 ∧
    solana_account_info.AccountInfo.Insts.CoreCloneClone.clone ai10 = .ok c6 ∧
    solana_account_info.AccountInfo.Insts.CoreCloneClone.clone ai8 = .ok c7 ∧
    account_write.invoke_for_return_data_v1
      { program_id := ai8.key,
        accounts := alloc.slice.Slice.into_vec
          (Array.to_slice (Array.make 7#usize [am, am1, am2, am3, am4, am5, am6])),
        data := v }
      (Array.to_slice (Array.make 8#usize [c0.1, c1.1, c2.1, c3.1, c4.1, c5.1, c6.1, c7.1])) =
      .ok (.Ok (some (ret_prog, ret_vec))) ∧
    alloc.vec.Vec.deref ret_vec = retBytes

theorem terminalVerifierCpiReturn24_unique {a : Slice AI} {reqBytes : Slice U8}
    {layout : SpendLayout24} {r1 r2 : Slice U8}
    (h1 : TerminalVerifierCpiReturn24 a reqBytes layout r1)
    (h2 : TerminalVerifierCpiReturn24 a reqBytes layout r2) : r1 = r2 := by
  obtain ⟨ai, ai1, ai2, ai6, ai7, ai8, ai9, ai10,
    am, am1, am2, am3, am4, am5, am6, v, c0, c1, c2, c3, c4, c5, c6, c7, rp, rv,
    h0, h1a, h2a, h6, h7, h8, h9, h10, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hv,
    hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hinv, hderef⟩ := h1
  obtain ⟨ai', ai1', ai2', ai6', ai7', ai8', ai9', ai10',
    am', am1', am2', am3', am4', am5', am6', v', c0', c1', c2', c3', c4', c5', c6', c7', rp', rv',
    h0', h1a', h2a', h6', h7', h8', h9', h10', hm0', hm1', hm2', hm3', hm4', hm5', hm6', hv',
    hc0', hc1', hc2', hc3', hc4', hc5', hc6', hc7', hinv', hderef'⟩ := h2
  cases Result.ok_injective (h0.symm.trans h0')
  cases Result.ok_injective (h1a.symm.trans h1a')
  cases Result.ok_injective (h2a.symm.trans h2a')
  cases Result.ok_injective (h6.symm.trans h6')
  cases Result.ok_injective (h7.symm.trans h7')
  cases Result.ok_injective (h8.symm.trans h8')
  cases Result.ok_injective (h9.symm.trans h9')
  cases Result.ok_injective (h10.symm.trans h10')
  cases Result.ok_injective (hm0.symm.trans hm0')
  cases Result.ok_injective (hm1.symm.trans hm1')
  cases Result.ok_injective (hm2.symm.trans hm2')
  cases Result.ok_injective (hm3.symm.trans hm3')
  cases Result.ok_injective (hm4.symm.trans hm4')
  cases Result.ok_injective (hm5.symm.trans hm5')
  cases Result.ok_injective (hm6.symm.trans hm6')
  cases Result.ok_injective (hv.symm.trans hv')
  cases Result.ok_injective (hc0.symm.trans hc0')
  cases Result.ok_injective (hc1.symm.trans hc1')
  cases Result.ok_injective (hc2.symm.trans hc2')
  cases Result.ok_injective (hc3.symm.trans hc3')
  cases Result.ok_injective (hc4.symm.trans hc4')
  cases Result.ok_injective (hc5.symm.trans hc5')
  cases Result.ok_injective (hc6.symm.trans hc6')
  cases Result.ok_injective (hc7.symm.trans hc7')
  have hRes := Option.some.inj (core.result.Result.Ok.inj (Result.ok_injective (hinv.symm.trans hinv')))
  cases (Prod.mk.inj hRes).2
  exact hderef.symm.trans hderef'

/-- Exact deterministic unfolding of `process_pair_forest_terminal_w24` (`d9243c1d` line 38732),
retaining every intermediate call equation pinning `n`, `reqBytes`, `req`, `layout`, `w`, `f`,
`retBytes`, `laneBytes`, `root`, and `idx` uniquely to `(p, a, ix, rent)`. -/
theorem terminal_calls_exact {p : PK} {a : Slice AI} {ix : Slice U8} {slot : U64}
    {rent : solana_rent.Rent}
    (h : process_pair_forest_terminal_w24 rt p a ix slot rent () = .ok (.Ok (), ())) :
    ∃ n reqBytes hintsSlice b0 b1 b2 b3 req master lane native withdrawal feeAmt hasFee layout
      masterAI marker payer sys wd fee nf nfBytes len ret laneBytes root idx,
      TERMINAL_REQUEST_24_BYTES = .ok n ∧
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
        ix { «end» := n } = .ok reqBytes ∧
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
        ix { start := n } = .ok hintsSlice ∧
      Slice.index_usize hintsSlice 0#usize = .ok b0 ∧
      Slice.index_usize hintsSlice 1#usize = .ok b1 ∧
      Slice.index_usize hintsSlice 2#usize = .ok b2 ∧
      Slice.index_usize hintsSlice 3#usize = .ok b3 ∧
      PairForestTerminalRequest24.decode reqBytes = .ok (.Ok req) ∧
      decode_and_validate_inputs_w24 p a req = .ok (.Ok (master, lane)) ∧
      is_withdrawal_24 req.payment = .ok withdrawal ∧
      PaymentPublic24.fee_amount req.payment = .ok feeAmt ∧
      validate_terminal_fee_and_hints_w24 withdrawal feeAmt b2 b3 = .ok (.Ok hasFee) ∧
      vault.is_native_sol_identity_v1 master.identity = .ok native ∧
      plan_spend_layout_w24 p a lane withdrawal hasFee native b0 b1 = .ok (.Ok layout) ∧
      Slice.index_usize a 0#usize = .ok masterAI ∧
      Slice.index_usize a layout.marker_index = .ok marker ∧
      Slice.index_usize a layout.payer_index = .ok payer ∧
      Slice.index_usize a layout.system_index = .ok sys ∧
      plan_custody_transfers_w24 p a masterAI master req layout.token_start
        { vault_authority := b2, vault_token_account := b3 } native rent = .ok (.Ok (wd, fee)) ∧
      PaymentPublic24.nullifier req.payment = .ok nf ∧
      aspis_statement.poseidon24.encode_digest24_canonical nf = .ok nfBytes ∧
      prepare_marker_account_24 rt () p masterAI master.identity.asset_mint master.bump
        nfBytes payer marker sys rent = .ok (.Ok len, ()) ∧
      TerminalVerifierCpiReturn24 a reqBytes layout ret ∧
      verify_return_data_w24 req masterAI.key lane ret = .ok (.Ok (laneBytes, root, idx)) ∧
      settle_custody_w24 a masterAI layout.token_start withdrawal wd fee = .ok (.Ok ()) ∧
      write_terminal_state_w24 a lane.tree.root laneBytes root idx layout.page nfBytes
        layout.marker_index len = .ok (.Ok ()) := by
  unfold process_pair_forest_terminal_w24 at h
  takeCall h n hn
  takeCall h total ht
  try dsimp only at h
  split at h
  · cases Result.ok_injective h
  takeCall h bytes hb
  takeCall h hints hh
  takeCall h b0 hb0
  takeCall h b1 hb1
  takeCall h b2 hb2
  takeCall h b3 hb3
  takeCall h decoded hd
  takeTry h req hreq
  have hdecode : decoded = .Ok req := by
    cases decoded with
    | Ok =>
      unfold core.result.Result.map_err at hreq
      cases core.result.Result.Ok.inj (Result.ok_injective hreq)
      rfl
    | Err =>
      unfold core.result.Result.map_err at hreq
      rw [result_bind_eq_ok_iff] at hreq
      obtain ⟨_, _, he⟩ := hreq
      cases Result.ok_injective he
  takeTry h inputs hi
  obtain ⟨master, lane⟩ := inputs
  takeCall h withdrawal hw
  takeCall h amount hamt
  takeTry h hasFee hf
  takeCall h native hnat
  takeTry h layout hl
  takeCall h m hm
  takeCall h ck hck
  takeCall h l hla
  takeCall h marker hmarker
  takeCall h payer hp
  takeCall h sys hs
  takeCall h registry hr
  takeCall h j hj
  takeCall h r2 hr2
  takeCall h verifier hver
  takeCall h proof hproof
  takeCall h vcheck hvc
  takeCall h sysvar hsv
  takeTry h check hcheck
  takeCall h delivery hdel
  takeTry h carrier hcar
  takeTry h plans hplan
  obtain ⟨wd, fee⟩ := plans
  takeCall h nf hnf
  takeCall h nfBytes hnb
  takeTryPair h len hprep
  takeCall h stop hstop
  takeCall h registrySlice hrsl
  takeTry h valid hvalid
  takeCall h arg0 harg0
  takeCall h arg1 harg1
  takeCall h arg2 harg2
  takeCall h arg3 harg3
  takeCall h arg4 harg4
  takeCall h arg5 harg5
  takeCall h arg6 harg6
  takeCall h arg7 harg7
  takeCall h arg8 harg8
  takeCall h arg9 harg9
  takeCall h arg10 harg10
  takeCall h arg11 harg11
  takeCall h arg12 harg12
  takeCall h arg13 harg13
  takeCall h arg14 harg14
  takeCall h arg15 harg15
  takeCall h arg16 harg16
  takeCall h arg17 harg17
  takeTry h result hresult
  takeTry h response hresponse
  obtain ⟨prog, retVec⟩ := response
  takeCall h wrong hwrong
  split at h
  · rejectPair h
  takeTry h afterState hafter
  obtain ⟨laneBytes, root, idx⟩ := afterState
  takeTry h paid hpaid
  cases paid
  takeTry h written hwrite
  cases written
  have hRetOpt : result = some (prog, retVec) := by
    cases result with
    | none => simp [core.option.Option.ok_or] at hresponse
    | some pr =>
      simp only [core.option.Option.ok_or] at hresponse
      cases core.result.Result.Ok.inj (Result.ok_injective hresponse)
      rfl
  subst hRetOpt
  have hJ : j = Usize.wrapping_add layout.registry_start 1#usize := by
    rw [result_lift_eq_ok] at hj; exact (Result.ok_injective hj).symm
  subst hJ
  have hArg7 : arg7 = Array.to_slice (Array.make 7#usize [arg0, arg1, arg2, arg3, arg4, arg5, arg6]) := by
    rw [result_lift_eq_ok] at harg7; exact (Result.ok_injective harg7).symm
  subst hArg7
  have hArg17 : arg17 = Array.to_slice (Array.make 8#usize [arg9.1, arg10.1, arg11.1, arg12.1, arg13.1, arg14.1, arg15.1, arg16.1]) := by
    rw [result_lift_eq_ok] at harg17; exact (Result.ok_injective harg17).symm
  subst hArg17
  have hVerCpi : TerminalVerifierCpiReturn24 a bytes layout (alloc.vec.Vec.deref retVec) :=
    ⟨m, ck, l, registry, r2, verifier, proof, vcheck,
     arg0, arg1, arg2, arg3, arg4, arg5, arg6, arg8,
     arg9, arg10, arg11, arg12, arg13, arg14, arg15, arg16, prog, retVec,
     hm, hck, hla, hr, hr2, hver, hproof, hvc,
     harg0, harg1, harg2, harg3, harg4, harg5, harg6, harg8,
     harg9, harg10, harg11, harg12, harg13, harg14, harg15, harg16, hresult, rfl⟩
  exact ⟨n, bytes, hints, b0, b1, b2, b3, req, master, lane, native, withdrawal, amount, hasFee, layout,
    m, marker, payer, sys, wd, fee, nf, nfBytes, len, alloc.vec.Vec.deref retVec, laneBytes, root, idx,
    hn, hb, hh, hb0, hb1, hb2, hb3, hd.trans (congrArg Result.ok hdecode), hi, hw, hamt, hf,
    hnat, hl, hm, hmarker, hp, hs, hplan, hnf, hnb, hprep, hVerCpi, hafter, hpaid, hwrite⟩

/-- Preparation-free terminal root builder retaining all exact per-call deterministic equations
and accepting a single marker-shape witness (`MarkerShape p marker.key prep`) rather than
quantifying over all `Preparation` values. -/
theorem prepFree_terminal_root_exact {p : PK} {a : Slice AI} {ix : Slice U8}
    {vs : List NativeVaultSpec24} {nv : NativeVaultSpec24}
    {enc : Digest24 → Array U8 40#usize} {cb : PoolCellBytes24} {rb : PoolRefBytes24}
    {cl : PoolCellLamports24} {pre post : State}
    (proc : processor.process_instruction p a ix = .ok (.Ok ()))
    (magic : classifyPoolMagic ix = .asq2) (ma : AccountsMatchState24 cb cl pre a) :
    ∃ rent m n reqBytes hintsSlice b0 b1 b2 b3 req master lane native wd feeAmt hasFee layout w f
      marker nf nfBytes retBytes bytes root i len,
      solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok rent) ∧
      TERMINAL_REQUEST_24_BYTES = .ok n ∧
      Slice.index_usize a 0#usize = .ok m ∧
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
        ix { «end» := n } = .ok reqBytes ∧
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
        ix { start := n } = .ok hintsSlice ∧
      Slice.index_usize hintsSlice 0#usize = .ok b0 ∧
      Slice.index_usize hintsSlice 1#usize = .ok b1 ∧
      Slice.index_usize hintsSlice 2#usize = .ok b2 ∧
      Slice.index_usize hintsSlice 3#usize = .ok b3 ∧
      PairForestTerminalRequest24.decode reqBytes = .ok (.Ok req) ∧
      decode_and_validate_inputs_w24 p a req = .ok (.Ok (master, lane)) ∧
      is_withdrawal_24 req.payment = .ok wd ∧
      PaymentPublic24.fee_amount req.payment = .ok feeAmt ∧
      validate_terminal_fee_and_hints_w24 wd feeAmt b2 b3 = .ok (.Ok hasFee) ∧
      vault.is_native_sol_identity_v1 master.identity = .ok native ∧
      plan_spend_layout_w24 p a lane wd hasFee native b0 b1 = .ok (.Ok layout) ∧
      Slice.index_usize a layout.marker_index = .ok marker ∧
      plan_custody_transfers_w24 p a m master req layout.token_start
        { vault_authority := b2, vault_token_account := b3 } native rent = .ok (.Ok (w, f)) ∧
      PaymentPublic24.nullifier req.payment = .ok nf ∧
      aspis_statement.poseidon24.encode_digest24_canonical nf = .ok nfBytes ∧
      TerminalVerifierCpiReturn24 a reqBytes layout retBytes ∧
      verify_return_data_w24 req m.key lane retBytes = .ok (.Ok (bytes, root, i)) ∧
      settle_custody_w24 a m layout.token_start wd w f = .ok (.Ok ()) ∧
      write_terminal_state_w24 a lane.tree.root bytes root i layout.page nfBytes
        layout.marker_index len = .ok (.Ok ()) ∧
      ∃ (fit : PaymentFits req.payment) (small : req.output_lane.val < 8),
      ∀ prep settled, native = true → enc (digest24OfArray nf) = nfBytes →
      AtomPoolOwnerWriteRow24 p pre prep → MarkerShape p marker.key prep →
      (∀ v, Slice.index_usize a layout.token_start = .ok v → v.key = nv.vaultKey) →
      DebitSteps a layout.token_start wd w f prep settled →
      TerminalWrites a layout.marker_index bytes nfBytes layout.page lane.tree.root root i settled post →
      Nonempty (PrepFreeRootWitness24 p m.key vs nv enc cb rb cl rent pre post
        (.asq2 ⟨req.output_lane.val, small⟩ (poolPayment req.payment fit)
          req.checkpoint_sequence (pay_match fit).2.2)) := by
  obtain ⟨_, length, run⟩ := process_instruction_complete_dispatch _ _ _ proc
  have dispatch := dispatch_pool_instruction_v1_exact _ _ _ length run
  rw [magic] at dispatch
  obtain ⟨clock, rent, ⟨⟩, _, hRent, ht⟩ := dispatch
  obtain ⟨n, reqBytes, hintsSlice, b0, b1, b2, b3, req, master, lane, native, wd, feeAmt, hasFee,
    layout, m, marker, payer, sys, w, f, nf, nfBytes, len, retBytes, bytes, root, i,
    hn, hslice, hhints, hb0, hb1, hb2, hb3, hdec, hinputs, hwd, hfeeAmt, hhasFee,
    hnat, hlayout, hm, hmk, _, _, hplan, hnf, hnb, hcreate, hVerCpi, hver, hsettle, hwrite⟩ :=
    terminal_calls_exact ht
  have fit := payment_of_return hver
  refine ⟨rent, m, n, reqBytes, hintsSlice, b0, b1, b2, b3, req, master, lane, native, wd, feeAmt,
    hasFee, layout, w, f, marker, nf, nfBytes, retBytes, bytes, root, i, len,
    hRent, hn, hm, hslice, hhints, hb0, hb1, hb2, hb3, hdec, hinputs, hwd, hfeeAmt, hhasFee,
    hnat, hlayout, hmk, hplan, hnf, hnb, hVerCpi, hver, hsettle, hwrite,
    fit, output_lane_bound hdec, ?_⟩
  intro prep settled isNative encode cpi shape vaultKey steps writes
  subst native
  have null : (poolPayment req.payment fit).nullifier = digest24OfArray nf := by
    generalize req.payment = pay at fit hnf ⊢
    cases pay <;> unfold PaymentPublic24.nullifier at hnf <;> cases Result.ok_injective hnf <;> rfl
  have how : wd = (match req.payment with | .Withdrawal _ => true | .PrivateTransfer _ => false) := by
    cases e : req.payment <;> rw [e] at hwd <;> exact (Result.ok_injective hwd).symm
  have eff := custody_effect hsettle steps
  rw [how] at hsettle eff
  refine ⟨.asq2 _ _ _ _ a ix proc magic prep settled cpi m rfl master req
    (by generalize req.payment = pay at fit ⊢; cases pay <;> exact ⟨rfl, rfl⟩)
    layout.token_start { vault_authority := b2, vault_token_account := b3 } w f hplan
    (fun v hv => ⟨vaultKey _ hv, indexed_match ma hv⟩) hsettle eff
    payer marker sys len (indexed_match ma hmk) ?_ lane.tree.root bytes root i layout.page
    layout.marker_index hmk ?_ shape ?_⟩
  · rw [null, encode]; exact hcreate
  · rw [null, encode]; exact hwrite
  · rw [null, encode]; exact writes

/-! ## 2. Excluding Vault Accounts from Preparation CPIs via Frozen `AspisV2Pool` Dispatch and Ownership -/

private theorem require_payer_owner_and_system_program_spec
    (hEq : PoolPubkeyEqRow) (system : PK)
    (hSysId : solana_sdk_ids.system_program.id = .ok system)
    {payer sys : AI} {payer_owner : PK}
    (h : processor.require_payer_owner_and_system_program_v1 payer payer_owner sys = .ok (.Ok ())) :
    payer_owner = system ∧ sys.key = system ∧ sys.executable = true ∧ sys.is_writable = false := by
  unfold processor.require_payer_owner_and_system_program_v1 at h
  rcases passGuard h with ⟨_, h⟩ | ⟨_, h⟩; swap; · rejectValue h
  rcases passGuard h with ⟨_, h⟩ | ⟨_, h⟩; swap; · rejectValue h
  rcases passGuard h with ⟨_, h⟩ | ⟨_, h⟩; · rejectValue h
  rw [hSysId, bind_ok] at h
  takeCall h b hb
  rcases passGuard h with ⟨_, h⟩ | ⟨hbF, h⟩; · rejectValue h
  have hPOwn : payer_owner = system :=
    (pubkey_ne_false_iff hEq payer_owner system).mp
      (by
        change solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.ne payer_owner system = ok false
        rw [← (show core.cmp.impls.PartialEqShared.ne solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey payer_owner system =
          solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.ne payer_owner system from rfl), hb]
        exact congrArg Result.ok (Bool.eq_false_iff.mpr hbF))
  takeCall h b1 hb1
  rcases passGuard h with ⟨_, h⟩ | ⟨hb1F, h⟩; · rejectValue h
  have hSKey : sys.key = system :=
    (pubkey_ne_false_iff hEq sys.key system).mp
      (by
        change solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.ne sys.key system = ok false
        rw [← (show core.cmp.impls.PartialEqShared.ne solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey sys.key system =
          solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.ne sys.key system from rfl), hb1]
        exact congrArg Result.ok (Bool.eq_false_iff.mpr hb1F))
  takeCall h nl hnl
  takeCall h b2 hb2
  rcases passGuard h with ⟨_, h⟩ | ⟨_, h⟩; · rejectValue h
  rcases passGuard h with ⟨hExec, h⟩ | ⟨_, h⟩; swap; · rejectValue h
  rcases passGuard h with ⟨_, h⟩ | ⟨_, h⟩; · rejectValue h
  rcases passGuard h with ⟨_, h⟩ | ⟨hNotWr, h⟩; · rejectValue h
  exact ⟨hPOwn, hSKey, hExec, Bool.eq_false_iff.mpr hNotWr⟩

theorem fresh_account_creation_amounts_vault_disjoint
    {p system : PK} {cb : PoolCellBytes24} {cl : PoolCellLamports24} {pre : State}
    (hEq : PoolPubkeyEqRow)
    (hSysId : solana_sdk_ids.system_program.id = .ok system)
    (hNe : p ≠ system)
    {payer account sys : AI} {exact_bytes : Usize} {rent : solana_rent.Rent} {out : U64 × U64}
    (hMatchP : AccountMatchesState24 cb cl pre payer)
    (hMatchA : AccountMatchesState24 cb cl pre account)
    (hFresh : processor.fresh_account_creation_amounts_v1 payer payer.owner account sys exact_bytes rent =
      .ok (.Ok out))
    {vaultKey : PK}
    (hVaultOwn : (pre vaultKey).copied_owner = p)
    (hVaultNeSys : vaultKey ≠ system) :
    payer.key ≠ vaultKey ∧ account.key ≠ vaultKey ∧ sys.key ≠ vaultKey := by
  unfold processor.fresh_account_creation_amounts_v1 at hFresh
  tryValue hFresh u hu
  rw [hSysId, bind_ok] at hFresh
  takeCall hFresh b hb
  rcases passGuard hFresh with ⟨_, hFresh⟩ | ⟨hbF, _⟩
  · rejectValue hFresh
  have ⟨hPOwn, hSKey, _, _⟩ := require_payer_owner_and_system_program_spec hEq system hSysId hu
  have hAOwn : account.owner = system :=
    (pubkey_ne_false_iff hEq account.owner system).mp
      (by rw [hb]; exact congrArg Result.ok (Bool.eq_false_iff.mpr hbF))
  refine ⟨?_, ?_, ?_⟩
  · intro hK
    have : p = system := hVaultOwn.symm.trans (by rw [← hK, ← hMatchP.1]; exact hPOwn)
    exact hNe this
  · intro hK
    have : p = system := hVaultOwn.symm.trans (by rw [← hK, ← hMatchA.1]; exact hAOwn)
    exact hNe this
  · rw [hSKey]; exact hVaultNeSys.symm

/-- **Unfolded `prepare_fresh_deposit_page_24` vault exclusion (frozen PIN-3 `d9243c1d`)**:
either no System CPI is invoked (`ProgramOwnedZeroed`), or every account in the 3-account
CPI slice `[payer, page, sys]` has key strictly distinct from `vaultKey`. -/
theorem prepare_fresh_deposit_page_vault_disjoint
    {p system : PK} {cb : PoolCellBytes24} {cl : PoolCellLamports24} {pre : State}
    (hEq : PoolPubkeyEqRow) (hSysId : solana_sdk_ids.system_program.id = .ok system)
    (hNe : p ≠ system)
    {payer page sys : AI} {laneKey : PK} {pageNum : U64} {bump : U8}
    {prep : processor.FreshPdaPreparationV1} {isNative : Bool} {rent : solana_rent.Rent}
    {out : Option Usize × Option U64}
    (hMatchP : AccountMatchesState24 cb cl pre payer)
    (hMatchPg : AccountMatchesState24 cb cl pre page)
    (hPrep : prepare_fresh_deposit_page_24 rt p payer page sys laneKey pageNum bump prep isNative rent () =
      .ok (.Ok out, ()))
    {vaultKey : PK} (hVaultOwn : (pre vaultKey).copied_owner = p) (hVaultNeSys : vaultKey ≠ system) :
    prep = .ProgramOwnedZeroed ∨
    (prep = .CreateOrAllocateSystemOwned ∧
      payer.key ≠ vaultKey ∧ page.key ≠ vaultKey ∧ sys.key ≠ vaultKey) := by
  unfold prepare_fresh_deposit_page_24 at hPrep
  extractTry hPrep u hu
  takeCall hPrep b hb
  cases prep with
  | ProgramOwnedZeroed => exact Or.inl rfl
  | CreateOrAllocateSystemOwned =>
    have hBTrue : b = true := by
      rw [← Result.ok_injective hb]
      simp
    subst hBTrue
    simp only [↓reduceIte] at hPrep
    takeCall hPrep pnum hpnum
    takeCall hPrep s0 hs0
    takeCall hPrep s1 hs1
    takeCall hPrep s2 hs2
    takeCall hPrep s3 hs3
    cases isNative with
    | true =>
      simp only [↓reduceIte] at hPrep
      takeCall hPrep sz hsz
      extractTryPair hPrep copies hCpi
      unfold processor.create_or_allocate_pda_copy_two_v1 at hCpi
      extractTry hCpi rRent hrRent
      extractTry hCpi amts hFresh
      exact Or.inr ⟨rfl, fresh_account_creation_amounts_vault_disjoint hEq hSysId hNe hMatchP hMatchPg hFresh hVaultOwn hVaultNeSys⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hPrep
      takeCall hPrep sz hsz
      extractTryPair hPrep copy hCpi
      unfold processor.create_or_allocate_pda_copy_v1 at hCpi
      extractTry hCpi rRent hrRent
      extractTry hCpi amts hFresh
      exact Or.inr ⟨rfl, fresh_account_creation_amounts_vault_disjoint hEq hSysId hNe hMatchP hMatchPg hFresh hVaultOwn hVaultNeSys⟩

/-- **Unfolded `prepare_marker_account_24` vault exclusion (frozen PIN-3 `d9243c1d`)**:
either no System CPI is invoked (`PopulateProgramOwnedZeroed`), or every account in the 4-account
CPI slice `[payer, marker, master, sys]` passed to `create_or_allocate_with_seed_copy_with_rent_v1`
has key strictly distinct from `vaultKey` (where `master` is excluded by data length `384 ≠ 0` and
`payer`/`marker`/`sys` by ownership and `system_program::id()`). -/
theorem prepare_marker_vault_disjoint
    {p system : PK} {cb : PoolCellBytes24} {cl : PoolCellLamports24} {pre : State}
    (hEq : PoolPubkeyEqRow) (hSysId : solana_sdk_ids.system_program.id = .ok system)
    (hNe : p ≠ system)
    {m payer marker sys : AI} {mint : Array U8 32#usize} {bump : U8}
    {nf : Array U8 40#usize} {rent : solana_rent.Rent} {len : Option Usize}
    (hMatchP : AccountMatchesState24 cb cl pre payer)
    (hMatchMk : AccountMatchesState24 cb cl pre marker)
    (hMasterLen : (pre m.key).copied_data.val.length = 384)
    (hPrep : prepare_marker_account_24 rt () p m mint bump nf payer marker sys rent =
      .ok (.Ok len, ()))
    {vaultKey : PK}
    (hVaultOwn : (pre vaultKey).copied_owner = p)
    (hVaultEmp : (pre vaultKey).copied_data.val.length = 0)
    (hVaultNeSys : vaultKey ≠ system) :
    len = none ∨
    (payer.key ≠ vaultKey ∧ marker.key ≠ vaultKey ∧ m.key ≠ vaultKey ∧ sys.key ≠ vaultKey) := by
  have hMasterNe : m.key ≠ vaultKey := by
    intro hK; rw [hK] at hMasterLen; omega
  unfold prepare_marker_account_24 at hPrep
  extractTry hPrep pair hpair
  takeCall hPrep b hb
  rcases passGuard hPrep with ⟨_, hPrep⟩ | ⟨_, hPrep⟩; · rejectPair hPrep
  takeCall hPrep b1 hb1
  rcases passGuard hPrep with ⟨_, hPrep⟩ | ⟨_, hPrep⟩; · rejectPair hPrep
  extractTry hPrep mode hmode
  takeCall hPrep b2 hb2
  rcases passGuard hPrep with ⟨_, hPrep⟩ | ⟨_, hPrep⟩
  · takeCall hPrep s hs
    takeCall hPrep s1 hs1
    takeCall hPrep seeds hseeds
    extractTry hPrep str hstr
    takeCall hPrep sz hsz
    extractTryPair hPrep copy hCpi
    unfold processor.create_or_allocate_with_seed_copy_with_rent_v1 at hCpi
    extractTry hCpi amts hFresh
    have ⟨hP, hMk, hSys⟩ :=
      fresh_account_creation_amounts_vault_disjoint hEq hSysId hNe hMatchP hMatchMk hFresh hVaultOwn hVaultNeSys
    exact Or.inr ⟨hP, hMk, hMasterNe, hSys⟩
  · rw [bind_ok] at hPrep
    dsimp only at hPrep
    takeCall hPrep b3 hb3
    rcases passGuard hPrep with ⟨_, hPrep⟩ | ⟨_, hPrep⟩; · rejectPair hPrep
    takeCall hPrep i hi
    takeCall hPrep i1 hi1
    takeCall hPrep b4 hb4
    rcases passGuard hPrep with ⟨_, hPrep⟩ | ⟨_, hPrep⟩
    · exact Or.inl (core.result.Result.Ok.inj (Prod.mk.inj (Result.ok_injective hPrep)).1).symm
    · rejectPair hPrep

/-! ## 3. Guarded `AS2D`-Scoped Unsigned `invoke_copy_two_v1` Readback (`PROPOSED ONLY`) -/

/-- Pairwise-distinct account keys across a CPI `AccountInfo` slice. Ensures that every selected
index `j` is the first and unique matching position for `infos[j].key` in Agave
`translate_accounts_common` (`solana-program-runtime-4.2.1/src/cpi.rs:1020-1021`). -/
def SliceDistinctKeys24 (infos : Slice AI) : Prop :=
  ∀ (p q : Usize) (a b : AI),
    Slice.index_usize infos p = .ok a →
    Slice.index_usize infos q = .ok b →
    p ≠ q → a.key ≠ b.key

/-- Writability guard for account `ai` in CPI instruction `ix`: the caller `AccountInfo` is
writable and `ix.accounts` contains a writable `AccountMeta` for `ai.key`. Ensures Agave sets
`update_caller_account_info = true` and synchronizes `lamports`, `owner`, and `data` back on CPI
exit (`solana-program-runtime-4.2.1/src/cpi.rs:851-865, 1078-1083, 1234-1320`). -/
def InstructionAccountWritable24 (ix : solana_instruction.Instruction) (ai : AI) : Prop :=
  ai.is_writable = true ∧
  ∃ ameta ∈ ix.accounts.val, ameta.pubkey = ai.key ∧ ameta.is_writable = true

/-- `AS2D` `settle_deposit_transfer_24` call-site witness (`programs/aspis-pool/src/pair_forest_w24.rs:3024-3064`,
frozen `AspisV2Pool/Funs.lean` `d9243c1d` lines 41770–41835): scopes an `invoke_copy_two_v1`
occurrence `(ix, infos, i, j)` to either the native (`j = 1`, 3-account) or SPL (`j = 2`, 5-account)
deposit transfer branch of `pair_forest_w24.settle_deposit_transfer_24`. -/
def As2dSettleDepositCallSite24 (program_id : PK) (accounts : Slice AI) (token_start : Usize)
    (transfer_plan : pair_forest_w24.DepositTransferPlan24)
    (ix : solana_instruction.Instruction) (infos : Slice AI) (i j : Usize) : Prop :=
  match transfer_plan with
  | .Native plan =>
    ix = plan.instruction ∧ i = 0#usize ∧ j = 1#usize ∧
    ∃ slice v back,
      nativeRange accounts token_start = .ok slice ∧
      vault.exact_native_deposit_transfer_account_infos_v1 slice = .ok (.Ok v, back) ∧
      infos = Array.to_slice v ∧
      pair_forest_w24.settle_deposit_transfer_24 rt program_id () accounts token_start (.Native plan) =
        .ok (.Ok (), ())
  | .Spl plan =>
    ix = plan.instruction ∧ i = 0#usize ∧ j = 2#usize ∧
    ∃ slice v back,
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice AI) accounts
        { start := token_start, «end» := Usize.wrapping_add token_start 5#usize } = .ok slice ∧
      vault.exact_transfer_account_infos_v1 slice = .ok (.Ok v, back) ∧
      infos = Array.to_slice v ∧
      pair_forest_w24.settle_deposit_transfer_24 rt program_id () accounts token_start (.Spl plan) =
        .ok (.Ok (), ())

/-- **PROPOSED ONLY (NOT ADOPTED)**: guarded single-occurrence unsigned 2-account CPI readback
for `(ix, infos, i, j)` and post-CPI physical state `sPost`, embedding the Agave 4.2.1
pairwise-distinct-keys (`SliceDistinctKeys24`) and writability (`InstructionAccountWritable24`)
guards directly inside the predicate (matching V1 Round 5 Finding 4 and V1's adopted
`UnsignedCopyTwoVaultReadback` at `proofs/end-to-end/E2ERuntimeFaithfulVaultEffect.lean:215-263`).

Source reference:
- Aspis Pool `programs/aspis-pool/src/account_write.rs:113-143` (`invoke_copy_two_v1`).
- Aspis Pool `programs/aspis-pool/src/pair_forest_w24.rs:3024-3064` (`settle_deposit_transfer_24`).
- Frozen `AspisV2Pool/Funs.lean` (`d9243c1d...`) lines 20857 (`exact_three_native_deposit_accounts`),
  21009 (`exact_native_deposit_transfer_account_infos_v1`), 21035 (`exact_five_accounts`),
  21590 (`exact_transfer_account_infos_v1`), and 41770–41835 (`settle_deposit_transfer_24`).
- Agave `solana-program-runtime-4.2.1/src/cpi.rs:851-865, 1020-1021, 1078-1083, 1234-1320`.

Extending V1's `AS8D`-scoped readback row to `AS2D` requires explicit owner adoption and remains
**PROPOSED ONLY** here. No headline theorem uses this row. -/
def UnsignedCopyTwoCallReadbackParam24
    (invFn : solana_instruction.Instruction → Slice AI → Usize → Usize →
      Result (core.result.Result (account_write.AccountCopyV1 × account_write.AccountCopyV1)
        solana_program_error.ProgramError × Unit))
    (ix : solana_instruction.Instruction) (infos : Slice AI) (i j : Usize)
    (sPost : State) : Prop :=
  ∀ (ai : AI) (c1 c2 : account_write.AccountCopyV1),
    Slice.index_usize infos j = .ok ai →
    SliceDistinctKeys24 infos →
    InstructionAccountWritable24 ix ai →
    invFn ix infos i j = .ok (.Ok (c1, c2), ()) →
    c2 = sPost ai.key

/-- **PROPOSED ONLY (NOT ADOPTED)**: `UnsignedCopyTwoCallReadbackParam24` instantiated on
`rt.invoke_copy_two_v1 ()` and scoped explicitly to an `AS2D` `pair_forest_w24.settle_deposit_transfer_24`
call occurrence (`As2dSettleDepositCallSite24`). -/
def UnsignedCopyTwoCallReadbackProposed24
    (program_id : PK) (accounts : Slice AI) (token_start : Usize)
    (transfer_plan : pair_forest_w24.DepositTransferPlan24)
    (ix : solana_instruction.Instruction) (infos : Slice AI) (i j : Usize)
    (sPost : State) : Prop :=
  As2dSettleDepositCallSite24 program_id accounts token_start transfer_plan ix infos i j →
  UnsignedCopyTwoCallReadbackParam24 (rt.invoke_copy_two_v1 ()) ix infos i j sPost

private theorem slice_index_array3_cases {x0 x1 x2 : AI} {p : Usize} {a : AI}
    (h : Slice.index_usize (Array.to_slice (Array.make 3#usize [x0, x1, x2])) p = .ok a) :
    (p.val = 0 ∧ a = x0) ∨ (p.val = 1 ∧ a = x1) ∨ (p.val = 2 ∧ a = x2) := by
  unfold Slice.index_usize at h
  have hLen : (Array.to_slice (Array.make 3#usize [x0, x1, x2])).val.length = 3 := by rfl
  by_cases hlt : p.val < 3
  · have hp012 : p.val = 0 ∨ p.val = 1 ∨ p.val = 2 := by omega
    rcases hp012 with hp | hp | hp
    · left; refine ⟨hp, ?_⟩
      have heq : (Array.to_slice (Array.make 3#usize [x0, x1, x2]))[p]? = some x0 := by
        simp [hp, Array.to_slice, Array.make]
      rw [heq] at h; exact (Result.ok_injective h).symm
    · right; left; refine ⟨hp, ?_⟩
      have heq : (Array.to_slice (Array.make 3#usize [x0, x1, x2]))[p]? = some x1 := by
        simp [hp, Array.to_slice, Array.make]
      rw [heq] at h; exact (Result.ok_injective h).symm
    · right; right; refine ⟨hp, ?_⟩
      have heq : (Array.to_slice (Array.make 3#usize [x0, x1, x2]))[p]? = some x2 := by
        simp [hp, Array.to_slice, Array.make]
      rw [heq] at h; exact (Result.ok_injective h).symm
  · have hnone : (Array.to_slice (Array.make 3#usize [x0, x1, x2]))[p]? = none :=
      List.getElem?_eq_none (by rw [hLen]; omega)
    rw [hnone] at h; simp at h

private theorem slice_index_array5_cases {x0 x1 x2 x3 x4 : AI} {p : Usize} {a : AI}
    (h : Slice.index_usize (Array.to_slice (Array.make 5#usize [x0, x1, x2, x3, x4])) p = .ok a) :
    (p.val = 0 ∧ a = x0) ∨ (p.val = 1 ∧ a = x1) ∨ (p.val = 2 ∧ a = x2) ∨
    (p.val = 3 ∧ a = x3) ∨ (p.val = 4 ∧ a = x4) := by
  unfold Slice.index_usize at h
  have hLen : (Array.to_slice (Array.make 5#usize [x0, x1, x2, x3, x4])).val.length = 5 := by rfl
  by_cases hlt : p.val < 5
  · have hp : p.val = 0 ∨ p.val = 1 ∨ p.val = 2 ∨ p.val = 3 ∨ p.val = 4 := by omega
    rcases hp with hp | hp | hp | hp | hp
    · left; refine ⟨hp, ?_⟩
      have heq : (Array.to_slice (Array.make 5#usize [x0, x1, x2, x3, x4]))[p]? = some x0 := by
        simp [hp, Array.to_slice, Array.make]
      rw [heq] at h; exact (Result.ok_injective h).symm
    · right; left; refine ⟨hp, ?_⟩
      have heq : (Array.to_slice (Array.make 5#usize [x0, x1, x2, x3, x4]))[p]? = some x1 := by
        simp [hp, Array.to_slice, Array.make]
      rw [heq] at h; exact (Result.ok_injective h).symm
    · right; right; left; refine ⟨hp, ?_⟩
      have heq : (Array.to_slice (Array.make 5#usize [x0, x1, x2, x3, x4]))[p]? = some x2 := by
        simp [hp, Array.to_slice, Array.make]
      rw [heq] at h; exact (Result.ok_injective h).symm
    · right; right; right; left; refine ⟨hp, ?_⟩
      have heq : (Array.to_slice (Array.make 5#usize [x0, x1, x2, x3, x4]))[p]? = some x3 := by
        simp [hp, Array.to_slice, Array.make]
      rw [heq] at h; exact (Result.ok_injective h).symm
    · right; right; right; right; refine ⟨hp, ?_⟩
      have heq : (Array.to_slice (Array.make 5#usize [x0, x1, x2, x3, x4]))[p]? = some x4 := by
        simp [hp, Array.to_slice, Array.make]
      rw [heq] at h; exact (Result.ok_injective h).symm
  · have hnone : (Array.to_slice (Array.make 5#usize [x0, x1, x2, x3, x4]))[p]? = none :=
      List.getElem?_eq_none (by rw [hLen]; omega)
    rw [hnone] at h; simp at h

private theorem pubkey_eq_false_ne (hEq : PoolPubkeyEqRow) {x y : PK}
    (h : AspisV2Pool.solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq x y = .ok false) : x ≠ y := by
  intro heq
  have hT := (pubkey_eq_true_iff hEq x y).mpr heq
  have := Result.ok_injective (h.symm.trans hT)
  cases this

private theorem sliceDistinctKeys24_array3 {x0 x1 x2 : AI}
    (h01 : x0.key ≠ x1.key) (h02 : x0.key ≠ x2.key) (h12 : x1.key ≠ x2.key) :
    SliceDistinctKeys24 (Array.to_slice (Array.make 3#usize [x0, x1, x2])) := by
  intro p q a b hp hq hpq
  have hpqVal : p.val ≠ q.val := fun he => hpq (UScalar.eq_of_val_eq he)
  rcases slice_index_array3_cases hp with ⟨hp0, rfl⟩ | ⟨hp1, rfl⟩ | ⟨hp2, rfl⟩
  · rcases slice_index_array3_cases hq with ⟨hq0, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact absurd (hp0.trans hq0.symm) hpqVal
    · exact h01
    · exact h02
  · rcases slice_index_array3_cases hq with ⟨_, rfl⟩ | ⟨hq1, rfl⟩ | ⟨_, rfl⟩
    · exact h01.symm
    · exact absurd (hp1.trans hq1.symm) hpqVal
    · exact h12
  · rcases slice_index_array3_cases hq with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨hq2, rfl⟩
    · exact h02.symm
    · exact h12.symm
    · exact absurd (hp2.trans hq2.symm) hpqVal

private theorem sliceDistinctKeys24_array5 {x0 x1 x2 x3 x4 : AI}
    (h01 : x0.key ≠ x1.key) (h02 : x0.key ≠ x2.key) (h03 : x0.key ≠ x3.key) (h04 : x0.key ≠ x4.key)
    (h12 : x1.key ≠ x2.key) (h13 : x1.key ≠ x3.key) (h14 : x1.key ≠ x4.key)
    (h23 : x2.key ≠ x3.key) (h24 : x2.key ≠ x4.key) (h34 : x3.key ≠ x4.key) :
    SliceDistinctKeys24 (Array.to_slice (Array.make 5#usize [x0, x1, x2, x3, x4])) := by
  intro p q a b hp hq hpq
  have hpqVal : p.val ≠ q.val := fun he => hpq (UScalar.eq_of_val_eq he)
  rcases slice_index_array5_cases hp with ⟨hp0, rfl⟩ | ⟨hp1, rfl⟩ | ⟨hp2, rfl⟩ | ⟨hp3, rfl⟩ | ⟨hp4, rfl⟩
  · rcases slice_index_array5_cases hq with ⟨hq0, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact absurd (hp0.trans hq0.symm) hpqVal
    · exact h01
    · exact h02
    · exact h03
    · exact h04
  · rcases slice_index_array5_cases hq with ⟨_, rfl⟩ | ⟨hq1, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact h01.symm
    · exact absurd (hp1.trans hq1.symm) hpqVal
    · exact h12
    · exact h13
    · exact h14
  · rcases slice_index_array5_cases hq with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨hq2, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact h02.symm
    · exact h12.symm
    · exact absurd (hp2.trans hq2.symm) hpqVal
    · exact h23
    · exact h24
  · rcases slice_index_array5_cases hq with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨hq3, rfl⟩ | ⟨_, rfl⟩
    · exact h03.symm
    · exact h13.symm
    · exact h23.symm
    · exact absurd (hp3.trans hq3.symm) hpqVal
    · exact h34
  · rcases slice_index_array5_cases hq with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨hq4, rfl⟩
    · exact h04.symm
    · exact h14.symm
    · exact h24.symm
    · exact h34.symm
    · exact absurd (hp4.trans hq4.symm) hpqVal

/-- Frozen `d9243c1d` `vault.exact_native_deposit_transfer_account_infos_v1` (line 21009, calling
`exact_three_native_deposit_accounts` line 20857) enforces pairwise-distinct keys on its returned
3-account slice under V1-adopted `PoolPubkeyEqRow` and `PoolAccountInfoCloneRow24`. -/
theorem exact_native_deposit_transfer_distinct_keys
    (hEq : PoolPubkeyEqRow) (clones : PoolAccountInfoCloneRow24)
    {slice : Slice AI} {v : Array AI 3#usize}
    {back : core.result.Result (Array AI 3#usize) solana_program_error.ProgramError → Unit}
    (hExact : vault.exact_native_deposit_transfer_account_infos_v1 slice = .ok (.Ok v, back)) :
    SliceDistinctKeys24 (Array.to_slice v) := by
  unfold vault.exact_native_deposit_transfer_account_infos_v1 at hExact
  takeCall hExact r3 hr3
  obtain ⟨t3, b3⟩ := r3
  cases t3 with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective hExact)).1
  | Ok three =>
    dsimp only [Aeneas.Std.uncurry] at hExact
    takeCall hExact a0 ha0; takeCall hExact c0 hc0
    takeCall hExact a1 ha1; takeCall hExact c1 hc1
    takeCall hExact a2 ha2; takeCall hExact c2 hc2
    have hvEq : v = Array.make 3#usize [c0.1, c1.1, c2.1] :=
      (core.result.Result.Ok.inj (Prod.mk.inj (Result.ok_injective hExact)).1).symm
    subst hvEq
    rw [clones a0 c0.1 c0.2 hc0, clones a1 c1.1 c1.2 hc1, clones a2 c2.1 c2.2 hc2]
    unfold vault.exact_three_native_deposit_accounts at hr3
    dsimp only at hr3
    split at hr3
    · split at hr3 <;> cases (Prod.mk.inj (Result.ok_injective hr3)).1
    takeCall hr3 x0 hx0; takeCall hr3 x1 hx1; takeCall hr3 x2 hx2
    cases Result.ok_injective (ha0.symm.trans hx0)
    cases Result.ok_injective (ha1.symm.trans hx1)
    cases Result.ok_injective (ha2.symm.trans hx2)
    takeCall hr3 b01 hb01
    split at hr3
    · takeCall hr3 pe hpe; cases (Prod.mk.inj (Result.ok_injective hr3)).1
    rename_i hf01
    takeCall hr3 b02 hb02
    split at hr3
    · takeCall hr3 pe hpe; cases (Prod.mk.inj (Result.ok_injective hr3)).1
    rename_i hf02
    takeCall hr3 b12 hb12
    split at hr3
    · takeCall hr3 pe hpe; cases (Prod.mk.inj (Result.ok_injective hr3)).1
    rename_i hf12
    have h01 : a0.key ≠ a1.key := pubkey_eq_false_ne hEq (Bool.eq_false_iff.mpr hf01 ▸ hb01)
    have h02 : a0.key ≠ a2.key := pubkey_eq_false_ne hEq (Bool.eq_false_iff.mpr hf02 ▸ hb02)
    have h12 : a1.key ≠ a2.key := pubkey_eq_false_ne hEq (Bool.eq_false_iff.mpr hf12 ▸ hb12)
    exact sliceDistinctKeys24_array3 h01 h02 h12

private theorem if_bool_cases {α : Type} {b : Bool} {t e r : α}
    (h : (if b then t else e) = r) :
    (b = true ∧ t = r) ∨ (b = false ∧ e = r) := by
  cases b
  · exact Or.inr ⟨rfl, h⟩
  · exact Or.inl ⟨rfl, h⟩

/-- Frozen `d9243c1d` `vault.exact_transfer_account_infos_v1` (line 21590, calling
`exact_five_accounts` line 21035) enforces pairwise-distinct keys on its returned 5-account
slice under V1-adopted `PoolPubkeyEqRow` and `PoolAccountInfoCloneRow24`. -/
theorem exact_transfer_account_infos_distinct_keys
    (hEq : PoolPubkeyEqRow) (clones : PoolAccountInfoCloneRow24)
    {slice : Slice AI} {infos : Array AI 5#usize}
    {back : core.result.Result (Array AI 5#usize) solana_program_error.ProgramError → Unit}
    (hExact : vault.exact_transfer_account_infos_v1 slice = .ok (.Ok infos, back)) :
    SliceDistinctKeys24 (Array.to_slice infos) := by
  unfold vault.exact_transfer_account_infos_v1 at hExact
  takeCall hExact r5 hr5
  obtain ⟨t5, b5⟩ := r5
  cases t5 with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective hExact)).1
  | Ok five =>
    dsimp only [Aeneas.Std.uncurry] at hExact
    takeCall hExact a0 ha0; takeCall hExact c0 hc0
    takeCall hExact a1 ha1; takeCall hExact c1 hc1
    takeCall hExact a2 ha2; takeCall hExact c2 hc2
    takeCall hExact a3 ha3; takeCall hExact c3 hc3
    takeCall hExact a4 ha4; takeCall hExact c4 hc4
    have hvEq : infos = Array.make 5#usize [c0.1, c1.1, c2.1, c3.1, c4.1] :=
      (core.result.Result.Ok.inj (Prod.mk.inj (Result.ok_injective hExact)).1).symm
    subst hvEq
    rw [clones a0 c0.1 c0.2 hc0, clones a1 c1.1 c1.2 hc1, clones a2 c2.1 c2.2 hc2,
        clones a3 c3.1 c3.2 hc3, clones a4 c4.1 c4.2 hc4]
    unfold vault.exact_five_accounts at hr5
    dsimp only at hr5
    rcases if_bool_cases hr5 with ⟨_, hr5⟩ | ⟨_, hr5⟩
    · split at hr5 <;> cases (Prod.mk.inj (Result.ok_injective hr5)).1
    takeCall hr5 x0 hx0; takeCall hr5 x1 hx1; takeCall hr5 x2 hx2
    takeCall hr5 x3 hx3; takeCall hr5 x4 hx4
    cases Result.ok_injective (ha1.symm.trans hx0)
    cases Result.ok_injective (ha0.symm.trans hx1)
    cases Result.ok_injective (ha3.symm.trans hx2)
    cases Result.ok_injective (ha2.symm.trans hx3)
    cases Result.ok_injective (ha4.symm.trans hx4)
    takeCall hr5 b01 hb01
    rcases if_bool_cases hr5 with ⟨_, hr5⟩ | ⟨hf01, hr5⟩
    · takeCall hr5 pe hpe; cases (Prod.mk.inj (Result.ok_injective hr5)).1
    takeCall hr5 b02 hb02
    rcases if_bool_cases hr5 with ⟨_, hr5⟩ | ⟨hf02, hr5⟩
    · takeCall hr5 pe hpe; cases (Prod.mk.inj (Result.ok_injective hr5)).1
    takeCall hr5 b03 hb03
    rcases if_bool_cases hr5 with ⟨_, hr5⟩ | ⟨hf03, hr5⟩
    · takeCall hr5 pe hpe; cases (Prod.mk.inj (Result.ok_injective hr5)).1
    takeCall hr5 b04 hb04
    rcases if_bool_cases hr5 with ⟨_, hr5⟩ | ⟨hf04, hr5⟩
    · takeCall hr5 pe hpe; cases (Prod.mk.inj (Result.ok_injective hr5)).1
    takeCall hr5 b12 hb12
    rcases if_bool_cases hr5 with ⟨_, hr5⟩ | ⟨hf12, hr5⟩
    · takeCall hr5 pe hpe; cases (Prod.mk.inj (Result.ok_injective hr5)).1
    takeCall hr5 b13 hb13
    rcases if_bool_cases hr5 with ⟨_, hr5⟩ | ⟨hf13, hr5⟩
    · takeCall hr5 pe hpe; cases (Prod.mk.inj (Result.ok_injective hr5)).1
    takeCall hr5 b14 hb14
    rcases if_bool_cases hr5 with ⟨_, hr5⟩ | ⟨hf14, hr5⟩
    · takeCall hr5 pe hpe; cases (Prod.mk.inj (Result.ok_injective hr5)).1
    takeCall hr5 b23 hb23
    rcases if_bool_cases hr5 with ⟨_, hr5⟩ | ⟨hf23, hr5⟩
    · takeCall hr5 pe hpe; cases (Prod.mk.inj (Result.ok_injective hr5)).1
    takeCall hr5 b24 hb24
    rcases if_bool_cases hr5 with ⟨_, hr5⟩ | ⟨hf24, hr5⟩
    · takeCall hr5 pe hpe; cases (Prod.mk.inj (Result.ok_injective hr5)).1
    takeCall hr5 b34 hb34
    rcases if_bool_cases hr5 with ⟨_, hr5⟩ | ⟨hf34, hr5⟩
    · takeCall hr5 pe hpe; cases (Prod.mk.inj (Result.ok_injective hr5)).1
    -- Note permutation: x0 = a1, x1 = a0, x2 = a3, x3 = a2, x4 = a4.
    have h10 : a1.key ≠ a0.key := pubkey_eq_false_ne hEq (hf01 ▸ hb01)
    have h13 : a1.key ≠ a3.key := pubkey_eq_false_ne hEq (hf02 ▸ hb02)
    have h12 : a1.key ≠ a2.key := pubkey_eq_false_ne hEq (hf03 ▸ hb03)
    have h14 : a1.key ≠ a4.key := pubkey_eq_false_ne hEq (hf04 ▸ hb04)
    have h03 : a0.key ≠ a3.key := pubkey_eq_false_ne hEq (hf12 ▸ hb12)
    have h02 : a0.key ≠ a2.key := pubkey_eq_false_ne hEq (hf13 ▸ hb13)
    have h04 : a0.key ≠ a4.key := pubkey_eq_false_ne hEq (hf14 ▸ hb14)
    have h32 : a3.key ≠ a2.key := pubkey_eq_false_ne hEq (hf23 ▸ hb23)
    have h34 : a3.key ≠ a4.key := pubkey_eq_false_ne hEq (hf24 ▸ hb24)
    have h24 : a2.key ≠ a4.key := pubkey_eq_false_ne hEq (hf34 ▸ hb34)
    exact sliceDistinctKeys24_array5 h10.symm h02 h03 h04 h12 h13 h14 h32.symm h24 h34

/-- Helper: any 1-element slice trivially has pairwise-distinct keys. -/
private theorem sliceDistinctKeys24_singleton (ai : AI) :
    SliceDistinctKeys24 (Array.to_slice (Array.make 1#usize [ai])) := by
  intro p q a b hp hq hpq
  unfold Slice.index_usize at hp hq
  have hLen : (Array.to_slice (Array.make 1#usize [ai])).val.length = 1 := rfl
  have hp0 : p.val = 0 := by
    by_contra hne
    have hnone : (Array.to_slice (Array.make 1#usize [ai]))[p]? = none :=
      List.getElem?_eq_none (by rw [hLen]; omega)
    rw [hnone] at hp; simp at hp
  have hq0 : q.val = 0 := by
    by_contra hne
    have hnone : (Array.to_slice (Array.make 1#usize [ai]))[q]? = none :=
      List.getElem?_eq_none (by rw [hLen]; omega)
    rw [hnone] at hq; simp at hq
  exact absurd (UScalar.eq_of_val_eq (hp0.trans hq0.symm)) hpq

/-- Single-occurrence satisfiability witness for guarded `UnsignedCopyTwoCallReadbackParam24`,
together with an explicit non-vacuity witness showing both embedded guards hold. -/
theorem unsignedCopyTwoCallReadbackParam24_sat_single
    (ix : solana_instruction.Instruction) (ai : AI) (sPost : State) :
    let aiW : AI := { ai with is_writable := true }
    let infos : Slice AI := Array.to_slice (Array.make 1#usize [aiW])
    let ameta : solana_instruction.account_meta.AccountMeta :=
      { pubkey := aiW.key, is_signer := false, is_writable := true }
    let ixW : solana_instruction.Instruction :=
      { ix with accounts := alloc.slice.Slice.into_vec (Array.to_slice (Array.make 1#usize [ameta])) }
    SliceDistinctKeys24 infos ∧
    InstructionAccountWritable24 ixW aiW ∧
    ∃ invFn, UnsignedCopyTwoCallReadbackParam24 invFn ixW infos 0#usize 0#usize sPost := by
  intro aiW infos ameta ixW
  refine ⟨sliceDistinctKeys24_singleton aiW,
    ⟨rfl, ⟨ameta, by simp [ixW, alloc.slice.Slice.into_vec, alloc.vec.Vec.val, Array.to_slice, Array.make, Slice.from_val], rfl, rfl⟩⟩, ?_⟩
  refine ⟨fun _ ins _ idx =>
    Std.bind (Slice.index_usize ins idx) (fun a =>
      ok (core.result.Result.Ok (sPost a.key, sPost a.key), ())), ?_⟩
  intro a c1 c2 hIdx _ _ hInv
  dsimp only at hInv
  rw [hIdx, bind_ok] at hInv
  exact (Prod.mk.inj (core.result.Result.Ok.inj (Prod.mk.inj (Result.ok_injective hInv)).1)).2.symm

/-- **Two-deposit instruction-sensitive satisfiability witness** (non-vacuous: both embedded
distinct-key and writability guards hold on both deposits):
for any two distinct deposit instructions `ix1 ≠ ix2` over a distinct-key `infos` slice marking
`ai` writable and producing distinct post-states `s1 ai.key ≠ s2 ai.key`, a SINGLE
instruction-sensitive runtime `invFn` simultaneously satisfies guarded
`UnsignedCopyTwoCallReadbackParam24` on BOTH deposit occurrences and returns distinct
`AccountCopyV1` values `c2_1 ≠ c2_2`. -/
theorem unsignedCopyTwoCallReadbackParam24_sat_two_deposits
    (ix1 ix2 : solana_instruction.Instruction) (hIxNe : ix1 ≠ ix2)
    (infos : Slice AI) (i j : Usize) (ai : AI) (hIdx : Slice.index_usize infos j = .ok ai)
    (hDistinct : SliceDistinctKeys24 infos)
    (hW1 : InstructionAccountWritable24 ix1 ai)
    (hW2 : InstructionAccountWritable24 ix2 ai)
    (s1 s2 : State) (hPostNe : s1 ai.key ≠ s2 ai.key) :
    SliceDistinctKeys24 infos ∧
    InstructionAccountWritable24 ix1 ai ∧
    InstructionAccountWritable24 ix2 ai ∧
    ∃ invFn,
      UnsignedCopyTwoCallReadbackParam24 invFn ix1 infos i j s1 ∧
      UnsignedCopyTwoCallReadbackParam24 invFn ix2 infos i j s2 ∧
      (∃ c1_1 c2_1 c1_2 c2_2,
        invFn ix1 infos i j = .ok (.Ok (c1_1, c2_1), ()) ∧
        invFn ix2 infos i j = .ok (.Ok (c1_2, c2_2), ()) ∧
        c2_1 ≠ c2_2) := by
  let invFn : solana_instruction.Instruction → Slice AI → Usize → Usize →
      Result (core.result.Result (account_write.AccountCopyV1 × account_write.AccountCopyV1)
        solana_program_error.ProgramError × Unit) :=
    fun ix ins _ idx =>
      Std.bind (Slice.index_usize ins idx) (fun a =>
        if ix = ix1 then ok (core.result.Result.Ok (s1 a.key, s1 a.key), ())
        else ok (core.result.Result.Ok (s2 a.key, s2 a.key), ()))
  refine ⟨hDistinct, hW1, hW2, invFn, ?_, ?_, ?_⟩
  · intro a c1 c2 hA _ _ hInv
    dsimp only [invFn] at hInv
    rw [hA, bind_ok, ite_eq_left rfl] at hInv
    exact (Prod.mk.inj (core.result.Result.Ok.inj (Prod.mk.inj (Result.ok_injective hInv)).1)).2.symm
  · intro a c1 c2 hA _ _ hInv
    dsimp only [invFn] at hInv
    rw [hA, bind_ok, ite_eq_right hIxNe.symm] at hInv
    exact (Prod.mk.inj (core.result.Result.Ok.inj (Prod.mk.inj (Result.ok_injective hInv)).1)).2.symm
  · refine ⟨s1 ai.key, s1 ai.key, s2 ai.key, s2 ai.key, ?_, ?_, hPostNe⟩
    · dsimp only [invFn]; rw [hIdx, bind_ok, ite_eq_left rfl]
    · dsimp only [invFn]; rw [hIdx, bind_ok, ite_eq_right hIxNe.symm]

/-- **Concrete two-deposit transition-function satisfiability witness (`InvocationPostState` style)**
with both embedded guards constructively inhabited (no extra guard hypotheses needed):
constructs concrete distinct instructions `ix1 ≠ ix2` marking `aiW` writable over a distinct-key
slice and a concrete transition function `u : Instruction → Slice AI → State → State` taking vault
lamports `890,880 → 1,000,890,880 → 2,000,890,880`. -/
theorem unsignedCopyTwoCallReadbackParam24_sat_transition_two_deposits
    (progId : PK) (ai : AI) (owner : PK) :
    let aiW : AI := { ai with is_writable := true }
    let infos : Slice AI := Array.to_slice (Array.make 1#usize [aiW])
    let ameta : solana_instruction.account_meta.AccountMeta :=
      { pubkey := aiW.key, is_signer := false, is_writable := true }
    let ix1 : solana_instruction.Instruction :=
      { program_id := progId,
        accounts := alloc.slice.Slice.into_vec (Array.to_slice (Array.make 1#usize [ameta])),
        data := alloc.slice.Slice.into_vec (Array.to_slice (Array.make 1#usize [1#u8])) }
    let ix2 : solana_instruction.Instruction :=
      { program_id := progId,
        accounts := alloc.slice.Slice.into_vec (Array.to_slice (Array.make 1#usize [ameta])),
        data := alloc.slice.Slice.into_vec (Array.to_slice (Array.make 1#usize [2#u8])) }
    let emptyVec : alloc.vec.Vec U8 := alloc.vec.Vec.new U8
    let s0 : State := fun _ => { copied_owner := owner, copied_lamports := 890880#u64, copied_data := emptyVec }
    let u : solana_instruction.Instruction → Slice AI → State → State := fun ix _ st k =>
      if k = aiW.key then
        if ix = ix1 then { st k with copied_lamports := 1000890880#u64 }
        else { st k with copied_lamports := 2000890880#u64 }
      else st k
    let s1 := u ix1 infos s0
    let s2 := u ix2 infos s1
    s1 aiW.key ≠ s2 aiW.key ∧
    SliceDistinctKeys24 infos ∧
    InstructionAccountWritable24 ix1 aiW ∧
    InstructionAccountWritable24 ix2 aiW ∧
    ∃ invFn,
      UnsignedCopyTwoCallReadbackParam24 invFn ix1 infos 0#usize 0#usize s1 ∧
      UnsignedCopyTwoCallReadbackParam24 invFn ix2 infos 0#usize 0#usize s2 := by
  intro aiW infos ameta ix1 ix2 emptyVec s0 u s1 s2
  have hIxNe : ix1 ≠ ix2 := by
    intro h
    have hd : ix1.data.val = ix2.data.val := congrArg (fun x => x.data.val) h
    simp [ix1, ix2, alloc.slice.Slice.into_vec, alloc.vec.Vec.val, Array.to_slice, Array.make, Slice.from_val] at hd
  have hS12 : s1 aiW.key ≠ s2 aiW.key := by
    intro hEq
    have hL : (s1 aiW.key).copied_lamports.val = (s2 aiW.key).copied_lamports.val :=
      congrArg (fun c => c.copied_lamports.val) hEq
    have h1 : (s1 aiW.key).copied_lamports.val = 1000890880 := by simp [s1, u]
    have h2 : (s2 aiW.key).copied_lamports.val = 2000890880 := by simp [s2, u, hIxNe.symm]
    omega
  have hDist : SliceDistinctKeys24 infos := sliceDistinctKeys24_singleton aiW
  have hW1 : InstructionAccountWritable24 ix1 aiW :=
    ⟨rfl, ⟨ameta, by simp [ix1, alloc.slice.Slice.into_vec, alloc.vec.Vec.val, Array.to_slice, Array.make, Slice.from_val], rfl, rfl⟩⟩
  have hW2 : InstructionAccountWritable24 ix2 aiW :=
    ⟨rfl, ⟨ameta, by simp [ix2, alloc.slice.Slice.into_vec, alloc.vec.Vec.val, Array.to_slice, Array.make, Slice.from_val], rfl, rfl⟩⟩
  obtain ⟨_, _, _, invFn, h1, h2, _⟩ :=
    unsignedCopyTwoCallReadbackParam24_sat_two_deposits ix1 ix2 hIxNe infos 0#usize 0#usize aiW
      rfl hDist hW1 hW2 s1 s2 hS12
  exact ⟨hS12, hDist, hW1, hW2, invFn, h1, h2⟩

/-- **Same-instruction, distinct-slice satisfiability witness** (matching `REFEREE-FUNDS6.md`
`probe_unsigned_readback_sat_same_ix_distinct_infos` under the embedded guards):
two identical-amount deposits (`ix1 = ix2`) with distinct `AccountInfo` slices (`infos1 ≠ infos2`)
both satisfy guarded `UnsignedCopyTwoCallReadbackParam24` on a single runtime `invFn`. -/
theorem unsignedCopyTwoCallReadbackParam24_sat_same_ix_distinct_infos
    (ix : solana_instruction.Instruction)
    (infos1 infos2 : Slice AI) (hInfNe : infos1 ≠ infos2)
    (i j : Usize) (ai1 ai2 : AI)
    (hIdx1 : Slice.index_usize infos1 j = .ok ai1)
    (hIdx2 : Slice.index_usize infos2 j = .ok ai2)
    (hDist1 : SliceDistinctKeys24 infos1) (hDist2 : SliceDistinctKeys24 infos2)
    (hW1 : InstructionAccountWritable24 ix ai1) (hW2 : InstructionAccountWritable24 ix ai2)
    (s1 s2 : State) (hPostNe : s1 ai1.key ≠ s2 ai2.key) :
    SliceDistinctKeys24 infos1 ∧ SliceDistinctKeys24 infos2 ∧
    InstructionAccountWritable24 ix ai1 ∧ InstructionAccountWritable24 ix ai2 ∧
    ∃ invFn,
      UnsignedCopyTwoCallReadbackParam24 invFn ix infos1 i j s1 ∧
      UnsignedCopyTwoCallReadbackParam24 invFn ix infos2 i j s2 ∧
      (∃ c1_1 c2_1 c1_2 c2_2,
        invFn ix infos1 i j = .ok (.Ok (c1_1, c2_1), ()) ∧
        invFn ix infos2 i j = .ok (.Ok (c1_2, c2_2), ()) ∧
        c2_1 ≠ c2_2) := by
  let invFn : solana_instruction.Instruction → Slice AI → Usize → Usize →
      Result (core.result.Result (account_write.AccountCopyV1 × account_write.AccountCopyV1)
        solana_program_error.ProgramError × Unit) :=
    fun _ ins _ idx =>
      Std.bind (Slice.index_usize ins idx) (fun a =>
        if ins = infos1 then ok (core.result.Result.Ok (s1 a.key, s1 a.key), ())
        else ok (core.result.Result.Ok (s2 a.key, s2 a.key), ()))
  refine ⟨hDist1, hDist2, hW1, hW2, invFn, ?_, ?_, ?_⟩
  · intro a c1 c2 hA _ _ hInv
    dsimp only [invFn] at hInv
    rw [hA, bind_ok, ite_eq_left rfl] at hInv
    exact (Prod.mk.inj (core.result.Result.Ok.inj (Prod.mk.inj (Result.ok_injective hInv)).1)).2.symm
  · intro a c1 c2 hA _ _ hInv
    dsimp only [invFn] at hInv
    rw [hA, bind_ok, ite_eq_right hInfNe.symm] at hInv
    exact (Prod.mk.inj (core.result.Result.Ok.inj (Prod.mk.inj (Result.ok_injective hInv)).1)).2.symm
  · refine ⟨s1 ai1.key, s1 ai1.key, s2 ai2.key, s2 ai2.key, ?_, ?_, hPostNe⟩
    · dsimp only [invFn]; rw [hIdx1, bind_ok, ite_eq_left rfl]
    · dsimp only [invFn]; rw [hIdx2, bind_ok, ite_eq_right hInfNe.symm]

/-- Refutability witness for guarded `UnsignedCopyTwoCallReadbackParam24`: constructively satisfies
both embedded guards (`SliceDistinctKeys24` and `InstructionAccountWritable24`) and exhibits an
`invFn` that violates the predicate, proving the guards do not render the row vacuous. -/
theorem unsignedCopyTwoCallReadbackParam24_refutable (ix : solana_instruction.Instruction)
    (ai : AI) (c1 c2 : account_write.AccountCopyV1) (hNe : c1 ≠ c2) :
    let aiW : AI := { ai with is_writable := true }
    let ameta : solana_instruction.account_meta.AccountMeta :=
      { pubkey := aiW.key, is_signer := false, is_writable := true }
    let ixW : solana_instruction.Instruction :=
      { ix with accounts := alloc.slice.Slice.into_vec (Array.to_slice (Array.make 1#usize [ameta])) }
    ∃ invFn, ¬ UnsignedCopyTwoCallReadbackParam24 invFn ixW
      (Array.to_slice (Array.make 1#usize [aiW])) 0#usize 0#usize (fun _ => c2) := by
  intro aiW ameta ixW
  refine ⟨fun _ _ _ _ => .ok (.Ok (c1, c1), ()), fun h => hNe ?_⟩
  exact h aiW c1 c1 rfl (sliceDistinctKeys24_singleton aiW)
    ⟨rfl, ⟨ameta, by simp [ixW, alloc.slice.Slice.into_vec, alloc.vec.Vec.val, Array.to_slice, Array.make, Slice.from_val], rfl, rfl⟩⟩ rfl

/-- Under **PROPOSED ONLY** guarded, `AS2D`-scoped `UnsignedCopyTwoCallReadbackProposed24` plus
V1 owner-adopted `PoolPubkeyEqRow` and `PoolAccountInfoCloneRow24`, `funds5.Deposit.NativeCopy`
(native `AS2D` vault readback at index `1`) follows directly, with `SliceDistinctKeys24`
discharged automatically by `exact_native_deposit_transfer_distinct_keys` on frozen `d9243c1d`. -/
theorem nativeCopy_of_proposed_unsigned_readback
    {program_id : PK} {accounts slice : Slice AI} {token_start : Usize}
    {plan : vault.NativeDepositTransferPlanV1} {s : State}
    (hEq : PoolPubkeyEqRow) (clones : PoolAccountInfoCloneRow24)
    (hRange : nativeRange accounts token_start = .ok slice)
    (hSettle : pair_forest_w24.settle_deposit_transfer_24 rt program_id () accounts token_start
      (.Native plan) = .ok (.Ok (), ()))
    (hProp : ∀ v back,
      vault.exact_native_deposit_transfer_account_infos_v1 slice = .ok (.Ok v, back) →
      UnsignedCopyTwoCallReadbackProposed24 program_id accounts token_start (.Native plan)
        plan.instruction (Array.to_slice v) 0#usize 1#usize s)
    (hKey : ∀ v, Slice.index_usize slice 1#usize = .ok v → v.key = plan.vault)
    (hWritable : ∀ v, Slice.index_usize slice 1#usize = .ok v →
      InstructionAccountWritable24 plan.instruction v) :
    NativeCopy slice plan s := by
  intro v back src dest hExact hInv
  have hSite : As2dSettleDepositCallSite24 program_id accounts token_start (.Native plan)
      plan.instruction (Array.to_slice v) 0#usize 1#usize :=
    ⟨rfl, rfl, rfl, slice, v, back, hRange, hExact, rfl, hSettle⟩
  have hCall := hProp v back hExact hSite
  have hDist : SliceDistinctKeys24 (Array.to_slice v) :=
    exact_native_deposit_transfer_distinct_keys hEq clones hExact
  unfold vault.exact_native_deposit_transfer_account_infos_v1 at hExact
  takeCall hExact r3 hr3
  obtain ⟨t3, b3⟩ := r3
  cases t3 with
  | Err _ => simp at hExact
  | Ok three =>
    dsimp only [Aeneas.Std.uncurry] at hExact
    takeCall hExact a0 ha0; takeCall hExact c0 hc0
    takeCall hExact a1 ha1; takeCall hExact c1 hc1
    takeCall hExact a2 ha2; takeCall hExact c2 hc2
    have hvEq : v = Array.make 3#usize [c0.1, c1.1, c2.1] :=
      (core.result.Result.Ok.inj (Prod.mk.inj (Result.ok_injective hExact)).1).symm
    subst hvEq
    have hCl1 : c1.1 = a1 := clones a1 c1.1 c1.2 hc1
    have hSIdx : Slice.index_usize (Array.to_slice (Array.make 3#usize [c0.1, c1.1, c2.1])) 1#usize = .ok a1 := by
      rw [hCl1]; rfl
    have hEqKey : a1.key = plan.vault := hKey a1 ha1
    rw [← hEqKey]
    exact hCall a1 src dest hSIdx hDist (hWritable a1 ha1) hInv

/-- Under **PROPOSED ONLY** guarded, `AS2D`-scoped `UnsignedCopyTwoCallReadbackProposed24` plus
V1 owner-adopted `PoolPubkeyEqRow` and `PoolAccountInfoCloneRow24`, `funds5.Credit.CreditReadback`
(SPL `AS2D` vault readback at index `2`, cloned from `slice[3]`) follows directly, with
`SliceDistinctKeys24` discharged automatically by `exact_transfer_account_infos_distinct_keys`
on frozen `d9243c1d`. -/
theorem creditReadback_of_proposed_unsigned_readback
    {program_id : PK} {a : Slice AI} {i : Usize} {plan : vault.LegacyDepositTransferPlanV1} {s : State}
    (hEq : PoolPubkeyEqRow) (clones : PoolAccountInfoCloneRow24)
    (hSettle : pair_forest_w24.settle_deposit_transfer_24 rt program_id () a i
      (.Spl plan) = .ok (.Ok (), ()))
    (hProp : ∀ slice infos back,
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice AI) a
        { start := i, «end» := Usize.wrapping_add i 5#usize } = .ok slice →
      vault.exact_transfer_account_infos_v1 slice = .ok (.Ok infos, back) →
      UnsignedCopyTwoCallReadbackProposed24 program_id a i (.Spl plan)
        plan.instruction (Array.to_slice infos) 0#usize 2#usize s)
    (hKey : ∀ slice v,
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice AI) a
        { start := i, «end» := Usize.wrapping_add i 5#usize } = .ok slice →
      Slice.index_usize slice 3#usize = .ok v → v.key = plan.vault)
    (hWritable : ∀ slice v,
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice AI) a
        { start := i, «end» := Usize.wrapping_add i 5#usize } = .ok slice →
      Slice.index_usize slice 3#usize = .ok v →
      InstructionAccountWritable24 plan.instruction v) :
    CreditReadback a i plan s := by
  intro slice infos back src dest hSlice hExact hInv
  have hSite : As2dSettleDepositCallSite24 program_id a i (.Spl plan)
      plan.instruction (Array.to_slice infos) 0#usize 2#usize :=
    ⟨rfl, rfl, rfl, slice, infos, back, hSlice, hExact, rfl, hSettle⟩
  have hCall := hProp slice infos back hSlice hExact hSite
  have hDist : SliceDistinctKeys24 (Array.to_slice infos) :=
    exact_transfer_account_infos_distinct_keys hEq clones hExact
  unfold vault.exact_transfer_account_infos_v1 at hExact
  takeCall hExact r5 hr5
  obtain ⟨t5, b5⟩ := r5
  cases t5 with
  | Err _ => simp at hExact
  | Ok five =>
    dsimp only [Aeneas.Std.uncurry] at hExact
    takeCall hExact a0 ha0; takeCall hExact c0 hc0
    takeCall hExact a1 ha1; takeCall hExact c1 hc1
    takeCall hExact a2 ha2; takeCall hExact c2 hc2
    takeCall hExact a3 ha3; takeCall hExact c3 hc3
    takeCall hExact a4 ha4; takeCall hExact c4 hc4
    have hvEq : infos = Array.make 5#usize [c0.1, c1.1, c2.1, c3.1, c4.1] :=
      (core.result.Result.Ok.inj (Prod.mk.inj (Result.ok_injective hExact)).1).symm
    subst hvEq
    have hCl2 : c2.1 = a2 := clones a2 c2.1 c2.2 hc2
    have hSIdx : Slice.index_usize (Array.to_slice (Array.make 5#usize [c0.1, c1.1, c2.1, c3.1, c4.1])) 2#usize = .ok a2 := by
      rw [hCl2]; rfl
    have hEqKey : a2.key = plan.vault := hKey slice a2 hSlice ha2
    rw [← hEqKey]
    exact hCall a2 src dest hSIdx hDist (hWritable slice a2 hSlice ha2) hInv

/-!
Note on legacy `prepFree_conditional_funds_Q96` (PIN-2 evidence only):
Pass 5P/6's `prepFree_conditional_funds_Q96` routed through `funds5.Bound` and `funds4.AdaptiveCpiBridge24`
onto unported PIN-2 `refine/` and `iff/TopIff` `.olean`s (`28/905` kernel-check failures against the
PIN-3 wire modules reported in `REFEREE-FUNDS6.md`). It is excluded from this PIN-3 module and marked
PIN-2 evidence only; the PIN-3 conditional funds headline is `V2.Funds5P.Pin3Bridge.pin3_conditional_funds_Q96`.
-/

#print axioms settle_deposit_transfer_native_from_pre
#print axioms settle_custody_w24_native_after_prep
#print axioms prepFreeTrace_to_pinnedV2PoolRun24
#print axioms prepFree_deposit_root
#print axioms prepFree_checkpoint_root
#print axioms prepFree_terminal_root
#print axioms prepFree_deposit_root_exact
#print axioms prepFree_checkpoint_root_exact
#print axioms prepFree_terminal_root_exact
#print axioms fresh_account_creation_amounts_vault_disjoint
#print axioms prepare_fresh_deposit_page_vault_disjoint
#print axioms prepare_marker_vault_disjoint
#print axioms exact_native_deposit_transfer_distinct_keys
#print axioms exact_transfer_account_infos_distinct_keys
#print axioms unsignedCopyTwoCallReadbackParam24_sat_single
#print axioms unsignedCopyTwoCallReadbackParam24_sat_two_deposits
#print axioms unsignedCopyTwoCallReadbackParam24_sat_transition_two_deposits
#print axioms unsignedCopyTwoCallReadbackParam24_sat_same_ix_distinct_infos
#print axioms unsignedCopyTwoCallReadbackParam24_refutable
#print axioms nativeCopy_of_proposed_unsigned_readback
#print axioms creditReadback_of_proposed_unsigned_readback

end V2.Funds5P
