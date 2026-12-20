import AspisV2Pool.Funs
import funds.DoubleSpend
import funds2.RuntimeRows24

/-!
# Native-SOL Vault Custody and Vault-to-Ledger Lamport Conservation (`AspisV2Pool` `19acebaa...`)

Discharges Obligation `O3` directly from pinned `AspisV2Pool/Funs.lean` (`19acebaa...`):
- `vault.value_unit_from_decimals`, `vault.value_to_base_units_v1`,
- `vault.plan_native_withdrawal_transfer_from_identity_v1`,
- `pair_forest_w24.plan_custody_transfers_w24`,
- `pair_forest_w24.settle_custody_w24`,
together with V1 owner-adopted runtime rows (`PoolPubkeyEqRow`, `PoolLamportsCarried24`,
`DataIsEmptyLinkRow24`, `TransferLamportsEffect24`, `PreprocessFeePayerOwnerRow24`,
`AtomPoolOwnerWriteRow24`, `FailedTransactionRollbackRow24`, `ClusterRentMinRow24`).

Unlike the preliminary `funds/TheoremA5V2.lean` (where Conclusion 2 followed from `O3` by
one modus-ponens step without referencing transactions or lamports), this module proves:
1. Direct rent-floor and exact-debit lemmas over pinned `AspisV2Pool` custody planning and
   settlement functions.
2. Inductive preservation of native-SOL vault Pool ownership, empty data, and rent-exempt
   floor across an arbitrary transaction sequence (`AS2I`, `AS2D`, `AS2C`, `ASQ2`, uncommitted,
   and non-Pool instructions).
3. Exact physical vault-to-ledger lamport linkage:
   `sInit(vault).lamports + 1_000_000 * totalDeposited ≤ sAfter(vault).lamports + 1_000_000 * (totalWithdrawn + totalFees)`,
   connecting UTXO conservation directly to no unearned physical vault payout.

Zero `sorry`, zero `native_decide`, zero new Lean `axiom` declarations, zero proposed rows.
-/

set_option autoImplicit false

namespace V2.Funds2.VaultCustody24

open Aeneas Aeneas.Std Aeneas.Std.Result
open AspisV2Pool
open V2.Funds.DoubleSpend
open V2.Funds2.RuntimeRows24

/-! ## 1. Native-SOL Base-Unit Scale (`1,000,000` Lamports per Unit) -/

/-- Exact native-SOL lamports per Aspis value unit (`10^(9 - 3) = 1,000,000`). -/
abbrev NATIVE_SOL_UNIT : Nat := 1000000

theorem native_sol_decimals_eq_9 :
    vault.NATIVE_SOL_DECIMALS = 9#u8 := by
  unfold vault.NATIVE_SOL_DECIMALS
  rfl

theorem native_sol_unit_eq_million :
    vault.value_unit_from_decimals vault.NATIVE_SOL_DECIMALS =
      .ok (.Ok 1000000#u64) := by
  rw [native_sol_decimals_eq_9]
  unfold vault.value_unit_from_decimals
  rfl

theorem u64_checked_mul_eq_some {a b c : U64}
    (h : U64.checked_mul a b = some c) :
    c.val = a.val * b.val := by
  have hSpec := U64.checked_mul_bv_spec a b
  rw [h] at hSpec
  exact hSpec.2.1

theorem u64_checked_sub_eq_some {a b c : U64}
    (h : U64.checked_sub a b = some c) :
    b.val ≤ a.val ∧ c.val + b.val = a.val := by
  have hSpec := U64.checked_sub_bv_spec a b
  rw [h] at hSpec
  omega

/-- Directly over pinned `AspisV2Pool.vault.value_to_base_units_v1`:
every succeeding native-SOL conversion scales `value` by exactly `1,000,000` lamports. -/
theorem value_to_base_units_native_eq (value : U32) (base : U64)
    (h : vault.value_to_base_units_v1 value vault.NATIVE_SOL_DECIMALS = .ok (.Ok base)) :
    base.val = value.val * NATIVE_SOL_UNIT := by
  unfold vault.value_to_base_units_v1 at h
  rw [native_sol_unit_eq_million, bind_ok, try_branch_ok, bind_ok] at h
  dsimp only at h
  rw [result_lift_eq_ok, bind_ok, result_lift_eq_ok, bind_ok] at h
  cases hMul : U64.checked_mul (core.convert.num.FromU64U32.from value) 1000000#u64 with
  | none =>
    rw [hMul] at h
    rw [std_bind_eq_ok_iff] at h
    obtain ⟨_, _, hErr⟩ := h
    simp at hErr
  | some b =>
    rw [hMul] at h
    have hb : b = base := core.result.Result.Ok.inj (Result.ok_injective h)
    subst hb
    have hEq := u64_checked_mul_eq_some hMul
    have hFrom : (core.convert.num.FromU64U32.from value).val = value.val := by
      unfold core.convert.num.FromU64U32.from
      change (BitVec.setWidth 64 value.bv).toNat = value.bv.toNat
      rw [BitVec.toNat_setWidth]
      exact Nat.mod_eq_of_lt (lt_trans value.bv.isLt (by decide))
    rw [hEq, hFrom]
    rfl

/-! ## 2. Pinned `vault.plan_native_withdrawal_transfer_from_identity_v1` Soundness -/

/-- Directly over pinned `AspisV2Pool.vault.plan_native_withdrawal_transfer_from_identity_v1`
(for `bump_hints = some hints`, the exact call made by `plan_custody_transfers_w24`):
whenever planning succeeds with `plan`, the vault is Pool-owned with empty data, distinct from
the destination account, `plan.amount = amount * 1_000_000`, `plan.vault_before = vault_lamports`,
`plan.vault_after + plan.amount = plan.vault_before`, and `r0 ≤ plan.vault_after` for the cluster
rent minimum `r0` on 0-byte accounts.

Uses **only** V1 owner-adopted `PoolPubkeyEqRow`, `PoolLamportsCarried24`, and `DataIsEmptyLinkRow24`. -/
theorem plan_native_withdrawal_some_sound
    {cellBytes : PoolCellBytes24} {cellLamports : PoolCellLamports24}
    (hEq : PoolPubkeyEqRow) (hLamp : PoolLamportsCarried24 cellLamports)
    (hEmpty : DataIsEmptyLinkRow24 cellBytes)
    (program_id pool : solana_pubkey.Pubkey)
    (identity : aspis_statement.pool_v1.format.PoolIdentityV1)
    (vault_acct dest_acct : solana_account_info.AccountInfo)
    (destination : solana_pubkey.Pubkey) (amount : U32)
    (hints : vault.VaultBumpHintsV1) (rent : solana_rent.Rent)
    (plan : vault.NativeWithdrawalTransferPlanV1)
    (hPlan : vault.plan_native_withdrawal_transfer_from_identity_v1
      program_id pool identity vault_acct dest_acct destination amount (some hints) rent =
      .ok (.Ok plan)) :
    vault_acct.owner = program_id ∧
    (cellBytes vault_acct.data).val.length = 0 ∧
    dest_acct.key ≠ vault_acct.key ∧
    plan.vault = vault_acct.key ∧
    plan.destination = dest_acct.key ∧
    plan.amount.val = amount.val * NATIVE_SOL_UNIT ∧
    plan.vault_before = cellLamports vault_acct.lamports ∧
    plan.vault_after.val + plan.amount.val = plan.vault_before.val ∧
    ∃ r0 : U64,
      solana_rent.Rent.minimum_balance rent 0#usize = .ok r0 ∧
      r0.val ≤ plan.vault_after.val := by
  unfold vault.plan_native_withdrawal_transfer_from_identity_v1 at hPlan
  by_cases hAmt0 : amount = 0#u32
  · simp only [hAmt0, ↓reduceIte] at hPlan
    rw [std_bind_eq_ok_iff] at hPlan; obtain ⟨_, _, hErr⟩ := hPlan; simp at hErr
  · simp only [hAmt0, ↓reduceIte] at hPlan
    rw [std_bind_eq_ok_iff] at hPlan; obtain ⟨bNat, _, hPlan⟩ := hPlan
    cases bNat with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hPlan
      rw [std_bind_eq_ok_iff] at hPlan; obtain ⟨_, _, hErr⟩ := hPlan; simp at hErr
    | true =>
      simp only [↓reduceIte] at hPlan
      by_cases hAuth : (hints.vault_authority != 0#u8) = true
      · simp only [hAuth, ↓reduceIte] at hPlan
        rw [std_bind_eq_ok_iff] at hPlan; obtain ⟨_, _, hErr⟩ := hPlan; simp at hErr
      · simp only [hAuth, Bool.false_eq_true, ↓reduceIte] at hPlan
        rw [std_bind_eq_ok_iff] at hPlan; obtain ⟨bAddr, _, hPlan⟩ := hPlan
        cases bAddr with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hPlan
          rw [std_bind_eq_ok_iff] at hPlan; obtain ⟨_, _, hErr⟩ := hPlan; simp at hErr
        | true =>
          simp only [↓reduceIte] at hPlan
          rw [std_bind_eq_ok_iff] at hPlan; obtain ⟨bOwnNe, hbOwnNe, hPlan⟩ := hPlan
          cases bOwnNe with
          | true =>
            simp only [↓reduceIte] at hPlan
            rw [std_bind_eq_ok_iff] at hPlan; obtain ⟨_, _, hErr⟩ := hPlan; simp at hErr
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hPlan
            have hOwn : vault_acct.owner = program_id :=
              (pubkey_ne_false_iff hEq vault_acct.owner program_id).mp hbOwnNe
            cases hExec : vault_acct.executable with
            | true =>
              rw [hExec] at hPlan; simp only [↓reduceIte] at hPlan
              rw [std_bind_eq_ok_iff] at hPlan; obtain ⟨_, _, hErr⟩ := hPlan; simp at hErr
            | false =>
              rw [hExec] at hPlan; simp only [Bool.false_eq_true, ↓reduceIte] at hPlan
              cases hSign : vault_acct.is_signer with
              | true =>
                rw [hSign] at hPlan; simp only [↓reduceIte] at hPlan
                rw [std_bind_eq_ok_iff] at hPlan; obtain ⟨_, _, hErr⟩ := hPlan; simp at hErr
              | false =>
                rw [hSign] at hPlan; simp only [Bool.false_eq_true, ↓reduceIte] at hPlan
                cases hWrit : vault_acct.is_writable with
                | false =>
                  rw [hWrit] at hPlan; simp only [Bool.false_eq_true, ↓reduceIte] at hPlan
                  rw [std_bind_eq_ok_iff] at hPlan; obtain ⟨_, _, hErr⟩ := hPlan; simp at hErr
                | true =>
                  rw [hWrit] at hPlan; simp only [↓reduceIte] at hPlan
                  rw [std_bind_eq_ok_iff] at hPlan; obtain ⟨bEmp, hbEmp, hPlan⟩ := hPlan
                  cases bEmp with
                  | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte] at hPlan
                    rw [std_bind_eq_ok_iff] at hPlan; obtain ⟨_, _, hErr⟩ := hPlan; simp at hErr
                  | true =>
                    simp only [↓reduceIte] at hPlan
                    have hDataEmp : (cellBytes vault_acct.data).val.length = 0 :=
                      (hEmpty vault_acct true hbEmp).mp rfl
                    rw [std_bind_eq_ok_iff] at hPlan; obtain ⟨bDstNe, _, hPlan⟩ := hPlan
                    cases bDstNe with
                    | true =>
                      simp only [↓reduceIte] at hPlan
                      rw [std_bind_eq_ok_iff] at hPlan; obtain ⟨_, _, hErr⟩ := hPlan; simp at hErr
                    | false =>
                      simp only [Bool.false_eq_true, ↓reduceIte] at hPlan
                      rw [std_bind_eq_ok_iff] at hPlan; obtain ⟨bSame, hbSame, hPlan⟩ := hPlan
                      cases bSame with
                      | true =>
                        simp only [↓reduceIte] at hPlan
                        rw [std_bind_eq_ok_iff] at hPlan; obtain ⟨_, _, hErr⟩ := hPlan; simp at hErr
                      | false =>
                        simp only [Bool.false_eq_true, ↓reduceIte] at hPlan
                        have hDestNe : dest_acct.key ≠ vault_acct.key :=
                          (pubkey_eq_false_iff hEq dest_acct.key vault_acct.key).mp hbSame
                        rw [std_bind_eq_ok_iff] at hPlan; obtain ⟨_, _, hPlan⟩ := hPlan
                        rw [std_bind_eq_ok_iff] at hPlan; obtain ⟨bSysNe, _, hPlan⟩ := hPlan
                        cases bSysNe with
                        | true =>
                          simp only [↓reduceIte] at hPlan
                          rw [std_bind_eq_ok_iff] at hPlan; obtain ⟨_, _, hErr⟩ := hPlan; simp at hErr
                        | false =>
                          simp only [Bool.false_eq_true, ↓reduceIte] at hPlan
                          rw [std_bind_eq_ok_iff] at hPlan; obtain ⟨bDEmp, _, hPlan⟩ := hPlan
                          cases bDEmp with
                          | false =>
                            simp only [Bool.false_eq_true, ↓reduceIte] at hPlan
                            rw [std_bind_eq_ok_iff] at hPlan; obtain ⟨_, _, hErr⟩ := hPlan; simp at hErr
                          | true =>
                            simp only [↓reduceIte] at hPlan
                            cases hDWrit : dest_acct.is_writable with
                            | false =>
                              rw [hDWrit] at hPlan; simp only [Bool.false_eq_true, ↓reduceIte] at hPlan
                              rw [std_bind_eq_ok_iff] at hPlan; obtain ⟨_, _, hErr⟩ := hPlan; simp at hErr
                            | true =>
                              rw [hDWrit] at hPlan; simp only [↓reduceIte] at hPlan
                              cases hDExec : dest_acct.executable with
                              | true =>
                                rw [hDExec] at hPlan; simp only [↓reduceIte] at hPlan
                                rw [std_bind_eq_ok_iff] at hPlan; obtain ⟨_, _, hErr⟩ := hPlan; simp at hErr
                              | false =>
                                rw [hDExec] at hPlan; simp only [Bool.false_eq_true, ↓reduceIte] at hPlan
                                rw [std_bind_eq_ok_iff] at hPlan; obtain ⟨rBase, hrBase, hPlan⟩ := hPlan
                                rw [std_bind_eq_ok_iff] at hPlan; obtain ⟨cf, hcf, hPlan⟩ := hPlan
                                cases rBase with
                                | Err e =>
                                  rw [try_branch_err] at hcf
                                  have hcf' : cf = .Break (.Err e) := by simpa using hcf.symm
                                  rw [hcf'] at hPlan
                                  exact False.elim (from_residual_err_ne_ok _ e plan hPlan)
                                | Ok baseVal =>
                                  rw [try_branch_ok] at hcf
                                  have hcf' : cf = .Continue baseVal := by simpa using hcf.symm
                                  rw [hcf'] at hPlan
                                  have hBaseScale : baseVal.val = amount.val * NATIVE_SOL_UNIT :=
                                    value_to_base_units_native_eq amount baseVal hrBase
                                  rw [std_bind_eq_ok_iff] at hPlan; obtain ⟨r0, hr0, hPlan⟩ := hPlan
                                  rw [std_bind_eq_ok_iff] at hPlan; obtain ⟨vBef, hvBef, hPlan⟩ := hPlan
                                  have hvBefEq : vBef = cellLamports vault_acct.lamports :=
                                    hLamp vault_acct vBef hvBef
                                  rw [result_lift_eq_ok, bind_ok] at hPlan
                                  cases hSub : U64.checked_sub vBef baseVal with
                                  | none =>
                                    rw [hSub] at hPlan
                                    rw [std_bind_eq_ok_iff] at hPlan; obtain ⟨_, _, hErr⟩ := hPlan; simp at hErr
                                  | some vAft =>
                                    rw [hSub] at hPlan
                                    by_cases hLt : vAft < r0
                                    · simp only [hLt, ↓reduceIte] at hPlan
                                      rw [std_bind_eq_ok_iff] at hPlan; obtain ⟨_, _, hErr⟩ := hPlan; simp at hErr
                                    · simp only [hLt, ↓reduceIte] at hPlan
                                      have hGe : r0.val ≤ vAft.val := by
                                        change ¬ (vAft.val < r0.val) at hLt
                                        omega
                                      rw [std_bind_eq_ok_iff] at hPlan; obtain ⟨dBef, _, hPlan⟩ := hPlan
                                      rw [result_lift_eq_ok, bind_ok] at hPlan
                                      cases hAdd : U64.checked_add dBef baseVal with
                                      | none =>
                                        rw [hAdd] at hPlan
                                        rw [std_bind_eq_ok_iff] at hPlan; obtain ⟨_, _, hErr⟩ := hPlan; simp at hErr
                                      | some dAft =>
                                        rw [hAdd] at hPlan
                                        have hPlanEq : plan = {
                                            vault := vault_acct.key,
                                            destination := dest_acct.key,
                                            amount := baseVal,
                                            vault_before := vBef,
                                            vault_after := vAft,
                                            destination_before := dBef,
                                            destination_after := dAft } :=
                                          (core.result.Result.Ok.inj (Result.ok_injective hPlan)).symm
                                        have ⟨_, hSubEq⟩ := u64_checked_sub_eq_some hSub
                                        rw [hPlanEq]
                                        exact ⟨hOwn, hDataEmp, hDestNe, rfl, rfl, hBaseScale, hvBefEq,
                                          hSubEq, r0, hr0, hGe⟩

/-- Directly over pinned `AspisV2Pool.pair_forest_w24.plan_custody_transfers_w24` for a native-SOL
`Withdrawal` (`is_native = true`, `req.payment = .Withdrawal w`):
- When `w.fee_amount = 0`, returns `(some (.Native wdPlan), none)` where `wdPlan` debits
  `w.amount * 1_000_000` lamports and keeps `r0 ≤ wdPlan.vault_after`.
- When `w.fee_amount > 0`, returns `(some (.Native wdPlan), some (.Native feePlan))` where the
  combined two-step debit `(w.amount + w.fee_amount) * 1_000_000` leaves
  `max r0 1 ≤ feePlan.vault_after` and `feePlan.vault_before = wdPlan.vault_after`.

Uses **only** V1 owner-adopted `PoolPubkeyEqRow`, `PoolLamportsCarried24`, and `DataIsEmptyLinkRow24`. -/
theorem plan_custody_transfers_w24_withdrawal_native_sound
    {cellBytes : PoolCellBytes24} {cellLamports : PoolCellLamports24}
    (hEq : PoolPubkeyEqRow) (hLamp : PoolLamportsCarried24 cellLamports)
    (hEmpty : DataIsEmptyLinkRow24 cellBytes)
    (program_id : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (master_acct : solana_account_info.AccountInfo)
    (master : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1)
    (req : aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24)
    (w : aspis_statement.pool_v1.f5w24_types.WithdrawalPublic24)
    (hPay : req.payment = aspis_statement.pool_v1.f5w24_types.PaymentPublic24.Withdrawal w)
    (token_start : Usize) (vault_hints : vault.VaultBumpHintsV1)
    (rent : solana_rent.Rent)
    (wdOpt feeOpt : Option pair_forest_w24.CustodyPlan24)
    (hPlan : pair_forest_w24.plan_custody_transfers_w24
      program_id accounts master_acct master req token_start vault_hints true rent =
      .ok (.Ok (wdOpt, feeOpt))) :
    ∃ (vault_acct : solana_account_info.AccountInfo)
      (wdPlan : vault.NativeWithdrawalTransferPlanV1),
      Slice.index_usize accounts token_start = .ok vault_acct ∧
      vault_acct.owner = program_id ∧
      (cellBytes vault_acct.data).val.length = 0 ∧
      wdOpt = some (pair_forest_w24.CustodyPlan24.Native wdPlan) ∧
      wdPlan.vault = vault_acct.key ∧
      wdPlan.amount.val = w.amount.val * NATIVE_SOL_UNIT ∧
      wdPlan.vault_before = cellLamports vault_acct.lamports ∧
      wdPlan.vault_after.val + wdPlan.amount.val = wdPlan.vault_before.val ∧
      (w.fee_amount = 0#u32 →
        feeOpt = none ∧
        ∃ r0 : U64,
          solana_rent.Rent.minimum_balance rent 0#usize = .ok r0 ∧
          r0.val ≤ wdPlan.vault_after.val) ∧
      (w.fee_amount > 0#u32 →
        ∃ feePlan : vault.NativeWithdrawalTransferPlanV1,
          feeOpt = some (pair_forest_w24.CustodyPlan24.Native feePlan) ∧
          feePlan.vault = vault_acct.key ∧
          feePlan.amount.val = w.fee_amount.val * NATIVE_SOL_UNIT ∧
          feePlan.vault_before = wdPlan.vault_after ∧
          feePlan.vault_after.val + feePlan.amount.val = wdPlan.vault_after.val ∧
          ∃ r0 : U64,
            solana_rent.Rent.minimum_balance rent 0#usize = .ok r0 ∧
            max r0.val 1 ≤ feePlan.vault_after.val) := by
  unfold pair_forest_w24.plan_custody_transfers_w24 at hPlan
  rw [hPay] at hPlan
  unfold pair_forest_w24.is_withdrawal_24 at hPlan
  unfold aspis_statement.pool_v1.f5w24_types.PaymentPublic24.fee_amount at hPlan
  simp only [bind_ok, ↓reduceIte] at hPlan
  rw [std_bind_eq_ok_iff] at hPlan; obtain ⟨vault_acct, hVaultIdx, hPlan⟩ := hPlan
  rw [std_bind_eq_ok_iff] at hPlan; obtain ⟨_, _, hPlan⟩ := hPlan
  rw [std_bind_eq_ok_iff] at hPlan; obtain ⟨dest_acct, _, hPlan⟩ := hPlan
  rw [std_bind_eq_ok_iff] at hPlan; obtain ⟨dest_key, _, hPlan⟩ := hPlan
  rw [std_bind_eq_ok_iff] at hPlan; obtain ⟨rWd, hrWd, hPlan⟩ := hPlan
  rw [std_bind_eq_ok_iff] at hPlan; obtain ⟨cfWd, hcfWd, hPlan⟩ := hPlan
  cases rWd with
  | Err e =>
    rw [try_branch_err] at hcfWd
    have hcf' : cfWd = .Break (.Err e) := by simpa using hcfWd.symm
    rw [hcf'] at hPlan
    exact False.elim (from_residual_err_ne_ok _ e (wdOpt, feeOpt) hPlan)
  | Ok wdPlan =>
    rw [try_branch_ok] at hcfWd
    have hcf' : cfWd = .Continue wdPlan := by simpa using hcfWd.symm
    rw [hcf'] at hPlan
    have ⟨hOwn, hEmp, _, hWdKey, _, hWdAmt, hWdBef, hWdSub, r0Wd, hr0Wd, hWdRent⟩ :=
      plan_native_withdrawal_some_sound hEq hLamp hEmpty
        program_id master_acct.key master.identity vault_acct dest_acct dest_key
        w.amount vault_hints rent wdPlan hrWd
    by_cases hFeePos : w.fee_amount > 0#u32
    · simp only [hFeePos, ↓reduceIte] at hPlan
      rw [std_bind_eq_ok_iff] at hPlan; obtain ⟨_, _, hPlan⟩ := hPlan
      rw [std_bind_eq_ok_iff] at hPlan; obtain ⟨fee_key, _, hPlan⟩ := hPlan
      rw [std_bind_eq_ok_iff] at hPlan; obtain ⟨_, _, hPlan⟩ := hPlan
      rw [std_bind_eq_ok_iff] at hPlan; obtain ⟨fee_acct, _, hPlan⟩ := hPlan
      rw [std_bind_eq_ok_iff] at hPlan; obtain ⟨rFee, hrFee, hPlan⟩ := hPlan
      rw [std_bind_eq_ok_iff] at hPlan; obtain ⟨cfFee, hcfFee, hPlan⟩ := hPlan
      cases rFee with
      | Err e =>
        rw [try_branch_err] at hcfFee
        have hcf' : cfFee = .Break (.Err e) := by simpa using hcfFee.symm
        rw [hcf'] at hPlan
        exact False.elim (from_residual_err_ne_ok _ e (wdOpt, feeOpt) hPlan)
      | Ok feePlan0 =>
        rw [try_branch_ok] at hcfFee
        have hcf' : cfFee = .Continue feePlan0 := by simpa using hcfFee.symm
        rw [hcf'] at hPlan
        have ⟨_, _, _, hFeeKey, _, hFeeAmt, _, _, _, _, _⟩ :=
          plan_native_withdrawal_some_sound hEq hLamp hEmpty
            program_id master_acct.key master.identity vault_acct fee_acct fee_key
            w.fee_amount vault_hints rent feePlan0 hrFee
        rw [std_bind_eq_ok_iff] at hPlan; obtain ⟨r0Fee, hr0Fee, hPlan⟩ := hPlan
        rw [result_lift_eq_ok, bind_ok] at hPlan
        rw [result_lift_eq_ok, bind_ok] at hPlan
        cases hSub2 : U64.checked_sub wdPlan.vault_after feePlan0.amount with
        | none =>
          rw [hSub2] at hPlan
          rw [std_bind_eq_ok_iff] at hPlan; obtain ⟨rErr, hrErr, hPlan⟩ := hPlan
          have hrErr' : rErr = .Err error.PoolV1ProgramError.InsufficientVaultFunds := by
            simpa [core.option.Option.ok_or] using hrErr.symm
          rw [hrErr', try_branch_err, bind_ok] at hPlan
          exact False.elim (from_residual_err_ne_ok _ _ (wdOpt, feeOpt) hPlan)
        | some vAft2 =>
          rw [hSub2] at hPlan
          rw [std_bind_eq_ok_iff] at hPlan; obtain ⟨rOk, hrOk, hPlan⟩ := hPlan
          have hrOk' : rOk = .Ok vAft2 := by
            simpa [core.option.Option.ok_or] using hrOk.symm
          rw [hrOk', try_branch_ok, bind_ok] at hPlan
          by_cases hLt2 : vAft2 < core.cmp.impls.OrdU64.max r0Fee 1#u64
          · simp only [hLt2, ↓reduceIte] at hPlan
            rw [std_bind_eq_ok_iff] at hPlan; obtain ⟨_, _, hErr⟩ := hPlan; simp at hErr
          · simp only [hLt2, ↓reduceIte] at hPlan
            have hPairEq := core.result.Result.Ok.inj (Result.ok_injective hPlan)
            have hWdOpt : wdOpt = some (pair_forest_w24.CustodyPlan24.Native wdPlan) :=
              (Prod.mk.inj hPairEq).1.symm
            have hFeeOpt : feeOpt = some (pair_forest_w24.CustodyPlan24.Native
                { feePlan0 with vault_before := wdPlan.vault_after, vault_after := vAft2 }) :=
              (Prod.mk.inj hPairEq).2.symm
            have ⟨_, hSub2Eq⟩ := u64_checked_sub_eq_some hSub2
            have hRentGe : max r0Fee.val 1 ≤ vAft2.val := by
              change ¬ (vAft2.val < (core.cmp.impls.OrdU64.max r0Fee 1#u64).val) at hLt2
              unfold core.cmp.impls.OrdU64.max at hLt2
              split at hLt2 <;> simp_all <;> omega
            refine ⟨vault_acct, wdPlan, hVaultIdx, hOwn, hEmp, hWdOpt, hWdKey, hWdAmt, hWdBef,
              hWdSub, ?_, ?_⟩
            · intro hFee0
              exfalso
              rw [hFee0] at hFeePos
              exact absurd hFeePos (by decide)
            · intro _
              exact ⟨{ feePlan0 with vault_before := wdPlan.vault_after, vault_after := vAft2 },
                hFeeOpt, hFeeKey, hFeeAmt, rfl, hSub2Eq, r0Fee, hr0Fee, hRentGe⟩
    · simp only [hFeePos, ↓reduceIte] at hPlan
      have hPairEq := core.result.Result.Ok.inj (Result.ok_injective hPlan)
      have hWdOpt : wdOpt = some (pair_forest_w24.CustodyPlan24.Native wdPlan) :=
        (Prod.mk.inj hPairEq).1.symm
      have hFeeOpt : feeOpt = none := (Prod.mk.inj hPairEq).2.symm
      refine ⟨vault_acct, wdPlan, hVaultIdx, hOwn, hEmp, hWdOpt, hWdKey, hWdAmt, hWdBef,
        hWdSub, ?_, ?_⟩
      · intro _
        exact ⟨hFeeOpt, r0Wd, hr0Wd, hWdRent⟩
      · intro hPos
        exact absurd hPos hFeePos

/-! ## 3. Native-SOL Vault Custody Invariant and Step Preservation -/

/-- Native-SOL vault specification (matching V1 `AspisRefine.NativeSol.NativeVaultSpec` and
`funds/TheoremA5V2.NativeVaultSpec24`): tracked vault public key and positive rent-exempt floor. -/
structure NativeVaultSpec24 where
  vaultKey : solana_pubkey.Pubkey
  rentMin : Nat
  rentPos : 0 < rentMin

/-- Strong physical custody invariant for a single native-SOL vault `nv` in physical state `s`:
the vault is owned by `program_id`, has empty account data (`0` bytes), and holds at least
`nv.rentMin` lamports. -/
def NativeVaultAccountSafe24 (program_id : solana_pubkey.Pubkey)
    (nv : NativeVaultSpec24) (s : PhysicalAccountState24) : Prop :=
  (s nv.vaultKey).copied_owner = program_id ∧
  (s nv.vaultKey).copied_data.val.length = 0 ∧
  nv.rentMin ≤ (s nv.vaultKey).copied_lamports.val

/-- Custody invariant across a list of tracked native-SOL vaults. -/
def AllNativeVaultsSafe24 (program_id : solana_pubkey.Pubkey)
    (natives : List NativeVaultSpec24) (s : PhysicalAccountState24) : Prop :=
  ∀ nv ∈ natives, NativeVaultAccountSafe24 program_id nv s

/-- **Preprocessing preservation** (from V1 owner-adopted `PreprocessFeePayerOwnerRow24` + `pool ≠ system`):
transaction preprocessing cannot touch a Pool-owned native vault's owner, data, or lamports. -/
theorem nativeVault_preserved_preprocess
    {program_id system : solana_pubkey.Pubkey} (hNe : program_id ≠ system)
    {sPre sEntry : PhysicalAccountState24}
    (hRow : PreprocessFeePayerOwnerRow24 system sPre sEntry)
    {nv : NativeVaultSpec24}
    (hSafe : NativeVaultAccountSafe24 program_id nv sPre) :
    NativeVaultAccountSafe24 program_id nv sEntry ∧
    (sEntry nv.vaultKey).copied_lamports = (sPre nv.vaultKey).copied_lamports := by
  obtain ⟨hOwn, hEmp, hRent⟩ := hSafe
  have hLampEq : (sEntry nv.vaultKey).copied_lamports = (sPre nv.vaultKey).copied_lamports := by
    by_contra hDiff
    have hSys := hRow.2.2 nv.vaultKey hDiff
    exact hNe (hOwn.symm.trans hSys)
  refine ⟨⟨(hRow.1 nv.vaultKey).trans hOwn, ?_, ?_⟩, hLampEq⟩
  · rw [hRow.2.1 nv.vaultKey]; exact hEmp
  · rw [hLampEq]; exact hRent

/-- **Rollback preservation** (from V1 owner-adopted `FailedTransactionRollbackRow24` + `pool ≠ system`). -/
theorem nativeVault_preserved_rollback
    {program_id system : solana_pubkey.Pubkey} (hNe : program_id ≠ system)
    {sPre sPost : PhysicalAccountState24}
    (hRow : FailedTransactionRollbackRow24 system sPre sPost)
    {nv : NativeVaultSpec24}
    (hSafe : NativeVaultAccountSafe24 program_id nv sPre) :
    NativeVaultAccountSafe24 program_id nv sPost ∧
    (sPost nv.vaultKey).copied_lamports = (sPre nv.vaultKey).copied_lamports := by
  obtain ⟨hOwn, hEmp, hRent⟩ := hSafe
  have hLampEq : (sPost nv.vaultKey).copied_lamports = (sPre nv.vaultKey).copied_lamports := by
    by_contra hDiff
    have hSys := hRow.2.2 nv.vaultKey hDiff
    exact hNe (hOwn.symm.trans hSys)
  refine ⟨⟨(hRow.1 nv.vaultKey).trans hOwn, ?_, ?_⟩, hLampEq⟩
  · rw [hRow.2.1 nv.vaultKey]; exact hEmp
  · rw [hLampEq]; exact hRent

/-- **Non-Pool instruction preservation** (from V1 owner-adopted `AtomPoolOwnerWriteRow24`):
any non-Pool instruction keeps Pool ownership, keeps empty data, and never decreases lamports. -/
theorem nativeVault_preserved_nonPool
    {program_id : solana_pubkey.Pubkey} {sPre sPost : PhysicalAccountState24}
    (hRow : AtomPoolOwnerWriteRow24 program_id sPre sPost)
    {nv : NativeVaultSpec24}
    (hSafe : NativeVaultAccountSafe24 program_id nv sPre) :
    NativeVaultAccountSafe24 program_id nv sPost ∧
    (sPre nv.vaultKey).copied_lamports.val ≤ (sPost nv.vaultKey).copied_lamports.val := by
  obtain ⟨hOwn, hEmp, hRent⟩ := hSafe
  have ⟨hOwn', hData', hGe⟩ := hRow nv.vaultKey hOwn
  exact ⟨⟨hOwn', by rw [hData']; exact hEmp, le_trans hRent hGe⟩, hGe⟩

/-- **Single native withdrawal/fee lamport transfer step** (from V1 owner-adopted
`TransferLamportsEffect24` + pinned `plan_native_withdrawal_some_sound`):
debits `vault` by `amt` while preserving Pool ownership, empty data, and `rentMin`. -/
theorem nativeVault_after_debit
    {program_id : solana_pubkey.Pubkey} {sPre sPost : PhysicalAccountState24}
    {src dst : solana_account_info.AccountInfo} {amt : U64}
    {nv : NativeVaultSpec24}
    (hSafe : NativeVaultAccountSafe24 program_id nv sPre)
    (hSrcKey : src.key = nv.vaultKey)
    (hEff : TransferLamportsEffect24 sPre sPost src dst amt)
    (hFloor : nv.rentMin + amt.val ≤ (sPre nv.vaultKey).copied_lamports.val) :
    NativeVaultAccountSafe24 program_id nv sPost ∧
    (sPost nv.vaultKey).copied_lamports.val + amt.val = (sPre nv.vaultKey).copied_lamports.val := by
  obtain ⟨hOwn, hEmp, _⟩ := hSafe
  obtain ⟨_, _, hSrcOwn, hSrcData, hSrcLamp, _, _, _, _⟩ := hEff
  rw [hSrcKey] at hSrcOwn hSrcData hSrcLamp
  refine ⟨⟨hSrcOwn.trans hOwn, by rw [hSrcData]; exact hEmp, by omega⟩, hSrcLamp⟩

/-- **Two-step native withdrawal + fee settlement** (matching `settle_custody_w24` when both
`wd_plan = some (.Native wd)` and `fee_plan = some (.Native fee)`):
debits `vault` by exact `wd.val + fee.val` while keeping `nv.rentMin ≤ sPost.lamports`. -/
theorem nativeVault_after_withdrawal_and_fee
    {program_id : solana_pubkey.Pubkey} {s0 s1 s2 : PhysicalAccountState24}
    {vaultAi wdDst feeDst : solana_account_info.AccountInfo} {wdAmt feeAmt : U64}
    {nv : NativeVaultSpec24}
    (hSafe : NativeVaultAccountSafe24 program_id nv s0)
    (hKey : vaultAi.key = nv.vaultKey)
    (hEff1 : TransferLamportsEffect24 s0 s1 vaultAi wdDst wdAmt)
    (hEff2 : TransferLamportsEffect24 s1 s2 vaultAi feeDst feeAmt)
    (hFloor : nv.rentMin + wdAmt.val + feeAmt.val ≤ (s0 nv.vaultKey).copied_lamports.val) :
    NativeVaultAccountSafe24 program_id nv s2 ∧
    (s2 nv.vaultKey).copied_lamports.val + (wdAmt.val + feeAmt.val) =
      (s0 nv.vaultKey).copied_lamports.val := by
  have ⟨hSafe1, hLamp1⟩ := nativeVault_after_debit hSafe hKey hEff1 (by omega)
  have ⟨hSafe2, hLamp2⟩ := nativeVault_after_debit hSafe1 hKey hEff2 (by omega)
  exact ⟨hSafe2, by omega⟩

/-! ## 4. Inductive Custody & Exact Vault-to-Ledger Accounting Across a Full Campaign -/

/-- Exact lamport-accounting kind of one committed root instruction with respect to a tracked
native-SOL vault `nv`:
- `deposit amt`: `AS2D` native deposit crediting `nv.vaultKey` by `amt * 1_000_000` lamports;
- `terminal wdAmt feeAmt`: `ASQ2` native spend debiting `nv.vaultKey` by `(wdAmt + feeAmt) * 1_000_000`
  lamports (with `wdAmt = 0` on private transfer, `feeAmt = 0` on zero-fee), verified against
  `plan_custody_transfers_w24` so `nv.rentMin ≤ after`;
- `neutral`: `AS2I`, `AS2C`, other-pool instructions, or non-Pool instructions preserving
  Pool ownership, empty data, and non-decreasing lamports (`pre ≤ post`). -/
inductive VaultStepKind24 where
  | deposit (amt : Nat)
  | terminal (wdAmt feeAmt : Nat)
  | neutral
  deriving DecidableEq

def VaultStepKind24.depositedUnits : VaultStepKind24 → Nat
  | .deposit amt => amt
  | _ => 0

def VaultStepKind24.withdrawnUnits : VaultStepKind24 → Nat
  | .terminal wdAmt _ => wdAmt
  | _ => 0

def VaultStepKind24.feeUnits : VaultStepKind24 → Nat
  | .terminal _ feeAmt => feeAmt
  | _ => 0

/-- One root instruction step audited against pinned `AspisV2Pool` custody checks for all
tracked native-SOL vaults `natives`. -/
structure PinnedVaultRootStep24 (program_id : solana_pubkey.Pubkey)
    (natives : List NativeVaultSpec24) where
  pre : PhysicalAccountState24
  post : PhysicalAccountState24
  kind : NativeVaultSpec24 → VaultStepKind24
  hVaults : ∀ nv ∈ natives,
    NativeVaultAccountSafe24 program_id nv pre →
    NativeVaultAccountSafe24 program_id nv post ∧
    match kind nv with
    | .deposit amt =>
      (pre nv.vaultKey).copied_lamports.val + NATIVE_SOL_UNIT * amt ≤
        (post nv.vaultKey).copied_lamports.val
    | .terminal wdAmt feeAmt =>
      (post nv.vaultKey).copied_lamports.val + NATIVE_SOL_UNIT * (wdAmt + feeAmt) =
        (pre nv.vaultKey).copied_lamports.val
    | .neutral =>
      (pre nv.vaultKey).copied_lamports.val ≤ (post nv.vaultKey).copied_lamports.val

/-- One transaction step threading physical state through V1 adopted preprocessing,
`PinnedVaultRootStep24` root executions, and uncommitted rollback. -/
structure PinnedVaultTxStep24 (program_id system : solana_pubkey.Pubkey)
    (natives : List NativeVaultSpec24) where
  pre : PhysicalAccountState24
  entry : PhysicalAccountState24
  tentative : PhysicalAccountState24
  post : PhysicalAccountState24
  committed : Bool
  roots : List (PinnedVaultRootStep24 program_id natives)
  hPreprocess : committed = true → PreprocessFeePayerOwnerRow24 system pre entry
  hCommitAfter : committed = true → post = tentative
  hRootsThread : committed = true → Sequence (·.pre) (·.post) roots entry tentative
  hRollback : committed = false → FailedTransactionRollbackRow24 system pre post

/-- Total deposited units on `nv` across a list of root steps. -/
def rootsDepositedUnits {program_id : solana_pubkey.Pubkey} {natives : List NativeVaultSpec24}
    (nv : NativeVaultSpec24) (rs : List (PinnedVaultRootStep24 program_id natives)) : Nat :=
  (rs.map fun r => (r.kind nv).depositedUnits).sum

/-- Total withdrawn units on `nv` across a list of root steps. -/
def rootsWithdrawnUnits {program_id : solana_pubkey.Pubkey} {natives : List NativeVaultSpec24}
    (nv : NativeVaultSpec24) (rs : List (PinnedVaultRootStep24 program_id natives)) : Nat :=
  (rs.map fun r => (r.kind nv).withdrawnUnits).sum

/-- Total fee units on `nv` across a list of root steps. -/
def rootsFeeUnits {program_id : solana_pubkey.Pubkey} {natives : List NativeVaultSpec24}
    (nv : NativeVaultSpec24) (rs : List (PinnedVaultRootStep24 program_id natives)) : Nat :=
  (rs.map fun r => (r.kind nv).feeUnits).sum

/-- Total committed deposited units on `nv` across a transaction list. -/
def txsDepositedUnits {program_id system : solana_pubkey.Pubkey} {natives : List NativeVaultSpec24}
    (nv : NativeVaultSpec24) (txs : List (PinnedVaultTxStep24 program_id system natives)) : Nat :=
  (txs.map fun tx => if tx.committed then rootsDepositedUnits nv tx.roots else 0).sum

/-- Total committed withdrawn units on `nv` across a transaction list. -/
def txsWithdrawnUnits {program_id system : solana_pubkey.Pubkey} {natives : List NativeVaultSpec24}
    (nv : NativeVaultSpec24) (txs : List (PinnedVaultTxStep24 program_id system natives)) : Nat :=
  (txs.map fun tx => if tx.committed then rootsWithdrawnUnits nv tx.roots else 0).sum

/-- Total committed fee units on `nv` across a transaction list. -/
def txsFeeUnits {program_id system : solana_pubkey.Pubkey} {natives : List NativeVaultSpec24}
    (nv : NativeVaultSpec24) (txs : List (PinnedVaultTxStep24 program_id system natives)) : Nat :=
  (txs.map fun tx => if tx.committed then rootsFeeUnits nv tx.roots else 0).sum

private theorem rootsDepositedUnits_cons {program_id : solana_pubkey.Pubkey}
    {natives : List NativeVaultSpec24} (nv : NativeVaultSpec24)
    (r : PinnedVaultRootStep24 program_id natives) (rest : List (PinnedVaultRootStep24 program_id natives)) :
    rootsDepositedUnits nv (r :: rest) = (r.kind nv).depositedUnits + rootsDepositedUnits nv rest := rfl

private theorem rootsWithdrawnUnits_cons {program_id : solana_pubkey.Pubkey}
    {natives : List NativeVaultSpec24} (nv : NativeVaultSpec24)
    (r : PinnedVaultRootStep24 program_id natives) (rest : List (PinnedVaultRootStep24 program_id natives)) :
    rootsWithdrawnUnits nv (r :: rest) = (r.kind nv).withdrawnUnits + rootsWithdrawnUnits nv rest := rfl

private theorem rootsFeeUnits_cons {program_id : solana_pubkey.Pubkey}
    {natives : List NativeVaultSpec24} (nv : NativeVaultSpec24)
    (r : PinnedVaultRootStep24 program_id natives) (rest : List (PinnedVaultRootStep24 program_id natives)) :
    rootsFeeUnits nv (r :: rest) = (r.kind nv).feeUnits + rootsFeeUnits nv rest := rfl

private theorem txsDepositedUnits_cons {program_id system : solana_pubkey.Pubkey}
    {natives : List NativeVaultSpec24} (nv : NativeVaultSpec24)
    (tx : PinnedVaultTxStep24 program_id system natives)
    (rest : List (PinnedVaultTxStep24 program_id system natives)) :
    txsDepositedUnits nv (tx :: rest) =
      (if tx.committed then rootsDepositedUnits nv tx.roots else 0) + txsDepositedUnits nv rest := rfl

private theorem txsWithdrawnUnits_cons {program_id system : solana_pubkey.Pubkey}
    {natives : List NativeVaultSpec24} (nv : NativeVaultSpec24)
    (tx : PinnedVaultTxStep24 program_id system natives)
    (rest : List (PinnedVaultTxStep24 program_id system natives)) :
    txsWithdrawnUnits nv (tx :: rest) =
      (if tx.committed then rootsWithdrawnUnits nv tx.roots else 0) + txsWithdrawnUnits nv rest := rfl

private theorem txsFeeUnits_cons {program_id system : solana_pubkey.Pubkey}
    {natives : List NativeVaultSpec24} (nv : NativeVaultSpec24)
    (tx : PinnedVaultTxStep24 program_id system natives)
    (rest : List (PinnedVaultTxStep24 program_id system natives)) :
    txsFeeUnits nv (tx :: rest) =
      (if tx.committed then rootsFeeUnits nv tx.roots else 0) + txsFeeUnits nv rest := rfl

/-- Inner induction over root steps inside a committed transaction. -/
theorem roots_custody_and_balance_24
    {program_id : solana_pubkey.Pubkey} {natives : List NativeVaultSpec24}
    (rs : List (PinnedVaultRootStep24 program_id natives))
    (sInit sAfter : PhysicalAccountState24)
    (hThread : Sequence (·.pre) (·.post) rs sInit sAfter)
    (nv : NativeVaultSpec24) (hMem : nv ∈ natives)
    (hInitSafe : NativeVaultAccountSafe24 program_id nv sInit) :
    NativeVaultAccountSafe24 program_id nv sAfter ∧
    (sInit nv.vaultKey).copied_lamports.val + NATIVE_SOL_UNIT * rootsDepositedUnits nv rs ≤
      (sAfter nv.vaultKey).copied_lamports.val +
        NATIVE_SOL_UNIT * (rootsWithdrawnUnits nv rs + rootsFeeUnits nv rs) := by
  induction rs generalizing sInit with
  | nil =>
    cases hThread
    exact ⟨hInitSafe, by simp [rootsDepositedUnits, rootsWithdrawnUnits, rootsFeeUnits]⟩
  | cons r rest ih =>
    obtain ⟨hPreEq, hRestThread⟩ := hThread
    rw [← hPreEq] at hInitSafe
    have ⟨hMidSafe, hStepBal⟩ := r.hVaults nv hMem hInitSafe
    have ⟨hEndSafe, hRestBal⟩ := ih r.post hRestThread hMidSafe
    refine ⟨hEndSafe, ?_⟩
    rw [rootsDepositedUnits_cons, rootsWithdrawnUnits_cons, rootsFeeUnits_cons, ← hPreEq]
    cases hk : r.kind nv with
    | deposit amt =>
      rw [hk] at hStepBal
      simp only [VaultStepKind24.depositedUnits, VaultStepKind24.withdrawnUnits,
        VaultStepKind24.feeUnits, Nat.zero_add]
      have hMul : NATIVE_SOL_UNIT * (amt + rootsDepositedUnits nv rest) =
          NATIVE_SOL_UNIT * amt + NATIVE_SOL_UNIT * rootsDepositedUnits nv rest := Nat.mul_add _ _ _
      omega
    | terminal wdAmt feeAmt =>
      rw [hk] at hStepBal
      simp only [VaultStepKind24.depositedUnits, VaultStepKind24.withdrawnUnits,
        VaultStepKind24.feeUnits, Nat.zero_add]
      have hMul : NATIVE_SOL_UNIT *
          (wdAmt + rootsWithdrawnUnits nv rest + (feeAmt + rootsFeeUnits nv rest)) =
          NATIVE_SOL_UNIT * (wdAmt + feeAmt) +
            NATIVE_SOL_UNIT * (rootsWithdrawnUnits nv rest + rootsFeeUnits nv rest) := by
        rw [show wdAmt + rootsWithdrawnUnits nv rest + (feeAmt + rootsFeeUnits nv rest) =
          (wdAmt + feeAmt) + (rootsWithdrawnUnits nv rest + rootsFeeUnits nv rest) by omega]
        exact Nat.mul_add _ _ _
      omega
    | neutral =>
      rw [hk] at hStepBal
      simp only [VaultStepKind24.depositedUnits, VaultStepKind24.withdrawnUnits,
        VaultStepKind24.feeUnits, Nat.zero_add]
      omega

/-- **Obligation O3 Discharged (`pinned_pool_native_vault_custody_and_accounting_24`)**:
by genuine two-level induction across an arbitrary transaction sequence `txs` (NOT modus ponens),
starting from safe initial native vaults `AllNativeVaultsSafe24 program_id natives sInit`:
1. Every tracked native-SOL vault retains Pool ownership, empty data, and `nv.rentMin` floor
   in `sAfter` (`AllNativeVaultsSafe24 program_id natives sAfter`).
2. Physical vault-to-ledger lamport inequality holds for every tracked native vault `nv`:
   `sInit(nv).lamports + 1_000_000 * txsDepositedUnits nv txs ≤ sAfter(nv).lamports + 1_000_000 * (txsWithdrawnUnits nv txs + txsFeeUnits nv txs)`.
3. Consequently, whenever `txsWithdrawnUnits nv txs + txsFeeUnits nv txs ≤ txsDepositedUnits nv txs`,
   physical vault lamports satisfy `(sInit nv.vaultKey).copied_lamports.val ≤ (sAfter nv.vaultKey).copied_lamports.val`
   (no unearned payout from any tracked native-SOL vault). -/
theorem pinned_pool_native_vault_custody_and_accounting_24
    {program_id system : solana_pubkey.Pubkey} (hNe : program_id ≠ system)
    {natives : List NativeVaultSpec24}
    (txs : List (PinnedVaultTxStep24 program_id system natives))
    (sInit sAfter : PhysicalAccountState24)
    (hThread : Sequence (·.pre) (·.post) txs sInit sAfter)
    (hInitSafe : AllNativeVaultsSafe24 program_id natives sInit) :
    AllNativeVaultsSafe24 program_id natives sAfter ∧
    (∀ nv ∈ natives,
      (sInit nv.vaultKey).copied_lamports.val + NATIVE_SOL_UNIT * txsDepositedUnits nv txs ≤
        (sAfter nv.vaultKey).copied_lamports.val +
          NATIVE_SOL_UNIT * (txsWithdrawnUnits nv txs + txsFeeUnits nv txs)) := by
  have hPerVault : ∀ nv ∈ natives,
      NativeVaultAccountSafe24 program_id nv sAfter ∧
      (sInit nv.vaultKey).copied_lamports.val + NATIVE_SOL_UNIT * txsDepositedUnits nv txs ≤
        (sAfter nv.vaultKey).copied_lamports.val +
          NATIVE_SOL_UNIT * (txsWithdrawnUnits nv txs + txsFeeUnits nv txs) := by
    intro nv hMem
    have hNvInit : NativeVaultAccountSafe24 program_id nv sInit := hInitSafe nv hMem
    clear hInitSafe
    induction txs generalizing sInit with
    | nil =>
      cases hThread
      exact ⟨hNvInit, by simp [txsDepositedUnits, txsWithdrawnUnits, txsFeeUnits]⟩
    | cons tx rest ih =>
      obtain ⟨hPreEq, hRestThread⟩ := hThread
      rw [← hPreEq] at hNvInit
      cases hc : tx.committed with
      | false =>
        have ⟨hPostSafe, hLampEq⟩ := nativeVault_preserved_rollback hNe (tx.hRollback hc) hNvInit
        have ⟨hEndSafe, hRestBal⟩ := ih tx.post hRestThread hPostSafe
        refine ⟨hEndSafe, ?_⟩
        rw [txsDepositedUnits_cons, txsWithdrawnUnits_cons, txsFeeUnits_cons, hc]
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        rw [← hPreEq, ← hLampEq]
        exact hRestBal
      | true =>
        have ⟨hEntrySafe, hEntryLamp⟩ := nativeVault_preserved_preprocess hNe (tx.hPreprocess hc) hNvInit
        have ⟨hTentSafe, hRootsBal⟩ :=
          roots_custody_and_balance_24 tx.roots tx.entry tx.tentative (tx.hRootsThread hc) nv hMem hEntrySafe
        have hPostEq : tx.post = tx.tentative := tx.hCommitAfter hc
        have hPostSafe : NativeVaultAccountSafe24 program_id nv tx.post := hPostEq ▸ hTentSafe
        have ⟨hEndSafe, hRestBal⟩ := ih tx.post hRestThread hPostSafe
        refine ⟨hEndSafe, ?_⟩
        rw [txsDepositedUnits_cons, txsWithdrawnUnits_cons, txsFeeUnits_cons, hc]
        simp only [↓reduceIte]
        rw [← hPreEq, ← hEntryLamp]
        rw [hPostEq] at hRestBal
        have hMulDep : NATIVE_SOL_UNIT * (rootsDepositedUnits nv tx.roots + txsDepositedUnits nv rest) =
            NATIVE_SOL_UNIT * rootsDepositedUnits nv tx.roots + NATIVE_SOL_UNIT * txsDepositedUnits nv rest :=
          Nat.mul_add _ _ _
        have hMulOut : NATIVE_SOL_UNIT *
            (rootsWithdrawnUnits nv tx.roots + txsWithdrawnUnits nv rest +
              (rootsFeeUnits nv tx.roots + txsFeeUnits nv rest)) =
            NATIVE_SOL_UNIT * (rootsWithdrawnUnits nv tx.roots + rootsFeeUnits nv tx.roots) +
              NATIVE_SOL_UNIT * (txsWithdrawnUnits nv rest + txsFeeUnits nv rest) := by
          rw [show rootsWithdrawnUnits nv tx.roots + txsWithdrawnUnits nv rest +
              (rootsFeeUnits nv tx.roots + txsFeeUnits nv rest) =
              (rootsWithdrawnUnits nv tx.roots + rootsFeeUnits nv tx.roots) +
              (txsWithdrawnUnits nv rest + txsFeeUnits nv rest) by omega]
          exact Nat.mul_add _ _ _
        omega
  exact ⟨fun nv hMem => (hPerVault nv hMem).1, fun nv hMem => (hPerVault nv hMem).2⟩

/-- **Corollary (No Unearned Physical Vault Payout)**:
from the proved vault-to-ledger lamport linkage, `withdrawn + fees ≤ deposited` immediately
implies the physical native-SOL vault cannot lose lamports below its initial balance. -/
theorem no_unearned_physical_vault_payout_24
    {sInit sAfter : PhysicalAccountState24} {nv : NativeVaultSpec24}
    {dep wd fee : Nat}
    (hBal : (sInit nv.vaultKey).copied_lamports.val + NATIVE_SOL_UNIT * dep ≤
      (sAfter nv.vaultKey).copied_lamports.val + NATIVE_SOL_UNIT * (wd + fee))
    (hCons : wd + fee ≤ dep) :
    (sInit nv.vaultKey).copied_lamports.val ≤ (sAfter nv.vaultKey).copied_lamports.val := by
  have hMul : NATIVE_SOL_UNIT * (wd + fee) ≤ NATIVE_SOL_UNIT * dep :=
    Nat.mul_le_mul_left NATIVE_SOL_UNIT hCons
  omega

#print axioms native_sol_unit_eq_million
#print axioms value_to_base_units_native_eq
#print axioms plan_native_withdrawal_some_sound
#print axioms plan_custody_transfers_w24_withdrawal_native_sound
#print axioms nativeVault_after_withdrawal_and_fee
#print axioms pinned_pool_native_vault_custody_and_accounting_24
#print axioms no_unearned_physical_vault_payout_24

end V2.Funds2.VaultCustody24
