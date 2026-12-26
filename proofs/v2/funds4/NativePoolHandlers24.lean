import AspisV2Pool.Funs
import funds2.RuntimeRows24
import funds2.MarkerUniqueness24
import funds2.VaultCustody24
import funds3.WholeDispatch24
import funds4.AdaptiveCpiBridge24

/-!
# Pinned Native-SOL Pool Handler Unfolding and `WholeProcessorRoot24` Refinement (`NativePoolHandlers24`)

Closes Item 2 of `gm-v2funds4` directly against pinned `AspisV2Pool/Funs.lean` (`19acebaa...`):

1. **Exact Account-Size Disjointness (Automatic S2 Marker Preservation & Vault Write Disjointness)**:
   - Proves `LANE_ACCOUNT_24_BYTES = 928`, `PAGE_ONE_ROOT_PREFIX_24 = 104`,
     `PAGE_TWO_ROOT_PREFIX_24 = 144`, `CHECKPOINT_ACCOUNT_24_BYTES = 200`,
     `POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES = 384`, and `PAGE_FILLED_OFFSET = 56` (`stop = 58`).
   - Proves `write_gt48_preserves_markerOccupied` and `write_pos_preserves_nativeVault`: EVERY
     `write_account_data_v1` to a master (`384`), lane (`928`), checkpoint (`200`), or root page
     (`≥ 58`) automatically preserves `MarkerOccupied24` across ALL keys (`48 < stop`) and
     `NativeVaultAccountSafe24` across ALL native vaults (`0 < stop`), with zero extra disjointness
     assumptions.
2. **Unfolded Native-SOL `ASQ2` Custody Planning & Settlement**:
   - `plan_custody_transfers_w24_private_transfer_native_sound`: unfolds pinned
     `pair_forest_w24.plan_custody_transfers_w24` on `.PrivateTransfer` (`is_native = true`),
     covering both zero-fee `(none, none)` and nonzero-fee `(none, some (.Native feePlan))`.
   - `settle_custody_w24_native_sound`: unfolds pinned `pair_forest_w24.settle_custody_w24` across
     all 4 native-SOL `(wd_plan, fee_plan)` combinations, deriving exact vault debits, safety of
     all tracked native vaults, and S2 marker preservation via `TransferLamportsEffect24`.
3. **Unfolded Native-SOL `AS2D` Deposit Planning, Settlement & Account Writes**:
   - `plan_native_deposit_transfer_sound` (`vault.plan_native_deposit_transfer_from_identity_v1`),
   - `adjust_deposit_transfer_plan_native_preserves_vault` (`pair_forest_w24.adjust_deposit_transfer_plan_24`),
   - `validate_exact_native_deposit_delta_sound` (`vault.validate_exact_native_deposit_delta_v1`),
   - `settle_deposit_transfer_native_sound` (`pair_forest_w24.settle_deposit_transfer_24` via
     V1 owner-adopted `SignedCopyCpiReadbackRow24` and `AtomPoolOwnerWriteRow24`),
   - `write_root_page_24_preserves_markers_and_vaults` (all 3 `RootPageWrite24` constructors),
   - `write_deposit_accounts_24_unfold_and_preserve`.
4. **Unfolded `AS2I`, `AS2C`, and `ASQ2` Account Writes (S1-post & S2 Discharged)**:
   - `write_initialize_accounts_24_unfold_and_preserve` (1 master + 8 lanes),
   - `write_checkpoint_accounts_24_unfold_and_preserve` (checkpoint + master),
   - `write_terminal_state_w24_s1_s2_and_vaults` (proves the exact 48-byte `ASNF24V1 || nf_bytes`
     image construction inside pinned `write_terminal_state_w24`, derives S1-post `MarkerOccupied24`,
     derives S2 preservation using `¬ MarkerOccupied24 pre marker.key` from
     `prepare_marker_account_24_sound`, and derives native-vault preservation).
5. **Refined Whole-Processor Trace (`RefinedProcessorRoot24` → `WholeProcessorRoot24`)**:
   - Couples `hDispatched` to the ACTUAL `(accounts, ix)` of each root instruction via
     `process_instruction_complete_dispatch` + `dispatch_pool_instruction_v1_exact`, and **derives**
     `WholeProcessorRoot24.{hDispatched, hMarker, hVaults}` as proved theorems from the unfolded
     handlers above.
   - Isolates and names the three remaining physical-layer open premises:
     `EffectLinkOpenPremise` (linking Aeneas stateless `Result` externals to intermediate
     `PhysicalAccountState24` steps), `OtherPoolOrV1FrameOpenPremise` (V1 / other-pool instructions
     sharing `program_id`), and `PhysicalForestDecodeOpenPremise` (`hForestValid` physical
     byte-codec link from `AccountCopyV1.copied_data` to `ForestSnapshot24`).

Zero `sorry`, zero `native_decide`, zero new Lean `axiom` declarations, zero proposed rows.
-/

set_option autoImplicit false

namespace V2.Funds4.NativePoolHandlers24

open scoped Classical
open Aeneas Aeneas.Std Aeneas.Std.Result
open AspisV2Pool
open V2.Funds.DoubleSpend V2.Funds.BoundedCollision V2.Funds.MerkleForest24 V2.Funds.UtxoConservation24
open V2.Funds2.RuntimeRows24 V2.Funds2.MarkerUniqueness24 V2.Funds2.VaultCustody24
open V2.Funds2.CheckpointProvenance24 V2.Funds2.TheoremA5V2Pin2
open V2.Funds3.Poseidon24Match V2.Funds3.WholeDispatch24

/-! ## 1. Exact Account-Size Constants & Automatic Write-Disjointness Lemmas -/

private theorem usize_mul_eq_ok (x y z : Usize) (h : x.val * y.val = z.val) :
    (x * y : Result Usize) = Result.ok z := by
  have hmax : x.val * y.val ≤ Usize.max := by scalar_tac
  have hspec := Usize.mul_spec (x := x) (y := y) hmax
  cases hx : (x * y : Result Usize).match with
  | ok w =>
    have hw : (x * y : Result Usize) = Result.ok w := Result.match.isOk.mp hx
    rw [hw, WP.spec_ok] at hspec
    have hEq : w = z := UScalar.eq_of_val_eq (by omega)
    rwa [hEq] at hw
  | vis e k =>
    have hw : (x * y : Result Usize) = Result.vis e k := Result.match.isVis.mp hx
    rw [hw] at hspec; simp at hspec
  | div =>
    have hw : (x * y : Result Usize) = Result.div := Result.match.isDiv.mp hx
    rw [hw] at hspec; simp at hspec

theorem tree_state_24_bytes_eq :
    aspis_statement.pool_v1.f5w24_types.TREE_STATE_24_BYTES = .ok 848#usize := by
  unfold aspis_statement.pool_v1.f5w24_types.TREE_STATE_24_BYTES
    aspis_statement.pool_v1.f5w24_types.TREE_DEPTH_24
    aspis_statement.poseidon24.POSEIDON24_DIGEST_BYTES
  rw [usize_add_eq_ok 1#usize 20#usize 21#usize (by decide), bind_ok]
  rw [usize_mul_eq_ok 40#usize 21#usize 840#usize (by decide), bind_ok]
  exact usize_add_eq_ok 8#usize 840#usize 848#usize (by decide)

theorem lane_account_24_bytes_eq :
    aspis_statement.pool_v1.f5w24_types.LANE_ACCOUNT_24_BYTES = .ok 928#usize := by
  unfold aspis_statement.pool_v1.f5w24_types.LANE_ACCOUNT_24_BYTES
    aspis_statement.pool_v1.f5w24_types.LANE_HEADER_24_BYTES
  rw [tree_state_24_bytes_eq, bind_ok]
  exact usize_add_eq_ok 80#usize 848#usize 928#usize (by decide)

theorem page_one_root_prefix_24_eq :
    pair_forest_w24.PAGE_ONE_ROOT_PREFIX_24 = .ok 104#usize := by
  unfold pair_forest_w24.PAGE_ONE_ROOT_PREFIX_24 pair_forest_w24.PAGE_ROOTS_OFFSET
    aspis_statement.pool_v1.f5w24_types.ROOT_PAGE_24_HEADER_BYTES
    aspis_statement.poseidon24.POSEIDON24_DIGEST_BYTES
  exact usize_add_eq_ok 64#usize 40#usize 104#usize (by decide)

theorem page_two_root_prefix_24_eq :
    pair_forest_w24.PAGE_TWO_ROOT_PREFIX_24 = .ok 144#usize := by
  unfold pair_forest_w24.PAGE_TWO_ROOT_PREFIX_24 pair_forest_w24.PAGE_ROOTS_OFFSET
    aspis_statement.pool_v1.f5w24_types.ROOT_PAGE_24_HEADER_BYTES
    aspis_statement.poseidon24.POSEIDON24_DIGEST_BYTES
  rw [usize_mul_eq_ok 2#usize 40#usize 80#usize (by decide), bind_ok]
  exact usize_add_eq_ok 64#usize 80#usize 144#usize (by decide)

theorem checkpoint_account_24_bytes_eq :
    aspis_statement.pool_v1.f5w24_types.CHECKPOINT_ACCOUNT_24_BYTES = 200#usize := by
  unfold aspis_statement.pool_v1.f5w24_types.CHECKPOINT_ACCOUNT_24_BYTES; rfl

theorem master_account_bytes_eq :
    aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES = 384#usize := by
  unfold aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES; rfl

theorem page_filled_offset_eq :
    pair_forest_w24.PAGE_FILLED_OFFSET = 56#usize := by
  unfold pair_forest_w24.PAGE_FILLED_OFFSET; rfl

/-- **Automatic S2 Marker Preservation for Non-Marker Writes (`write_gt48_preserves_markerOccupied`)**:
any `WriteAccountDataEffect24` whose end offset satisfies `48 < stop.val` targets an account with
data length `≥ stop.val > 48`. Since every occupied marker has data length `= 48`, the written
account is automatically disjoint from every occupied marker `k`. Zero extra disjointness premises. -/
theorem write_gt48_preserves_markerOccupied
    {program_id : solana_pubkey.Pubkey} {sPre sPost : PhysicalAccountState24}
    {ai : solana_account_info.AccountInfo} {start stop : Usize} {bytes : Slice U8}
    (hGt : 48 < stop.val)
    (hEff : WriteAccountDataEffect24 sPre sPost ai start stop bytes)
    {k : solana_pubkey.Pubkey} (hOcc : MarkerOccupied24 program_id sPre k) :
    MarkerOccupied24 program_id sPost k := by
  have hNe : k ≠ ai.key := by
    intro hEq
    have hStopLe : stop.val ≤ (sPre ai.key).copied_data.val.length := hEff.2.1
    rw [← hEq] at hStopLe
    have hLen48 : (sPre k).copied_data.val.length = 48 := hOcc.2.1
    omega
  exact markerOccupied_preserved_other_write hEff hNe hOcc

/-- **Automatic Native-Vault Write Disjointness (`write_pos_preserves_nativeVault`)**:
any `WriteAccountDataEffect24` with `0 < stop.val` targets an account with data length `≥ 1`.
Since every safe native-SOL vault has data length `0`, the written account is automatically
disjoint from every tracked native-SOL vault `nv`. Zero extra disjointness premises. -/
theorem write_pos_preserves_nativeVault
    {program_id : solana_pubkey.Pubkey} {sPre sPost : PhysicalAccountState24}
    {ai : solana_account_info.AccountInfo} {start stop : Usize} {bytes : Slice U8}
    (hPos : 0 < stop.val)
    (hEff : WriteAccountDataEffect24 sPre sPost ai start stop bytes)
    {nv : NativeVaultSpec24} (hSafe : NativeVaultAccountSafe24 program_id nv sPre) :
    NativeVaultAccountSafe24 program_id nv sPost ∧
    (sPost nv.vaultKey).copied_lamports = (sPre nv.vaultKey).copied_lamports := by
  have hNe : nv.vaultKey ≠ ai.key := by
    intro hEq
    have hStopLe : stop.val ≤ (sPre ai.key).copied_data.val.length := hEff.2.1
    rw [← hEq] at hStopLe
    have hLen0 : (sPre nv.vaultKey).copied_data.val.length = 0 := hSafe.2.1
    omega
  have hSame := hEff.2.2.2.2.2.2 nv.vaultKey hNe
  exact ⟨by unfold NativeVaultAccountSafe24 at *; rwa [hSame], by rw [hSame]⟩

/-- Any `TransferLamportsEffect24` preserves `NativeVaultAccountSafe24` and non-decreasing lamports
for every tracked native vault `nv` distinct from the transfer source `src.key` (whether `nv` is
the destination, which receives lamports, or an unrelated account, which is untouched). -/
theorem transfer_lamports_preserves_other_nativeVault
    {program_id : solana_pubkey.Pubkey} {sPre sPost : PhysicalAccountState24}
    {src dst : solana_account_info.AccountInfo} {amt : U64}
    (hEff : TransferLamportsEffect24 sPre sPost src dst amt)
    {nv : NativeVaultSpec24} (hNeSrc : nv.vaultKey ≠ src.key)
    (hSafe : NativeVaultAccountSafe24 program_id nv sPre) :
    NativeVaultAccountSafe24 program_id nv sPost ∧
    (sPre nv.vaultKey).copied_lamports.val ≤ (sPost nv.vaultKey).copied_lamports.val := by
  obtain ⟨_, _, _, _, _, hDstOwn, hDstData, hDstLamp, hFrame⟩ := hEff
  obtain ⟨hOwn, hEmp, hRent⟩ := hSafe
  by_cases hDst : nv.vaultKey = dst.key
  · unfold NativeVaultAccountSafe24
    rw [hDst] at hOwn hEmp hRent ⊢
    refine ⟨⟨hDstOwn.trans hOwn, by rw [hDstData]; exact hEmp, by omega⟩, by omega⟩
  · have hSame := hFrame nv.vaultKey hNeSrc hDst
    exact ⟨⟨by rw [hSame]; exact hOwn, by rw [hSame]; exact hEmp, by rw [hSame]; exact hRent⟩,
      by rw [hSame]⟩

private theorem u64_checked_add_eq_some {a b c : U64}
    (h : U64.checked_add a b = some c) :
    c.val = a.val + b.val := by
  have hSpec := U64.checked_add_bv_spec a b
  rw [h] at hSpec
  exact hSpec.2.1

/-! ## 2. Unfolding Pinned `plan_custody_transfers_w24` (`PrivateTransfer`) & `settle_custody_w24` -/

/-- **Pinned `plan_custody_transfers_w24` on Native-SOL `PrivateTransfer`**:
complements `VaultCustody24.plan_custody_transfers_w24_withdrawal_native_sound` by unfolding the
`PaymentPublic24.PrivateTransfer` branch (`is_native = true`):
- When `pt.fee_amount = 0`, returns `(none, none)`.
- When `pt.fee_amount > 0`, returns `(none, some (.Native feePlan))` with
  `accounts[token_start] = vault_acct`, `vault_acct.owner = program_id`, empty vault data,
  `feePlan.vault = vault_acct.key`, `feePlan.amount = pt.fee_amount * 1_000_000`,
  `feePlan.vault_before = cellLamports vault_acct.lamports`,
  `feePlan.vault_after + feePlan.amount = feePlan.vault_before`, and `r0 ≤ feePlan.vault_after`.

Uses **only** V1 owner-adopted `PoolPubkeyEqRow`, `PoolLamportsCarried24`, and `DataIsEmptyLinkRow24`. -/
theorem plan_custody_transfers_w24_private_transfer_native_sound
    {cellBytes : PoolCellBytes24} {cellLamports : PoolCellLamports24}
    (hEq : PoolPubkeyEqRow) (hLamp : PoolLamportsCarried24 cellLamports)
    (hEmpty : DataIsEmptyLinkRow24 cellBytes)
    (program_id : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (master_acct : solana_account_info.AccountInfo)
    (master : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1)
    (req : aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24)
    (pt : aspis_statement.pool_v1.f5w24_types.PrivateTransferPublic24)
    (hPay : req.payment = aspis_statement.pool_v1.f5w24_types.PaymentPublic24.PrivateTransfer pt)
    (token_start : Usize) (vault_hints : vault.VaultBumpHintsV1)
    (rent : solana_rent.Rent)
    (wdOpt feeOpt : Option pair_forest_w24.CustodyPlan24)
    (hPlan : pair_forest_w24.plan_custody_transfers_w24
      program_id accounts master_acct master req token_start vault_hints true rent =
      .ok (.Ok (wdOpt, feeOpt))) :
    wdOpt = none ∧
    (pt.fee_amount = 0#u32 → feeOpt = none) ∧
    (pt.fee_amount > 0#u32 →
      ∃ (vault_acct : solana_account_info.AccountInfo)
        (feePlan : vault.NativeWithdrawalTransferPlanV1),
        Slice.index_usize accounts token_start = .ok vault_acct ∧
        vault_acct.owner = program_id ∧
        (cellBytes vault_acct.data).val.length = 0 ∧
        feeOpt = some (pair_forest_w24.CustodyPlan24.Native feePlan) ∧
        feePlan.vault = vault_acct.key ∧
        feePlan.amount.val = pt.fee_amount.val * NATIVE_SOL_UNIT ∧
        feePlan.vault_before = cellLamports vault_acct.lamports ∧
        feePlan.vault_after.val + feePlan.amount.val = feePlan.vault_before.val ∧
        ∃ r0 : U64,
          solana_rent.Rent.minimum_balance rent 0#usize = .ok r0 ∧
          r0.val ≤ feePlan.vault_after.val) := by
  unfold pair_forest_w24.plan_custody_transfers_w24 at hPlan
  rw [hPay] at hPlan
  unfold pair_forest_w24.is_withdrawal_24 at hPlan
  unfold aspis_statement.pool_v1.f5w24_types.PaymentPublic24.fee_amount at hPlan
  simp only [bind_ok] at hPlan
  by_cases hFeePos : pt.fee_amount > 0#u32
  · simp only [hFeePos, ↓reduceIte, Bool.false_eq_true] at hPlan
    rw [std_bind_eq_ok_iff] at hPlan; obtain ⟨_, _, hPlan⟩ := hPlan
    rw [std_bind_eq_ok_iff] at hPlan; obtain ⟨payout_key, _, hPlan⟩ := hPlan
    rw [result_lift_eq_ok, bind_ok] at hPlan
    rw [std_bind_eq_ok_iff] at hPlan; obtain ⟨vault_acct, hVaultIdx, hPlan⟩ := hPlan
    rw [std_bind_eq_ok_iff] at hPlan; obtain ⟨fee_acct, _, hPlan⟩ := hPlan
    rw [std_bind_eq_ok_iff] at hPlan; obtain ⟨rFee, hrFee, hPlan⟩ := hPlan
    rw [std_bind_eq_ok_iff] at hPlan; obtain ⟨cfFee, hcfFee, hPlan⟩ := hPlan
    cases rFee with
    | Err e =>
      rw [try_branch_err] at hcfFee
      have hcf' : cfFee = .Break (.Err e) := by simpa using hcfFee.symm
      rw [hcf'] at hPlan
      exact False.elim (from_residual_err_ne_ok _ e (wdOpt, feeOpt) hPlan)
    | Ok feePlan =>
      rw [try_branch_ok] at hcfFee
      have hcf' : cfFee = .Continue feePlan := by simpa using hcfFee.symm
      rw [hcf'] at hPlan
      have hPairEq := core.result.Result.Ok.inj (Result.ok_injective hPlan)
      have hWdNone : wdOpt = none := (Prod.mk.inj hPairEq).1.symm
      have hFeeSome : feeOpt = some (pair_forest_w24.CustodyPlan24.Native feePlan) :=
        (Prod.mk.inj hPairEq).2.symm
      have ⟨hOwn, hEmp, _, hKey, _, hAmt, hBef, hSub, r0, hr0, hRent⟩ :=
        plan_native_withdrawal_some_sound hEq hLamp hEmpty
          program_id master_acct.key master.identity vault_acct fee_acct payout_key
          pt.fee_amount vault_hints rent feePlan hrFee
      refine ⟨hWdNone, ?_, ?_⟩
      · intro h0; exfalso; rw [h0] at hFeePos; exact absurd hFeePos (by decide)
      · intro _
        exact ⟨vault_acct, feePlan, hVaultIdx, hOwn, hEmp, hFeeSome, hKey, hAmt, hBef,
          hSub, r0, hr0, hRent⟩
  · simp only [hFeePos, ↓reduceIte] at hPlan
    have hPairEq := core.result.Result.Ok.inj (Result.ok_injective hPlan)
    exact ⟨(Prod.mk.inj hPairEq).1.symm, fun _ => (Prod.mk.inj hPairEq).2.symm,
      fun hPos => absurd hPos hFeePos⟩

/-- **Unfolding Pinned `pair_forest_w24.settle_custody_w24` (Native-SOL Fee Only: `(none, some (.Native feePlan))`)**:
extracts the exact `transfer_lamports_v1 vaultAi feeDst feePlan.amount = .ok (.Ok ())` call. -/
theorem settle_custody_w24_none_native_unfold
    (accounts : Slice solana_account_info.AccountInfo)
    (master_acct : solana_account_info.AccountInfo)
    (token_start : Usize) (withdrawal : Bool)
    (feePlan : vault.NativeWithdrawalTransferPlanV1)
    (hSettle : pair_forest_w24.settle_custody_w24 accounts master_acct token_start withdrawal
      none (some (pair_forest_w24.CustodyPlan24.Native feePlan)) = .ok (.Ok ())) :
    ∃ (vaultAi feeDst : solana_account_info.AccountInfo),
      Slice.index_usize accounts token_start = .ok vaultAi ∧
      Slice.index_usize accounts (if withdrawal then Usize.wrapping_add token_start 2#usize
        else Usize.wrapping_add token_start 1#usize) = .ok feeDst ∧
      account_write.transfer_lamports_v1 vaultAi feeDst feePlan.amount = .ok (.Ok ()) := by
  unfold pair_forest_w24.settle_custody_w24 at hSettle
  cases withdrawal with
  | true =>
    simp only [↓reduceIte, result_lift_eq_ok, bind_ok] at hSettle ⊢
    rw [std_bind_eq_ok_iff] at hSettle; obtain ⟨vaultAi, hV, hSettle⟩ := hSettle
    rw [std_bind_eq_ok_iff] at hSettle; obtain ⟨feeDst, hF, hSettle⟩ := hSettle
    rw [std_bind_eq_ok_iff] at hSettle; obtain ⟨r, hr, hSettle⟩ := hSettle
    rw [std_bind_eq_ok_iff] at hSettle; obtain ⟨cf, hcf, hSettle⟩ := hSettle
    cases r with
    | Err e =>
      rw [try_branch_err] at hcf; rw [show cf = .Break (.Err e) by simpa using hcf.symm] at hSettle
      exact False.elim (from_residual_err_ne_ok _ e () hSettle)
    | Ok u => cases u; exact ⟨vaultAi, feeDst, hV, hF, hr⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, result_lift_eq_ok, bind_ok] at hSettle ⊢
    rw [std_bind_eq_ok_iff] at hSettle; obtain ⟨vaultAi, hV, hSettle⟩ := hSettle
    rw [std_bind_eq_ok_iff] at hSettle; obtain ⟨feeDst, hF, hSettle⟩ := hSettle
    rw [std_bind_eq_ok_iff] at hSettle; obtain ⟨r, hr, hSettle⟩ := hSettle
    rw [std_bind_eq_ok_iff] at hSettle; obtain ⟨cf, hcf, hSettle⟩ := hSettle
    cases r with
    | Err e =>
      rw [try_branch_err] at hcf; rw [show cf = .Break (.Err e) by simpa using hcf.symm] at hSettle
      exact False.elim (from_residual_err_ne_ok _ e () hSettle)
    | Ok u => cases u; exact ⟨vaultAi, feeDst, hV, hF, hr⟩

/-- **Unfolding Pinned `pair_forest_w24.settle_custody_w24` (Native-SOL Withdrawal Only: `(some (.Native wdPlan), none)`)**:
extracts the exact `transfer_lamports_v1 vaultAi wdDst wdPlan.amount = .ok (.Ok ())` call. -/
theorem settle_custody_w24_native_none_unfold
    (accounts : Slice solana_account_info.AccountInfo)
    (master_acct : solana_account_info.AccountInfo)
    (token_start : Usize) (withdrawal : Bool)
    (wdPlan : vault.NativeWithdrawalTransferPlanV1)
    (hSettle : pair_forest_w24.settle_custody_w24 accounts master_acct token_start withdrawal
      (some (pair_forest_w24.CustodyPlan24.Native wdPlan)) none = .ok (.Ok ())) :
    ∃ (vaultAi wdDst : solana_account_info.AccountInfo),
      Slice.index_usize accounts token_start = .ok vaultAi ∧
      Slice.index_usize accounts (Usize.wrapping_add token_start 1#usize) = .ok wdDst ∧
      account_write.transfer_lamports_v1 vaultAi wdDst wdPlan.amount = .ok (.Ok ()) := by
  unfold pair_forest_w24.settle_custody_w24 at hSettle
  rw [std_bind_eq_ok_iff] at hSettle; obtain ⟨vaultAi, hV, hSettle⟩ := hSettle
  rw [result_lift_eq_ok, bind_ok] at hSettle
  rw [std_bind_eq_ok_iff] at hSettle; obtain ⟨wdDst, hW, hSettle⟩ := hSettle
  rw [std_bind_eq_ok_iff] at hSettle; obtain ⟨r, hr, hSettle⟩ := hSettle
  rw [std_bind_eq_ok_iff] at hSettle; obtain ⟨cf, hcf, hSettle⟩ := hSettle
  cases r with
  | Err e =>
    rw [try_branch_err] at hcf; rw [show cf = .Break (.Err e) by simpa using hcf.symm] at hSettle
    exact False.elim (from_residual_err_ne_ok _ e () hSettle)
  | Ok u => cases u; exact ⟨vaultAi, wdDst, hV, hW, hr⟩

/-- **Unfolding Pinned `pair_forest_w24.settle_custody_w24` (Native-SOL Withdrawal + Fee:
`(some (.Native wdPlan), some (.Native feePlan))`)**: extracts both sequential
`transfer_lamports_v1` calls from the same `vaultAi = accounts[token_start]`. -/
theorem settle_custody_w24_native_native_unfold
    (accounts : Slice solana_account_info.AccountInfo)
    (master_acct : solana_account_info.AccountInfo)
    (token_start : Usize) (withdrawal : Bool)
    (wdPlan feePlan : vault.NativeWithdrawalTransferPlanV1)
    (hSettle : pair_forest_w24.settle_custody_w24 accounts master_acct token_start withdrawal
      (some (pair_forest_w24.CustodyPlan24.Native wdPlan))
      (some (pair_forest_w24.CustodyPlan24.Native feePlan)) = .ok (.Ok ())) :
    ∃ (vaultAi wdDst feeDst : solana_account_info.AccountInfo),
      Slice.index_usize accounts token_start = .ok vaultAi ∧
      Slice.index_usize accounts (Usize.wrapping_add token_start 1#usize) = .ok wdDst ∧
      Slice.index_usize accounts (if withdrawal then Usize.wrapping_add token_start 2#usize
        else Usize.wrapping_add token_start 1#usize) = .ok feeDst ∧
      account_write.transfer_lamports_v1 vaultAi wdDst wdPlan.amount = .ok (.Ok ()) ∧
      account_write.transfer_lamports_v1 vaultAi feeDst feePlan.amount = .ok (.Ok ()) := by
  unfold pair_forest_w24.settle_custody_w24 at hSettle
  rw [std_bind_eq_ok_iff] at hSettle; obtain ⟨vaultAi, hV, hSettle⟩ := hSettle
  rw [result_lift_eq_ok, bind_ok] at hSettle
  rw [std_bind_eq_ok_iff] at hSettle; obtain ⟨wdDst, hW, hSettle⟩ := hSettle
  rw [std_bind_eq_ok_iff] at hSettle; obtain ⟨r1, hr1, hSettle⟩ := hSettle
  rw [std_bind_eq_ok_iff] at hSettle; obtain ⟨cf1, hcf1, hSettle⟩ := hSettle
  cases r1 with
  | Err e =>
    rw [try_branch_err] at hcf1; rw [show cf1 = .Break (.Err e) by simpa using hcf1.symm] at hSettle
    exact False.elim (from_residual_err_ne_ok _ e () hSettle)
  | Ok u1 =>
    cases u1
    rw [try_branch_ok] at hcf1; rw [show cf1 = .Continue () by simpa using hcf1.symm] at hSettle
    cases withdrawal with
    | true =>
      simp only [↓reduceIte, result_lift_eq_ok, bind_ok] at hSettle ⊢
      rw [std_bind_eq_ok_iff] at hSettle; obtain ⟨feeDst, hF, hSettle⟩ := hSettle
      rw [std_bind_eq_ok_iff] at hSettle; obtain ⟨r2, hr2, hSettle⟩ := hSettle
      rw [std_bind_eq_ok_iff] at hSettle; obtain ⟨cf2, hcf2, hSettle⟩ := hSettle
      cases r2 with
      | Err e =>
        rw [try_branch_err] at hcf2; rw [show cf2 = .Break (.Err e) by simpa using hcf2.symm] at hSettle
        exact False.elim (from_residual_err_ne_ok _ e () hSettle)
      | Ok u2 => cases u2; exact ⟨vaultAi, wdDst, feeDst, hV, hW, hF, hr1, hr2⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] at hSettle ⊢
      rw [std_bind_eq_ok_iff] at hSettle; obtain ⟨feeDst, hF, hSettle⟩ := hSettle
      rw [std_bind_eq_ok_iff] at hSettle; obtain ⟨r2, hr2, hSettle⟩ := hSettle
      rw [std_bind_eq_ok_iff] at hSettle; obtain ⟨cf2, hcf2, hSettle⟩ := hSettle
      cases r2 with
      | Err e =>
        rw [try_branch_err] at hcf2; rw [show cf2 = .Break (.Err e) by simpa using hcf2.symm] at hSettle
        exact False.elim (from_residual_err_ne_ok _ e () hSettle)
      | Ok u2 => cases u2; exact ⟨vaultAi, wdDst, feeDst, hV, hW, hF, hr1, hr2⟩

/-- **Named Open Premise (`EffectLinkOpenPremise` — Custody Settlement)**:
links the pure Aeneas `Result` return of `settle_custody_w24` to its concrete physical
`TransferLamportsEffect24` step(s) on `PhysicalAccountState24`, because Aeneas models
`account_write.transfer_lamports_v1` as a stateless `Result` axiom. -/
def SettleCustodyNativeEffectLink24
    (accounts : Slice solana_account_info.AccountInfo) (token_start : Usize) (withdrawal : Bool)
    (wdOpt feeOpt : Option pair_forest_w24.CustodyPlan24)
    (sPre sPost : PhysicalAccountState24) : Prop :=
  match wdOpt, feeOpt with
  | none, none => sPost = sPre
  | none, some (pair_forest_w24.CustodyPlan24.Native feePlan) =>
      ∃ vaultAi feeDst,
        Slice.index_usize accounts token_start = .ok vaultAi ∧
        Slice.index_usize accounts (if withdrawal then Usize.wrapping_add token_start 2#usize
          else Usize.wrapping_add token_start 1#usize) = .ok feeDst ∧
        TransferLamportsEffect24 sPre sPost vaultAi feeDst feePlan.amount
  | some (pair_forest_w24.CustodyPlan24.Native wdPlan), none =>
      ∃ vaultAi wdDst,
        Slice.index_usize accounts token_start = .ok vaultAi ∧
        Slice.index_usize accounts (Usize.wrapping_add token_start 1#usize) = .ok wdDst ∧
        TransferLamportsEffect24 sPre sPost vaultAi wdDst wdPlan.amount
  | some (pair_forest_w24.CustodyPlan24.Native wdPlan),
    some (pair_forest_w24.CustodyPlan24.Native feePlan) =>
      ∃ vaultAi wdDst feeDst sMid,
        Slice.index_usize accounts token_start = .ok vaultAi ∧
        Slice.index_usize accounts (Usize.wrapping_add token_start 1#usize) = .ok wdDst ∧
        Slice.index_usize accounts (if withdrawal then Usize.wrapping_add token_start 2#usize
          else Usize.wrapping_add token_start 1#usize) = .ok feeDst ∧
        TransferLamportsEffect24 sPre sMid vaultAi wdDst wdPlan.amount ∧
        TransferLamportsEffect24 sMid sPost vaultAi feeDst feePlan.amount
  | _, _ => False

/-- **Unified Native-SOL `ASQ2` Custody-Settlement Soundness**:
from pinned `plan_custody_transfers_w24` + `settle_custody_w24` + `ClusterRentMinRow24` +
`SettleCustodyNativeEffectLink24`, derives BOTH:
1. Exact vault safety and exact debit `(sPost nv.vaultKey).lamports + 1_000_000 * (wd + fee) = (sPre nv.vaultKey).lamports`
   for the target vault `nv`, AND safety + non-decreasing lamports for EVERY other tracked vault `nv' ≠ nv`
   (when `nv'.vaultKey ≠ nv.vaultKey`), AND
2. S2 marker preservation across ALL keys `k`. -/
theorem settle_custody_w24_native_sound
    {program_id : solana_pubkey.Pubkey}
    {cellBytes : PoolCellBytes24} {cellLamports : PoolCellLamports24}
    (hEq : PoolPubkeyEqRow) (hLamp : PoolLamportsCarried24 cellLamports)
    (hEmpty : DataIsEmptyLinkRow24 cellBytes)
    (rent : solana_rent.Rent)
    {natives : List NativeVaultSpec24} {nv : NativeVaultSpec24}
    (hRentRow : ClusterRentMinRow24 rent nv.rentMin)
    (hRentZeroPos : ∀ r0, solana_rent.Rent.minimum_balance rent 0#usize = .ok r0 → 1 ≤ r0.val)
    (hDistinctVaultKeys : ∀ nv' ∈ natives, nv' ≠ nv → nv'.vaultKey ≠ nv.vaultKey)
    (accounts : Slice solana_account_info.AccountInfo)
    (master_acct : solana_account_info.AccountInfo)
    (master : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1)
    (req : aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24)
    (token_start : Usize) (vault_hints : vault.VaultBumpHintsV1)
    (wdOpt feeOpt : Option pair_forest_w24.CustodyPlan24)
    (sPre sPost : PhysicalAccountState24)
    (hVaultMatch : ∀ vaultAi, Slice.index_usize accounts token_start = .ok vaultAi →
      vaultAi.key = nv.vaultKey ∧
      AccountMatchesState24 cellBytes cellLamports sPre vaultAi)
    (hPlan : pair_forest_w24.plan_custody_transfers_w24
      program_id accounts master_acct master req token_start vault_hints true rent =
      .ok (.Ok (wdOpt, feeOpt)))
    (hEffLink : SettleCustodyNativeEffectLink24 accounts token_start
      (match req.payment with | .Withdrawal _ => true | .PrivateTransfer _ => false)
      wdOpt feeOpt sPre sPost) :
    let wdUnits := match req.payment with | .Withdrawal w => w.amount.val | .PrivateTransfer _ => 0
    let feeUnits := match req.payment with | .Withdrawal w => w.fee_amount.val | .PrivateTransfer pt => pt.fee_amount.val
    (∀ k, MarkerOccupied24 program_id sPre k → MarkerOccupied24 program_id sPost k) ∧
    (∀ nv' ∈ natives, NativeVaultAccountSafe24 program_id nv' sPre →
      NativeVaultAccountSafe24 program_id nv' sPost ∧
      if nv' = nv then
        (sPost nv'.vaultKey).copied_lamports.val + NATIVE_SOL_UNIT * (wdUnits + feeUnits) =
          (sPre nv'.vaultKey).copied_lamports.val
      else
        (sPre nv'.vaultKey).copied_lamports.val ≤ (sPost nv'.vaultKey).copied_lamports.val) := by
  dsimp only
  cases hPay : req.payment with
  | PrivateTransfer pt =>
    have ⟨hWdNone, hFee0, hFeePos⟩ :=
      plan_custody_transfers_w24_private_transfer_native_sound hEq hLamp hEmpty
        program_id accounts master_acct master req pt hPay token_start vault_hints rent
        wdOpt feeOpt hPlan
    subst hWdNone
    by_cases hp : pt.fee_amount > 0#u32
    · obtain ⟨vault_acct, feePlan, hVIdx, _, _, hFeeSome, _, hFeeAmt, hBef, hSub, r0, hr0, hRent⟩ :=
        hFeePos hp
      subst hFeeSome
      rw [hPay] at hEffLink
      obtain ⟨vaultAi, feeDst, hVIdx2, _, hEff⟩ := hEffLink
      have hVEq : vaultAi = vault_acct := Result.ok_injective (hVIdx2.symm.trans hVIdx)
      subst hVEq
      obtain ⟨hKeyEq, hMatch⟩ := hVaultMatch vaultAi hVIdx
      have hBefEq : feePlan.vault_before = (sPre nv.vaultKey).copied_lamports := by
        rw [hBef, hMatch.2.1, hKeyEq]
      have hR0 : max r0.val 1 = nv.rentMin := hRentRow.2.1 r0 hr0
      have hR0Pos : 1 ≤ r0.val := hRentZeroPos r0 hr0
      have hFloor : nv.rentMin + feePlan.amount.val ≤ (sPre nv.vaultKey).copied_lamports.val := by
        have hSub' : feePlan.vault_after.val + feePlan.amount.val = (sPre nv.vaultKey).copied_lamports.val := by
          rw [← hBefEq]; exact hSub
        omega
      refine ⟨fun k hk => markerOccupied_preserved_transfer_lamports hEff hk, ?_⟩
      intro nv' hMem hSafe'
      by_cases hEqNv : nv' = nv
      · subst hEqNv
        have ⟨hSafePost, hBal⟩ := nativeVault_after_debit hSafe' hKeyEq hEff hFloor
        refine ⟨hSafePost, ?_⟩
        simp only [↓reduceIte, Nat.zero_add]
        rw [hFeeAmt, Nat.mul_comm] at hBal; omega
      · have hNeKey : nv'.vaultKey ≠ vaultAi.key := by
          rw [hKeyEq]; exact hDistinctVaultKeys nv' hMem hEqNv
        have ⟨hSafePost, hGe⟩ := transfer_lamports_preserves_other_nativeVault hEff hNeKey hSafe'
        exact ⟨hSafePost, by simp only [hEqNv, ↓reduceIte]; exact hGe⟩
    · have hFeeZero : pt.fee_amount = 0#u32 := by
        by_contra hNe
        have hPos : pt.fee_amount > 0#u32 := by
          change 0 < pt.fee_amount.val
          have : pt.fee_amount.val ≠ 0 := fun h0 => hNe (UScalar.eq_of_val_eq h0)
          omega
        exact hp hPos
      have hFeeNone := hFee0 hFeeZero
      subst hFeeNone
      rw [hPay] at hEffLink
      dsimp only [SettleCustodyNativeEffectLink24] at hEffLink
      subst hEffLink
      refine ⟨fun _ h => h, fun nv' _ hSafe' => ⟨hSafe', ?_⟩⟩
      split_ifs with hEqNv
      · simp [hFeeZero]
      · exact le_rfl
  | Withdrawal w =>
    have ⟨vault_acct, wdPlan, hVIdx, _, _, hWdSome, _, hWdAmt, hWdBef, hWdSub, hFee0, hFeePos⟩ :=
      plan_custody_transfers_w24_withdrawal_native_sound hEq hLamp hEmpty
        program_id accounts master_acct master req w hPay token_start vault_hints rent
        wdOpt feeOpt hPlan
    subst hWdSome
    obtain ⟨hKeyEq, hMatch⟩ := hVaultMatch vault_acct hVIdx
    have hBefEq : wdPlan.vault_before = (sPre nv.vaultKey).copied_lamports := by
      rw [hWdBef, hMatch.2.1, hKeyEq]
    by_cases hp : w.fee_amount > 0#u32
    · obtain ⟨feePlan, hFeeSome, _, hFeeAmt, _, hFeeSub, r0, hr0, hRentMax⟩ := hFeePos hp
      subst hFeeSome
      rw [hPay] at hEffLink
      obtain ⟨vaultAi, wdDst, feeDst, sMid, hVIdx2, _, _, hEff1, hEff2⟩ := hEffLink
      have hVEq : vaultAi = vault_acct := Result.ok_injective (hVIdx2.symm.trans hVIdx)
      subst hVEq
      have hR0 : max r0.val 1 = nv.rentMin := hRentRow.2.1 r0 hr0
      have hFloor : nv.rentMin + wdPlan.amount.val + feePlan.amount.val ≤
          (sPre nv.vaultKey).copied_lamports.val := by
        have hWdSub' : wdPlan.vault_after.val + wdPlan.amount.val = (sPre nv.vaultKey).copied_lamports.val := by
          rw [← hBefEq]; exact hWdSub
        omega
      refine ⟨fun k hk =>
          markerOccupied_preserved_transfer_lamports hEff2
            (markerOccupied_preserved_transfer_lamports hEff1 hk), ?_⟩
      intro nv' hMem hSafe'
      by_cases hEqNv : nv' = nv
      · subst hEqNv
        have ⟨hSafePost, hBal⟩ :=
          nativeVault_after_withdrawal_and_fee hSafe' hKeyEq hEff1 hEff2 hFloor
        refine ⟨hSafePost, ?_⟩
        simp only [↓reduceIte]
        have hTot : wdPlan.amount.val + feePlan.amount.val =
            NATIVE_SOL_UNIT * (w.amount.val + w.fee_amount.val) := by
          rw [hWdAmt, hFeeAmt, Nat.mul_add, Nat.mul_comm NATIVE_SOL_UNIT w.amount.val,
            Nat.mul_comm NATIVE_SOL_UNIT w.fee_amount.val]
        omega
      · have hNeKey : nv'.vaultKey ≠ vaultAi.key := by
          rw [hKeyEq]; exact hDistinctVaultKeys nv' hMem hEqNv
        have ⟨hMidSafe, hGe1⟩ := transfer_lamports_preserves_other_nativeVault hEff1 hNeKey hSafe'
        have ⟨hPostSafe, hGe2⟩ := transfer_lamports_preserves_other_nativeVault hEff2 hNeKey hMidSafe
        exact ⟨hPostSafe, by simp only [hEqNv, ↓reduceIte]; omega⟩
    · have hFeeZero : w.fee_amount = 0#u32 := by
        by_contra hNe
        have hPos : w.fee_amount > 0#u32 := by
          change 0 < w.fee_amount.val
          have : w.fee_amount.val ≠ 0 := fun h0 => hNe (UScalar.eq_of_val_eq h0)
          omega
        exact hp hPos
      obtain ⟨hFeeNone, r0, hr0, hRent⟩ := hFee0 hFeeZero
      subst hFeeNone
      rw [hPay] at hEffLink
      obtain ⟨vaultAi, wdDst, hVIdx2, _, hEff⟩ := hEffLink
      have hVEq : vaultAi = vault_acct := Result.ok_injective (hVIdx2.symm.trans hVIdx)
      subst hVEq
      have hR0 : max r0.val 1 = nv.rentMin := hRentRow.2.1 r0 hr0
      have hR0Pos : 1 ≤ r0.val := hRentZeroPos r0 hr0
      have hFloor : nv.rentMin + wdPlan.amount.val ≤ (sPre nv.vaultKey).copied_lamports.val := by
        have hWdSub' : wdPlan.vault_after.val + wdPlan.amount.val = (sPre nv.vaultKey).copied_lamports.val := by
          rw [← hBefEq]; exact hWdSub
        omega
      refine ⟨fun k hk => markerOccupied_preserved_transfer_lamports hEff hk, ?_⟩
      intro nv' hMem hSafe'
      by_cases hEqNv : nv' = nv
      · subst hEqNv
        have ⟨hSafePost, hBal⟩ := nativeVault_after_debit hSafe' hKeyEq hEff hFloor
        refine ⟨hSafePost, ?_⟩
        simp only [↓reduceIte]
        have hF0 : w.fee_amount.val = 0 := by rw [hFeeZero]; rfl
        have hTot : wdPlan.amount.val = NATIVE_SOL_UNIT * (w.amount.val + w.fee_amount.val) := by
          rw [hWdAmt, hF0, Nat.add_zero, Nat.mul_comm]
        omega
      · have hNeKey : nv'.vaultKey ≠ vaultAi.key := by
          rw [hKeyEq]; exact hDistinctVaultKeys nv' hMem hEqNv
        have ⟨hSafePost, hGe⟩ := transfer_lamports_preserves_other_nativeVault hEff hNeKey hSafe'
        exact ⟨hSafePost, by simp only [hEqNv, ↓reduceIte]; exact hGe⟩

/-! ## 3. Unfolding Pinned Native-SOL `AS2D` Deposit Planning, Settlement & Account Writes -/

/-- **Pinned `vault.plan_native_deposit_transfer_from_identity_v1` Soundness**:
whenever native-SOL deposit planning succeeds with `plan`, the vault account `accounts[1]` is
Pool-owned with empty data, `plan.vault = ai1.key`, `plan.amount = amount * 1_000_000`,
`plan.vault_before = cellLamports ai1.lamports`, `plan.vault_after = plan.vault_before + plan.amount`,
and `r0 ≤ plan.vault_before`. Uses **only** V1 owner-adopted SDK rows. -/
theorem plan_native_deposit_transfer_sound
    {cellBytes : PoolCellBytes24} {cellLamports : PoolCellLamports24}
    (hEq : PoolPubkeyEqRow) (hLamp : PoolLamportsCarried24 cellLamports)
    (hEmpty : DataIsEmptyLinkRow24 cellBytes)
    (program_id pool : solana_pubkey.Pubkey)
    (identity : aspis_statement.pool_v1.format.PoolIdentityV1)
    (accounts : Slice solana_account_info.AccountInfo)
    (amount : U32) (rent : solana_rent.Rent)
    (plan : vault.NativeDepositTransferPlanV1)
    (hPlan : vault.plan_native_deposit_transfer_from_identity_v1
      program_id pool identity accounts amount rent = .ok (.Ok plan)) :
    ∃ (three : Array solana_account_info.AccountInfo 3#usize)
      (ai1 : solana_account_info.AccountInfo),
      (∃ back, vault.exact_three_native_deposit_accounts accounts = .ok (.Ok three, back)) ∧
      Array.index_usize three 1#usize = .ok ai1 ∧
      ai1.owner = program_id ∧
      (cellBytes ai1.data).val.length = 0 ∧
      plan.vault = ai1.key ∧
      plan.amount.val = amount.val * NATIVE_SOL_UNIT ∧
      plan.vault_before = cellLamports ai1.lamports ∧
      plan.vault_after.val = plan.vault_before.val + plan.amount.val := by
  unfold vault.plan_native_deposit_transfer_from_identity_v1 at hPlan
  rw [std_bind_eq_ok_iff] at hPlan; obtain ⟨⟨r3, back3⟩, hr3, hPlan⟩ := hPlan
  dsimp only [Aeneas.Std.uncurry] at hPlan
  cases r3 with
  | Err e => simp at hPlan
  | Ok three =>
    rw [std_bind_eq_ok_iff] at hPlan; obtain ⟨ai, _, hPlan⟩ := hPlan
    rw [std_bind_eq_ok_iff] at hPlan; obtain ⟨ai1, hAi1, hPlan⟩ := hPlan
    rw [std_bind_eq_ok_iff] at hPlan; obtain ⟨ai2, _, hPlan⟩ := hPlan
    rw [std_bind_eq_ok_iff] at hPlan; obtain ⟨bNat, _, hPlan⟩ := hPlan
    cases bNat with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hPlan
      rw [std_bind_eq_ok_iff] at hPlan; obtain ⟨_, _, hErr⟩ := hPlan; simp at hErr
    | true =>
      simp only [↓reduceIte] at hPlan
      rw [std_bind_eq_ok_iff] at hPlan; obtain ⟨_, _, hPlan⟩ := hPlan
      rw [std_bind_eq_ok_iff] at hPlan; obtain ⟨b1, _, hPlan⟩ := hPlan
      cases b1 with
      | true =>
        simp only [↓reduceIte] at hPlan
        rw [std_bind_eq_ok_iff] at hPlan; obtain ⟨_, _, hErr⟩ := hPlan; simp at hErr
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hPlan
        cases h2e : ai2.executable with
        | false =>
          rw [h2e] at hPlan; simp only [Bool.false_eq_true, ↓reduceIte] at hPlan
          rw [std_bind_eq_ok_iff] at hPlan; obtain ⟨_, _, hErr⟩ := hPlan; simp at hErr
        | true =>
          rw [h2e] at hPlan; simp only [↓reduceIte] at hPlan
          cases h2s : ai2.is_signer with
          | true =>
            rw [h2s] at hPlan; simp only [↓reduceIte] at hPlan
            rw [std_bind_eq_ok_iff] at hPlan; obtain ⟨_, _, hErr⟩ := hPlan; simp at hErr
          | false =>
            rw [h2s] at hPlan; simp only [Bool.false_eq_true, ↓reduceIte] at hPlan
            cases h2w : ai2.is_writable with
            | true =>
              rw [h2w] at hPlan; simp only [↓reduceIte] at hPlan
              rw [std_bind_eq_ok_iff] at hPlan; obtain ⟨_, _, hErr⟩ := hPlan; simp at hErr
            | false =>
              rw [h2w] at hPlan; simp only [Bool.false_eq_true, ↓reduceIte] at hPlan
              rw [std_bind_eq_ok_iff] at hPlan; obtain ⟨b2, _, hPlan⟩ := hPlan
              cases b2 with
              | true =>
                simp only [↓reduceIte] at hPlan
                rw [std_bind_eq_ok_iff] at hPlan; obtain ⟨_, _, hErr⟩ := hPlan; simp at hErr
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at hPlan
                cases h0s : ai.is_signer with
                | false =>
                  rw [h0s] at hPlan; simp only [Bool.false_eq_true, ↓reduceIte] at hPlan
                  rw [std_bind_eq_ok_iff] at hPlan; obtain ⟨_, _, hErr⟩ := hPlan; simp at hErr
                | true =>
                  rw [h0s] at hPlan; simp only [↓reduceIte] at hPlan
                  cases h0w : ai.is_writable with
                  | false =>
                    rw [h0w] at hPlan; simp only [Bool.false_eq_true, ↓reduceIte] at hPlan
                    rw [std_bind_eq_ok_iff] at hPlan; obtain ⟨_, _, hErr⟩ := hPlan; simp at hErr
                  | true =>
                    rw [h0w] at hPlan; simp only [↓reduceIte] at hPlan
                    cases h0e : ai.executable with
                    | true =>
                      rw [h0e] at hPlan; simp only [↓reduceIte] at hPlan
                      rw [std_bind_eq_ok_iff] at hPlan; obtain ⟨_, _, hErr⟩ := hPlan; simp at hErr
                    | false =>
                      rw [h0e] at hPlan; simp only [Bool.false_eq_true, ↓reduceIte] at hPlan
                      rw [std_bind_eq_ok_iff] at hPlan; obtain ⟨⟨_, _⟩, _, hPlan⟩ := hPlan
                      dsimp only [Aeneas.Std.uncurry] at hPlan
                      rw [std_bind_eq_ok_iff] at hPlan; obtain ⟨b3, _, hPlan⟩ := hPlan
                      cases b3 with
                      | true =>
                        simp only [↓reduceIte] at hPlan
                        rw [std_bind_eq_ok_iff] at hPlan; obtain ⟨_, _, hErr⟩ := hPlan; simp at hErr
                      | false =>
                        simp only [Bool.false_eq_true, ↓reduceIte] at hPlan
                        rw [std_bind_eq_ok_iff] at hPlan; obtain ⟨b4, hb4, hPlan⟩ := hPlan
                        cases b4 with
                        | true =>
                          simp only [↓reduceIte] at hPlan
                          rw [std_bind_eq_ok_iff] at hPlan; obtain ⟨_, _, hErr⟩ := hPlan; simp at hErr
                        | false =>
                          simp only [Bool.false_eq_true, ↓reduceIte] at hPlan
                          have hOwn : ai1.owner = program_id :=
                            (pubkey_ne_false_iff hEq ai1.owner program_id).mp hb4
                          cases h1e : ai1.executable with
                          | true =>
                            rw [h1e] at hPlan; simp only [↓reduceIte] at hPlan
                            rw [std_bind_eq_ok_iff] at hPlan; obtain ⟨_, _, hErr⟩ := hPlan; simp at hErr
                          | false =>
                            rw [h1e] at hPlan; simp only [Bool.false_eq_true, ↓reduceIte] at hPlan
                            cases h1s : ai1.is_signer with
                            | true =>
                              rw [h1s] at hPlan; simp only [↓reduceIte] at hPlan
                              rw [std_bind_eq_ok_iff] at hPlan; obtain ⟨_, _, hErr⟩ := hPlan; simp at hErr
                            | false =>
                              rw [h1s] at hPlan; simp only [Bool.false_eq_true, ↓reduceIte] at hPlan
                              cases h1w : ai1.is_writable with
                              | false =>
                                rw [h1w] at hPlan; simp only [Bool.false_eq_true, ↓reduceIte] at hPlan
                                rw [std_bind_eq_ok_iff] at hPlan; obtain ⟨_, _, hErr⟩ := hPlan; simp at hErr
                              | true =>
                                rw [h1w] at hPlan; simp only [↓reduceIte] at hPlan
                                rw [std_bind_eq_ok_iff] at hPlan; obtain ⟨b5, hb5, hPlan⟩ := hPlan
                                cases b5 with
                                | false =>
                                  simp only [Bool.false_eq_true, ↓reduceIte] at hPlan
                                  rw [std_bind_eq_ok_iff] at hPlan; obtain ⟨_, _, hErr⟩ := hPlan; simp at hErr
                                | true =>
                                  simp only [↓reduceIte] at hPlan
                                  have hEmp : (cellBytes ai1.data).val.length = 0 :=
                                    (hEmpty ai1 true hb5).mp rfl
                                  rw [std_bind_eq_ok_iff] at hPlan; obtain ⟨vBef, hvBef, hPlan⟩ := hPlan
                                  have hvBefEq : vBef = cellLamports ai1.lamports := hLamp ai1 vBef hvBef
                                  rw [std_bind_eq_ok_iff] at hPlan; obtain ⟨r0, _, hPlan⟩ := hPlan
                                  by_cases hLt : vBef < r0
                                  · simp only [hLt, ↓reduceIte] at hPlan
                                    rw [std_bind_eq_ok_iff] at hPlan; obtain ⟨_, _, hErr⟩ := hPlan; simp at hErr
                                  · simp only [hLt, ↓reduceIte] at hPlan
                                    rw [std_bind_eq_ok_iff] at hPlan; obtain ⟨rBase, hrBase, hPlan⟩ := hPlan
                                    rw [std_bind_eq_ok_iff] at hPlan; obtain ⟨cf, hcf, hPlan⟩ := hPlan
                                    cases rBase with
                                    | Err e =>
                                      rw [try_branch_err] at hcf
                                      rw [show cf = .Break (.Err e) by simpa using hcf.symm] at hPlan
                                      exact False.elim (from_residual_err_ne_ok _ e plan hPlan)
                                    | Ok baseVal =>
                                      rw [try_branch_ok] at hcf
                                      rw [show cf = .Continue baseVal by simpa using hcf.symm] at hPlan
                                      have hScale := value_to_base_units_native_eq amount baseVal hrBase
                                      rw [std_bind_eq_ok_iff] at hPlan; obtain ⟨sBef, _, hPlan⟩ := hPlan
                                      rw [result_lift_eq_ok, bind_ok] at hPlan
                                      cases hSub : U64.checked_sub sBef baseVal with
                                      | none =>
                                        rw [hSub] at hPlan
                                        rw [std_bind_eq_ok_iff] at hPlan; obtain ⟨_, _, hErr⟩ := hPlan; simp at hErr
                                      | some sAft =>
                                        rw [hSub] at hPlan
                                        dsimp only at hPlan
                                        rw [result_lift_eq_ok, bind_ok] at hPlan
                                        cases hAdd : U64.checked_add vBef baseVal with
                                        | none =>
                                          rw [hAdd] at hPlan
                                          dsimp only at hPlan
                                          rw [std_bind_eq_ok_iff] at hPlan; obtain ⟨_, _, hErr⟩ := hPlan; simp at hErr
                                        | some vAft =>
                                          rw [hAdd] at hPlan
                                          dsimp only at hPlan
                                          rw [std_bind_eq_ok_iff] at hPlan; obtain ⟨ixT, _, hPlan⟩ := hPlan
                                          have hPlanEq : plan = {
                                              instruction := ixT,
                                              source := ai.key,
                                              vault := ai1.key,
                                              amount := baseVal,
                                              source_before := sBef,
                                              source_after := sAft,
                                              vault_before := vBef,
                                              vault_after := vAft } :=
                                            (core.result.Result.Ok.inj (Result.ok_injective hPlan)).symm
                                          have hAddEq := u64_checked_add_eq_some hAdd
                                          rw [hPlanEq]
                                          exact ⟨three, ai1, ⟨back3, hr3⟩, hAi1, hOwn, hEmp, rfl,
                                            hScale, hvBefEq, hAddEq⟩

/-- **Pinned `pair_forest_w24.adjust_deposit_transfer_plan_24` preserves all native vault fields**. -/
theorem adjust_deposit_transfer_plan_native_preserves_vault
    (plan : vault.NativeDepositTransferPlanV1) (upd : Option U64)
    (plan' : pair_forest_w24.DepositTransferPlan24)
    (hAdj : pair_forest_w24.adjust_deposit_transfer_plan_24
      (pair_forest_w24.DepositTransferPlan24.Native plan) upd = .ok (.Ok plan')) :
    ∃ p' : vault.NativeDepositTransferPlanV1,
      plan' = pair_forest_w24.DepositTransferPlan24.Native p' ∧
      p'.vault = plan.vault ∧
      p'.amount = plan.amount ∧
      p'.vault_before = plan.vault_before ∧
      p'.vault_after = plan.vault_after := by
  unfold pair_forest_w24.adjust_deposit_transfer_plan_24 at hAdj
  dsimp only at hAdj
  cases upd with
  | none =>
    dsimp only at hAdj
    have hEq := (core.result.Result.Ok.inj (Result.ok_injective hAdj)).symm
    exact ⟨plan, hEq, rfl, rfl, rfl, rfl⟩
  | some l =>
    dsimp only at hAdj
    rw [result_lift_eq_ok, bind_ok] at hAdj
    cases hSub : U64.checked_sub l plan.amount with
    | none =>
      rw [hSub] at hAdj; dsimp only at hAdj
      rw [std_bind_eq_ok_iff] at hAdj; obtain ⟨_, _, hErr⟩ := hAdj; simp at hErr
    | some v =>
      rw [hSub] at hAdj; dsimp only at hAdj
      have hEq := (core.result.Result.Ok.inj (Result.ok_injective hAdj)).symm
      exact ⟨{ plan with source_before := l, source_after := v }, hEq, rfl, rfl, rfl, rfl⟩

/-- **Pinned `vault.validate_exact_native_deposit_delta_v1` Soundness**:
whenever post-CPI delta validation succeeds, `vault_after` has exact `copied_lamports = plan.vault_after`,
`copied_owner = program_id`, and empty `copied_data` (`length = 0`). Uses **only** V1 `PoolPubkeyEqRow`. -/
theorem validate_exact_native_deposit_delta_sound
    (hEq : PoolPubkeyEqRow) (program_id : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (plan : vault.NativeDepositTransferPlanV1)
    (source_after vault_after : account_write.AccountCopyV1)
    (hVal : vault.validate_exact_native_deposit_delta_v1 program_id accounts plan
      source_after vault_after = .ok (.Ok ())) :
    vault_after.copied_lamports = plan.vault_after ∧
    vault_after.copied_owner = program_id ∧
    vault_after.copied_data.val.length = 0 := by
  unfold vault.validate_exact_native_deposit_delta_v1 at hVal
  rw [std_bind_eq_ok_iff] at hVal; obtain ⟨⟨r3, _⟩, _, hVal⟩ := hVal
  dsimp only [Aeneas.Std.uncurry] at hVal
  cases r3 with
  | Err e => simp at hVal
  | Ok three =>
    rw [std_bind_eq_ok_iff] at hVal; obtain ⟨_, _, hVal⟩ := hVal
    rw [std_bind_eq_ok_iff] at hVal; obtain ⟨_, _, hVal⟩ := hVal
    rw [std_bind_eq_ok_iff] at hVal; obtain ⟨_, _, hVal⟩ := hVal
    rw [std_bind_eq_ok_iff] at hVal; obtain ⟨b0, _, hVal⟩ := hVal
    cases b0 with
    | true =>
      simp only [↓reduceIte] at hVal
      rw [std_bind_eq_ok_iff] at hVal; obtain ⟨_, _, hErr⟩ := hVal; simp at hErr
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hVal
      rw [std_bind_eq_ok_iff] at hVal; obtain ⟨b1, _, hVal⟩ := hVal
      cases b1 with
      | true =>
        simp only [↓reduceIte] at hVal
        rw [std_bind_eq_ok_iff] at hVal; obtain ⟨_, _, hErr⟩ := hVal; simp at hErr
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hVal
        rw [std_bind_eq_ok_iff] at hVal; obtain ⟨_, _, hVal⟩ := hVal
        rw [std_bind_eq_ok_iff] at hVal; obtain ⟨b2, _, hVal⟩ := hVal
        cases b2 with
        | true =>
          simp only [↓reduceIte] at hVal
          rw [std_bind_eq_ok_iff] at hVal; obtain ⟨_, _, hErr⟩ := hVal; simp at hErr
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hVal
          by_cases hSrc : (source_after.copied_lamports != plan.source_after) = true
          · simp only [hSrc, ↓reduceIte] at hVal
            rw [std_bind_eq_ok_iff] at hVal; obtain ⟨_, _, hErr⟩ := hVal; simp at hErr
          · simp only [hSrc, Bool.false_eq_true, ↓reduceIte] at hVal
            by_cases hVlt : (vault_after.copied_lamports != plan.vault_after) = true
            · simp only [hVlt, ↓reduceIte] at hVal
              rw [std_bind_eq_ok_iff] at hVal; obtain ⟨_, _, hErr⟩ := hVal; simp at hErr
            · simp only [hVlt, Bool.false_eq_true, ↓reduceIte] at hVal
              have hLampEq : vault_after.copied_lamports = plan.vault_after := by
                have hNotNe : ¬ (vault_after.copied_lamports ≠ plan.vault_after) := by
                  simpa [bne_iff_ne] using hVlt
                exact not_ne_iff.mp hNotNe
              rw [std_bind_eq_ok_iff] at hVal; obtain ⟨b3, hb3, hVal⟩ := hVal
              cases b3 with
              | true =>
                simp only [↓reduceIte] at hVal
                rw [std_bind_eq_ok_iff] at hVal; obtain ⟨_, _, hErr⟩ := hVal; simp at hErr
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at hVal
                have hOwnEq : vault_after.copied_owner = program_id :=
                  (pubkey_ne_false_iff hEq vault_after.copied_owner program_id).mp hb3
                rw [std_bind_eq_ok_iff] at hVal; obtain ⟨b4, hb4, hVal⟩ := hVal
                cases b4 with
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte] at hVal
                  rw [std_bind_eq_ok_iff] at hVal; obtain ⟨_, _, hErr⟩ := hVal; simp at hErr
                | true =>
                  have hEmp : vault_after.copied_data.val.length = 0 := by
                    unfold alloc.vec.Vec.is_empty at hb4
                    have hB : decide (vault_after.copied_data.val.length = 0) = true := by
                      have := Result.ok_injective hb4
                      simpa [alloc.vec.Vec.len] using this
                    exact of_decide_eq_true hB
                  exact ⟨hLampEq, hOwnEq, hEmp⟩

/-- **Unfolding Pinned `pair_forest_w24.settle_deposit_transfer_24` (Native-SOL branch)**:
extracts the System CPI readback `(src_after, vault_after)` and exact `validate_exact_native_deposit_delta_v1`
validation, and via V1 owner-adopted `SignedCopyCpiReadbackRow24` and `AtomPoolOwnerWriteRow24`
proves:
1. Exact vault credit `(sPre nv.vaultKey).lamports + 1_000_000 * amt = (sPost nv.vaultKey).lamports`
   and safety `NativeVaultAccountSafe24 program_id nv sPost`;
2. Safety and non-decreasing lamports for every other tracked native vault `nv' ∈ natives`;
3. S2 marker preservation across ALL keys `k`. -/
theorem settle_deposit_transfer_native_sound
    {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (hEq : PoolPubkeyEqRow) (program_id : solana_pubkey.Pubkey)
    (runtime runtime' : R)
    (accounts : Slice solana_account_info.AccountInfo) (token_start : Usize)
    (plan : vault.NativeDepositTransferPlanV1)
    (amt : Nat)
    {natives : List NativeVaultSpec24} {nv : NativeVaultSpec24}
    (sPre sPost : PhysicalAccountState24)
    (hPlanVault : plan.vault = nv.vaultKey)
    (hPlanBef : plan.vault_before = (sPre nv.vaultKey).copied_lamports)
    (hPlanAmt : plan.amount.val = amt * NATIVE_SOL_UNIT)
    (hPlanAdd : plan.vault_after.val = plan.vault_before.val + plan.amount.val)
    (hSettle : pair_forest_w24.settle_deposit_transfer_24 inst program_id runtime accounts
      token_start (pair_forest_w24.DepositTransferPlan24.Native plan) = .ok (.Ok (), runtime'))
    (hSysCpi : AtomPoolOwnerWriteRow24 program_id sPre sPost)
    (hReadback : ∀ (src_after vault_after : account_write.AccountCopyV1),
      (∃ slice v,
        core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
          solana_account_info.AccountInfo) accounts
          { start := token_start, «end» := Usize.wrapping_add token_start 3#usize } = .ok slice ∧
        (∃ back, vault.exact_native_deposit_transfer_account_infos_v1 slice = .ok (.Ok v, back)) ∧
        inst.invoke_copy_two_v1 runtime plan.instruction (Array.to_slice v) 0#usize 1#usize =
          .ok (.Ok (src_after, vault_after), runtime')) →
      SignedCopyCpiReadbackRow24 sPost plan.vault vault_after) :
    (∀ k, MarkerOccupied24 program_id sPre k → MarkerOccupied24 program_id sPost k) ∧
    (∀ nv' ∈ natives, NativeVaultAccountSafe24 program_id nv' sPre →
      NativeVaultAccountSafe24 program_id nv' sPost ∧
      if nv' = nv then
        (sPre nv'.vaultKey).copied_lamports.val + NATIVE_SOL_UNIT * amt ≤
          (sPost nv'.vaultKey).copied_lamports.val
      else
        (sPre nv'.vaultKey).copied_lamports.val ≤ (sPost nv'.vaultKey).copied_lamports.val) := by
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
      refine ⟨fun k hk => markerOccupied_preserved_nonPool hSysCpi hk, ?_⟩
      intro nv' _ hSafe'
      by_cases hEqNv : nv' = nv
      · subst hEqNv
        have hPostLamp : (sPost nv'.vaultKey).copied_lamports = plan.vault_after := by
          rw [← hRb]; exact hLampEq
        have hPostOwn : (sPost nv'.vaultKey).copied_owner = program_id := by
          rw [← hRb]; exact hOwnEq
        have hPostEmp : (sPost nv'.vaultKey).copied_data.val.length = 0 := by
          rw [← hRb]; exact hEmpEq
        have hCredit : (sPost nv'.vaultKey).copied_lamports.val =
            (sPre nv'.vaultKey).copied_lamports.val + NATIVE_SOL_UNIT * amt := by
          rw [hPostLamp, hPlanAdd, hPlanBef, hPlanAmt, Nat.mul_comm]
        have hRent : nv'.rentMin ≤ (sPost nv'.vaultKey).copied_lamports.val := by
          have := hSafe'.2.2; omega
        exact ⟨⟨hPostOwn, hPostEmp, hRent⟩, by simp only [↓reduceIte]; omega⟩
      · have ⟨hSafePost, hGe⟩ := nativeVault_preserved_nonPool hSysCpi hSafe'
        exact ⟨hSafePost, by simp only [hEqNv, ↓reduceIte]; exact hGe⟩

/-! ## 4. Unfolding Pinned Account Writes: `write_root_page_24`, `AS2I`, `AS2D`, `AS2C`, `ASQ2` -/

/-- **Named Open Premise (`EffectLinkOpenPremise` — Root Page Write)**:
physical state effect corresponding to pinned `pair_forest_w24.write_root_page_24 page write`.
Every constructor executes `WriteAccountDataEffect24` with `stop ≥ 58 > 48 > 0`. -/
def WriteRootPageEffectLink24 (page : solana_account_info.AccountInfo)
    (write : pair_forest_w24.RootPageWrite24) (sPre sPost : PhysicalAccountState24) : Prop :=
  match write with
  | .TwoRootPrefix pref =>
      WriteAccountDataEffect24 sPre sPost page 0#usize 144#usize (Array.to_slice pref)
  | .AppendOne root_start root_bytes next_filled =>
      ∃ sMid,
        WriteAccountDataEffect24 sPre sMid page root_start
          (Usize.wrapping_add root_start 40#usize) (Array.to_slice root_bytes) ∧
        WriteAccountDataEffect24 sMid sPost page 56#usize 58#usize (Array.to_slice next_filled)
  | .OneRootPrefix pref =>
      WriteAccountDataEffect24 sPre sPost page 0#usize 104#usize (Array.to_slice pref)

/-- **Pinned `write_root_page_24` Preserves ALL Occupied Markers (S2) and ALL Native Vaults**:
all 3 constructors of `RootPageWrite24` require `stop ≥ 58 > 48 > 0` on `page.key`, so
`page.key` is automatically disjoint from every `48`-byte occupied marker AND every `0`-byte
native vault. Zero extra disjointness hypotheses! -/
theorem write_root_page_24_preserves_markers_and_vaults
    {program_id : solana_pubkey.Pubkey} {page : solana_account_info.AccountInfo}
    {write : pair_forest_w24.RootPageWrite24} {sPre sPost : PhysicalAccountState24}
    (hEff : WriteRootPageEffectLink24 page write sPre sPost) :
    (∀ k, MarkerOccupied24 program_id sPre k → MarkerOccupied24 program_id sPost k) ∧
    (∀ nv, NativeVaultAccountSafe24 program_id nv sPre →
      NativeVaultAccountSafe24 program_id nv sPost ∧
      (sPost nv.vaultKey).copied_lamports = (sPre nv.vaultKey).copied_lamports) := by
  cases write with
  | TwoRootPrefix pref =>
    exact ⟨fun _ hk => write_gt48_preserves_markerOccupied (by decide) hEff hk,
      fun _ hs => write_pos_preserves_nativeVault (by decide) hEff hs⟩
  | OneRootPrefix pref =>
    exact ⟨fun _ hk => write_gt48_preserves_markerOccupied (by decide) hEff hk,
      fun _ hs => write_pos_preserves_nativeVault (by decide) hEff hs⟩
  | AppendOne root_start root_bytes next_filled =>
    obtain ⟨sMid, hEff1, hEff2⟩ := hEff
    have hPageLen : 58 ≤ (sPre page.key).copied_data.val.length := by
      have hMidLen : 58 ≤ (sMid page.key).copied_data.val.length := hEff2.2.1
      have hSameLen : (sMid page.key).copied_data.val.length = (sPre page.key).copied_data.val.length := by
        rw [hEff1.2.2.2.2.2.1, spliceBytes_length (by have := hEff1.1; have := hEff1.2.1; have := hEff1.2.2.1; omega)]
      omega
    refine ⟨?_, ?_⟩
    · intro k hk
      have hNe : k ≠ page.key := by
        intro hEq; subst hEq; have := hk.2.1; omega
      exact markerOccupied_preserved_other_write hEff2 hNe
        (markerOccupied_preserved_other_write hEff1 hNe hk)
    · intro nv hSafe
      have hNe : nv.vaultKey ≠ page.key := by
        intro hEq; rw [← hEq] at hPageLen; have := hSafe.2.1; omega
      have hSame1 := hEff1.2.2.2.2.2.2 nv.vaultKey hNe
      have hSame2 := hEff2.2.2.2.2.2.2 nv.vaultKey hNe
      exact ⟨by unfold NativeVaultAccountSafe24 at *; rwa [hSame2, hSame1], by rw [hSame2, hSame1]⟩

/-- **Unfolding Pinned `AS2D` (`write_deposit_accounts_24`)**:
extracts the lane write (`0..928`) and root-page write (`write_root_page_24`), proving S2 marker
preservation and native-vault safety/lamport preservation. -/
theorem write_deposit_accounts_24_unfold_and_preserve
    {program_id : solana_pubkey.Pubkey}
    (accounts : Slice solana_account_info.AccountInfo)
    (writable_page_idx : Usize) (created_page_data_len : Option Usize)
    (mode : pair_forest_w24.DepositPageMode24) (inputs : pair_forest_w24.DepositInputs24)
    (hWrite : pair_forest_w24.write_deposit_accounts_24 accounts writable_page_idx
      created_page_data_len mode inputs = .ok (.Ok ())) :
    ∃ (laneAi pageAi : solana_account_info.AccountInfo) (page_idx : Usize)
      (page_write : pair_forest_w24.RootPageWrite24),
      Slice.index_usize accounts 1#usize = .ok laneAi ∧
      Slice.index_usize accounts page_idx = .ok pageAi ∧
      account_write.write_account_data_v1 laneAi 0#usize 928#usize
        (Array.to_slice inputs.next_lane_image) = .ok (.Ok ()) ∧
      pair_forest_w24.write_root_page_24 pageAi page_write = .ok (.Ok ()) ∧
      (∀ sPre sMid sPost,
        WriteAccountDataEffect24 sPre sMid laneAi 0#usize 928#usize (Array.to_slice inputs.next_lane_image) →
        WriteRootPageEffectLink24 pageAi page_write sMid sPost →
        (∀ k, MarkerOccupied24 program_id sPre k → MarkerOccupied24 program_id sPost k) ∧
        (∀ nv, NativeVaultAccountSafe24 program_id nv sPre →
          NativeVaultAccountSafe24 program_id nv sPost ∧
          (sPost nv.vaultKey).copied_lamports = (sPre nv.vaultKey).copied_lamports)) := by
  unfold pair_forest_w24.write_deposit_accounts_24 at hWrite
  rw [std_bind_eq_ok_iff] at hWrite; obtain ⟨laneAi, hLane, hWrite⟩ := hWrite
  rw [std_bind_eq_ok_iff] at hWrite; obtain ⟨rD, _, hWrite⟩ := hWrite
  rw [std_bind_eq_ok_iff] at hWrite; obtain ⟨cf, hcf, hWrite⟩ := hWrite
  cases rD with
  | Err e =>
    rw [try_branch_err] at hcf; rw [show cf = .Break (.Err e) by simpa using hcf.symm] at hWrite
    exact False.elim (from_residual_err_ne_ok _ e () hWrite)
  | Ok triple =>
    obtain ⟨page_idx, page_write, page_err⟩ := triple
    rw [try_branch_ok] at hcf
    rw [show cf = .Continue (page_idx, page_write, page_err) by simpa using hcf.symm] at hWrite
    dsimp only [Aeneas.Std.uncurry] at hWrite
    rw [std_bind_eq_ok_iff] at hWrite; obtain ⟨pageAi, hPage, hWrite⟩ := hWrite
    rw [std_bind_eq_ok_iff] at hWrite; obtain ⟨r1, _, hWrite⟩ := hWrite
    cases r1 with
    | Err _ => simp at hWrite
    | Ok len =>
      rw [std_bind_eq_ok_iff] at hWrite; obtain ⟨r2, _, hWrite⟩ := hWrite
      cases r2 with
      | Err _ => simp at hWrite
      | Ok len1 =>
        dsimp only at hWrite
        rw [lane_account_24_bytes_eq, bind_ok] at hWrite
        by_cases hNe : (len != 928#usize) = true
        · simp only [hNe, ↓reduceIte] at hWrite
          rw [std_bind_eq_ok_iff] at hWrite; obtain ⟨_, _, hErr⟩ := hWrite; simp at hErr
        · simp only [hNe, Bool.false_eq_true, ↓reduceIte, result_lift_eq_ok, bind_ok] at hWrite
          rw [std_bind_eq_ok_iff] at hWrite; obtain ⟨b0, _, hWrite⟩ := hWrite
          cases b0 with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hWrite
            rw [std_bind_eq_ok_iff] at hWrite; obtain ⟨_, _, hErr⟩ := hWrite; simp at hErr
          | true =>
            simp only [↓reduceIte] at hWrite
            rw [std_bind_eq_ok_iff] at hWrite; obtain ⟨b1, _, hWrite⟩ := hWrite
            cases b1 with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hWrite
              rw [std_bind_eq_ok_iff] at hWrite; obtain ⟨_, _, hErr⟩ := hWrite; simp at hErr
            | true =>
              simp only [↓reduceIte] at hWrite
              rw [std_bind_eq_ok_iff] at hWrite; obtain ⟨r3, hr3, hWrite⟩ := hWrite
              cases r3 with
              | Err _ => simp at hWrite
              | Ok u3 =>
                cases u3
                refine ⟨laneAi, pageAi, page_idx, page_write, hLane, hPage, hr3, hWrite, ?_⟩
                intro sPre sMid sPost hEffL hEffP
                have ⟨hM2, hV2⟩ := write_root_page_24_preserves_markers_and_vaults (program_id := program_id) hEffP
                refine ⟨fun k hk => hM2 k (write_gt48_preserves_markerOccupied (by decide) hEffL hk), ?_⟩
                intro nv hSafe
                have ⟨hSafe1, hL1⟩ := write_pos_preserves_nativeVault (by decide) hEffL hSafe
                have ⟨hSafe2, hL2⟩ := hV2 nv hSafe1
                exact ⟨hSafe2, hL2.trans hL1⟩

/-- **Unfolding Pinned `AS2C` (`write_checkpoint_accounts_24`)**:
extracts the checkpoint write (`0..200`) and master write (`0..384`), proving S2 marker
preservation and native-vault preservation. -/
theorem write_checkpoint_accounts_24_unfold_and_preserve
    {program_id : solana_pubkey.Pubkey}
    (checkpoint master : solana_account_info.AccountInfo)
    (checkpoint_data_len : Usize)
    (checkpoint_image : Array U8 200#usize)
    (next_master_image : Array U8 384#usize)
    (hWrite : pair_forest_w24.write_checkpoint_accounts_24 checkpoint master
      checkpoint_data_len checkpoint_image next_master_image = .ok (.Ok ())) :
    account_write.write_account_data_v1 checkpoint 0#usize 200#usize (Array.to_slice checkpoint_image) = .ok (.Ok ()) ∧
    account_write.write_account_data_v1 master 0#usize 384#usize (Array.to_slice next_master_image) = .ok (.Ok ()) ∧
    (∀ sPre sMid sPost,
      WriteAccountDataEffect24 sPre sMid checkpoint 0#usize 200#usize (Array.to_slice checkpoint_image) →
      WriteAccountDataEffect24 sMid sPost master 0#usize 384#usize (Array.to_slice next_master_image) →
      (∀ k, MarkerOccupied24 program_id sPre k → MarkerOccupied24 program_id sPost k) ∧
      (∀ nv, NativeVaultAccountSafe24 program_id nv sPre →
        NativeVaultAccountSafe24 program_id nv sPost ∧
        (sPost nv.vaultKey).copied_lamports = (sPre nv.vaultKey).copied_lamports)) := by
  unfold pair_forest_w24.write_checkpoint_accounts_24 at hWrite
  rw [checkpoint_account_24_bytes_eq, master_account_bytes_eq] at hWrite
  rw [std_bind_eq_ok_iff] at hWrite; obtain ⟨r, _, hWrite⟩ := hWrite
  cases r with
  | Err _ => simp at hWrite
  | Ok len =>
    dsimp only at hWrite
    rw [result_lift_eq_ok, bind_ok] at hWrite
    rw [std_bind_eq_ok_iff] at hWrite; obtain ⟨b, _, hWrite⟩ := hWrite
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hWrite
      rw [std_bind_eq_ok_iff] at hWrite; obtain ⟨_, _, hErr⟩ := hWrite; simp at hErr
    | true =>
      simp only [↓reduceIte, result_lift_eq_ok, bind_ok] at hWrite
      rw [std_bind_eq_ok_iff] at hWrite; obtain ⟨b1, _, hWrite⟩ := hWrite
      cases b1 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hWrite
        rw [std_bind_eq_ok_iff] at hWrite; obtain ⟨_, _, hErr⟩ := hWrite; simp at hErr
      | true =>
        simp only [↓reduceIte] at hWrite
        rw [std_bind_eq_ok_iff] at hWrite; obtain ⟨r1, hr1, hWrite⟩ := hWrite
        cases r1 with
        | Err _ => simp at hWrite
        | Ok u1 =>
          cases u1
          dsimp only at hWrite
          refine ⟨hr1, hWrite, ?_⟩
          intro sPre sMid sPost hEffC hEffM
          refine ⟨fun k hk =>
            write_gt48_preserves_markerOccupied (by decide) hEffM
              (write_gt48_preserves_markerOccupied (by decide) hEffC hk), ?_⟩
          intro nv hSafe
          have ⟨hSafe1, hL1⟩ := write_pos_preserves_nativeVault (by decide) hEffC hSafe
          have ⟨hSafe2, hL2⟩ := write_pos_preserves_nativeVault (by decide) hEffM hSafe1
          exact ⟨hSafe2, hL2.trans hL1⟩

/-- **Unfolding Pinned `AS2I` (`write_initialize_accounts_24`)**:
unfolds all 9 `write_account_data_v1` writes (master `0..384` + 8 lanes `0..928`), proving
that every `AS2I` initialization write preserves ALL occupied markers (S2) and ALL tracked
native-SOL vaults. -/
theorem write_initialize_accounts_24_unfold_and_preserve
    {program_id : solana_pubkey.Pubkey}
    (accounts : Slice solana_account_info.AccountInfo)
    (created : pair_forest_w24.InitCreated24)
    (master_image : Array U8 384#usize)
    (lane_images : Slice (Array U8 928#usize))
    (hWrite : pair_forest_w24.write_initialize_accounts_24 accounts created master_image
      lane_images = .ok (.Ok ())) :
    ∃ (mAi l0 l1 l2 l3 l4 l5 l6 l7 : solana_account_info.AccountInfo)
      (a0 a1 a2 a3 a4 a5 a6 a7 : Array U8 928#usize),
      account_write.write_account_data_v1 mAi 0#usize 384#usize (Array.to_slice master_image) = .ok (.Ok ()) ∧
      account_write.write_account_data_v1 l0 0#usize 928#usize (Array.to_slice a0) = .ok (.Ok ()) ∧
      account_write.write_account_data_v1 l1 0#usize 928#usize (Array.to_slice a1) = .ok (.Ok ()) ∧
      account_write.write_account_data_v1 l2 0#usize 928#usize (Array.to_slice a2) = .ok (.Ok ()) ∧
      account_write.write_account_data_v1 l3 0#usize 928#usize (Array.to_slice a3) = .ok (.Ok ()) ∧
      account_write.write_account_data_v1 l4 0#usize 928#usize (Array.to_slice a4) = .ok (.Ok ()) ∧
      account_write.write_account_data_v1 l5 0#usize 928#usize (Array.to_slice a5) = .ok (.Ok ()) ∧
      account_write.write_account_data_v1 l6 0#usize 928#usize (Array.to_slice a6) = .ok (.Ok ()) ∧
      account_write.write_account_data_v1 l7 0#usize 928#usize (Array.to_slice a7) = .ok (.Ok ()) ∧
      (∀ s0 s1 s2 s3 s4 s5 s6 s7 s8 s9,
        WriteAccountDataEffect24 s0 s1 mAi 0#usize 384#usize (Array.to_slice master_image) →
        WriteAccountDataEffect24 s1 s2 l0 0#usize 928#usize (Array.to_slice a0) →
        WriteAccountDataEffect24 s2 s3 l1 0#usize 928#usize (Array.to_slice a1) →
        WriteAccountDataEffect24 s3 s4 l2 0#usize 928#usize (Array.to_slice a2) →
        WriteAccountDataEffect24 s4 s5 l3 0#usize 928#usize (Array.to_slice a3) →
        WriteAccountDataEffect24 s5 s6 l4 0#usize 928#usize (Array.to_slice a4) →
        WriteAccountDataEffect24 s6 s7 l5 0#usize 928#usize (Array.to_slice a5) →
        WriteAccountDataEffect24 s7 s8 l6 0#usize 928#usize (Array.to_slice a6) →
        WriteAccountDataEffect24 s8 s9 l7 0#usize 928#usize (Array.to_slice a7) →
        (∀ k, MarkerOccupied24 program_id s0 k → MarkerOccupied24 program_id s9 k) ∧
        (∀ nv, NativeVaultAccountSafe24 program_id nv s0 →
          NativeVaultAccountSafe24 program_id nv s9 ∧
          (s9 nv.vaultKey).copied_lamports = (s0 nv.vaultKey).copied_lamports)) := by
  unfold pair_forest_w24.write_initialize_accounts_24 at hWrite
  rw [master_account_bytes_eq] at hWrite
  rw [std_bind_eq_ok_iff] at hWrite; obtain ⟨r, _, hWrite⟩ := hWrite
  cases r with
  | Err _ => simp at hWrite
  | Ok b =>
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hWrite
      rw [std_bind_eq_ok_iff] at hWrite; obtain ⟨_, _, hErr⟩ := hWrite; simp at hErr
    | true =>
      simp only [↓reduceIte] at hWrite
      rw [std_bind_eq_ok_iff] at hWrite; obtain ⟨mAi, _, hWrite⟩ := hWrite
      rw [result_lift_eq_ok, bind_ok] at hWrite
      rw [std_bind_eq_ok_iff] at hWrite; obtain ⟨r1, hr1, hWrite⟩ := hWrite
      cases r1 with | Err _ => simp at hWrite | Ok u1 =>
      cases u1
      rw [std_bind_eq_ok_iff] at hWrite; obtain ⟨l0, _, hWrite⟩ := hWrite
      rw [std_bind_eq_ok_iff] at hWrite; obtain ⟨a0, _, hWrite⟩ := hWrite
      rw [result_lift_eq_ok, bind_ok, lane_account_24_bytes_eq, bind_ok] at hWrite
      rw [std_bind_eq_ok_iff] at hWrite; obtain ⟨r2, hr2, hWrite⟩ := hWrite
      cases r2 with | Err _ => simp at hWrite | Ok u2 =>
      cases u2
      rw [std_bind_eq_ok_iff] at hWrite; obtain ⟨l1, _, hWrite⟩ := hWrite
      rw [std_bind_eq_ok_iff] at hWrite; obtain ⟨a1, _, hWrite⟩ := hWrite
      rw [result_lift_eq_ok, bind_ok] at hWrite
      rw [std_bind_eq_ok_iff] at hWrite; obtain ⟨r3, hr3, hWrite⟩ := hWrite
      cases r3 with | Err _ => simp at hWrite | Ok u3 =>
      cases u3
      rw [std_bind_eq_ok_iff] at hWrite; obtain ⟨l2, _, hWrite⟩ := hWrite
      rw [std_bind_eq_ok_iff] at hWrite; obtain ⟨a2, _, hWrite⟩ := hWrite
      rw [result_lift_eq_ok, bind_ok] at hWrite
      rw [std_bind_eq_ok_iff] at hWrite; obtain ⟨r4, hr4, hWrite⟩ := hWrite
      cases r4 with | Err _ => simp at hWrite | Ok u4 =>
      cases u4
      rw [std_bind_eq_ok_iff] at hWrite; obtain ⟨l3, _, hWrite⟩ := hWrite
      rw [std_bind_eq_ok_iff] at hWrite; obtain ⟨a3, _, hWrite⟩ := hWrite
      rw [result_lift_eq_ok, bind_ok] at hWrite
      rw [std_bind_eq_ok_iff] at hWrite; obtain ⟨r5, hr5, hWrite⟩ := hWrite
      cases r5 with | Err _ => simp at hWrite | Ok u5 =>
      cases u5
      rw [std_bind_eq_ok_iff] at hWrite; obtain ⟨l4, _, hWrite⟩ := hWrite
      rw [std_bind_eq_ok_iff] at hWrite; obtain ⟨a4, _, hWrite⟩ := hWrite
      rw [result_lift_eq_ok, bind_ok] at hWrite
      rw [std_bind_eq_ok_iff] at hWrite; obtain ⟨r6, hr6, hWrite⟩ := hWrite
      cases r6 with | Err _ => simp at hWrite | Ok u6 =>
      cases u6
      rw [std_bind_eq_ok_iff] at hWrite; obtain ⟨l5, _, hWrite⟩ := hWrite
      rw [std_bind_eq_ok_iff] at hWrite; obtain ⟨a5, _, hWrite⟩ := hWrite
      rw [result_lift_eq_ok, bind_ok] at hWrite
      rw [std_bind_eq_ok_iff] at hWrite; obtain ⟨r7, hr7, hWrite⟩ := hWrite
      cases r7 with | Err _ => simp at hWrite | Ok u7 =>
      cases u7
      rw [std_bind_eq_ok_iff] at hWrite; obtain ⟨l6, _, hWrite⟩ := hWrite
      rw [std_bind_eq_ok_iff] at hWrite; obtain ⟨a6, _, hWrite⟩ := hWrite
      rw [result_lift_eq_ok, bind_ok] at hWrite
      rw [std_bind_eq_ok_iff] at hWrite; obtain ⟨r8, hr8, hWrite⟩ := hWrite
      cases r8 with | Err _ => simp at hWrite | Ok u8 =>
      cases u8
      rw [std_bind_eq_ok_iff] at hWrite; obtain ⟨l7, _, hWrite⟩ := hWrite
      rw [std_bind_eq_ok_iff] at hWrite; obtain ⟨a7, _, hWrite⟩ := hWrite
      rw [result_lift_eq_ok, bind_ok] at hWrite
      refine ⟨mAi, l0, l1, l2, l3, l4, l5, l6, l7, a0, a1, a2, a3, a4, a5, a6, a7,
        hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hWrite, ?_⟩
      intro s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 e0 e1 e2 e3 e4 e5 e6 e7 e8
      refine ⟨fun k hk =>
        write_gt48_preserves_markerOccupied (by decide) e8
        (write_gt48_preserves_markerOccupied (by decide) e7
        (write_gt48_preserves_markerOccupied (by decide) e6
        (write_gt48_preserves_markerOccupied (by decide) e5
        (write_gt48_preserves_markerOccupied (by decide) e4
        (write_gt48_preserves_markerOccupied (by decide) e3
        (write_gt48_preserves_markerOccupied (by decide) e2
        (write_gt48_preserves_markerOccupied (by decide) e1
        (write_gt48_preserves_markerOccupied (by decide) e0 hk)))))))), ?_⟩
      intro nv hSafe
      have ⟨hs1, hl1⟩ := write_pos_preserves_nativeVault (by decide) e0 hSafe
      have ⟨hs2, hl2⟩ := write_pos_preserves_nativeVault (by decide) e1 hs1
      have ⟨hs3, hl3⟩ := write_pos_preserves_nativeVault (by decide) e2 hs2
      have ⟨hs4, hl4⟩ := write_pos_preserves_nativeVault (by decide) e3 hs3
      have ⟨hs5, hl5⟩ := write_pos_preserves_nativeVault (by decide) e4 hs4
      have ⟨hs6, hl6⟩ := write_pos_preserves_nativeVault (by decide) e5 hs5
      have ⟨hs7, hl7⟩ := write_pos_preserves_nativeVault (by decide) e6 hs6
      have ⟨hs8, hl8⟩ := write_pos_preserves_nativeVault (by decide) e7 hs7
      have ⟨hs9, hl9⟩ := write_pos_preserves_nativeVault (by decide) e8 hs8
      exact ⟨hs9, by rw [hl9, hl8, hl7, hl6, hl5, hl4, hl3, hl2, hl1]⟩

/-! ### Exact `write_terminal_state_w24` Marker-Image Construction & S1-post / S2 / Vault Proof -/

private theorem copy_from_slice_u8_eq_ok {dst src s : Slice U8}
    (h : core.slice.Slice.copy_from_slice core.marker.CopyU8 dst src = .ok s) :
    s.val = src.val := by
  unfold core.slice.Slice.copy_from_slice at h
  split_ifs at h with hLen
  · exact congrArg (fun x : Slice U8 => x.val) (Result.ok_injective h).symm
  · simp at h

/-- Exact 48-byte marker-image construction inside pinned `write_terminal_state_w24`:
writing `NULLIFIER_MARKER_24_MAGIC` to `[0..8)` and `nf_bytes` to `[8..48)` of `Array.repeat 48 0`
produces a byte slice equal to `markerImage24Bytes nf_bytes`. -/
theorem write_terminal_marker_image_val_eq (nf_bytes : Array U8 40#usize)
    (s2 : Slice U8) (back1 : Slice U8 → Array U8 48#usize)
    (s4 : Slice U8) (s5 : Slice U8) (back2 : Slice U8 → Array U8 48#usize)
    (s7 : Slice U8)
    (h1 : core.array.Array.index_mut
        (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice U8))
        (Array.repeat 48#usize 0#u8) { start := 0#usize, «end» := 8#usize } = .ok (s2, back1))
    (h2 : core.slice.Slice.copy_from_slice core.marker.CopyU8 s2
        (Array.to_slice pair_forest_w24.NULLIFIER_MARKER_24_MAGIC) = .ok s4)
    (h3 : core.array.Array.index_mut
        (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice U8))
        (back1 s4) { start := 8#usize, «end» := 48#usize } = .ok (s5, back2))
    (h4 : core.slice.Slice.copy_from_slice core.marker.CopyU8 s5
        (Array.to_slice nf_bytes) = .ok s7) :
    (Array.to_slice (back2 s7)).val = markerImage24Bytes nf_bytes := by
  have hs4 : s4.val = pair_forest_w24.NULLIFIER_MARKER_24_MAGIC.val := by
    simpa [Array.to_slice] using copy_from_slice_u8_eq_ok h2
  have hs7 : s7.val = nf_bytes.val := by
    simpa [Array.to_slice] using copy_from_slice_u8_eq_ok h4
  -- Unfold `Array.index_mut` directly to get exact `back1` / `back2` list semantics
  unfold core.array.Array.index_mut core.ops.index.IndexMutSlice
    core.slice.index.SliceIndexRangeUsizeSlice core.slice.index.SliceIndexRangeUsizeSlice.index_mut
    core.slice.index.Slice.index_mut at h1 h3
  dsimp only at h1 h3
  split_ifs at h1 with hc1
  · rw [bind_tc_ok] at h1
    have hBack1 : ∀ x, (back1 x).val =
        ((Array.repeat 48#usize 0#u8).to_slice.val).setSlice! 0 x.val := by
      intro x
      have hEq := congrArg (fun p : Slice U8 × (Slice U8 → Array U8 48#usize) => (p.2 x).val)
        (Result.ok_injective h1)
      simpa [Array.from_slice, Slice.from_val] using hEq.symm
    split_ifs at h3 with hc3
    · rw [bind_tc_ok] at h3
      have hBack2 : ∀ x, (back2 x).val =
          ((back1 s4).to_slice.val).setSlice! 8 x.val := by
        intro x
        have hEq := congrArg (fun p : Slice U8 × (Slice U8 → Array U8 48#usize) => (p.2 x).val)
          (Result.ok_injective h3)
        simpa [Array.from_slice, Slice.from_val] using hEq.symm
      have hLen4 : s4.val.length = 8 := by rw [hs4, nullifier_marker_24_magic_val]; rfl
      have hLen7 : s7.val.length = 40 := by rw [hs7]; exact nf_bytes.property
      have hM1 : (back1 s4).val = s4.val ++ List.replicate 40 0#u8 := by
        rw [hBack1 s4]
        simp [Array.to_slice, Array.repeat, List.setSlice!, hs4, nullifier_marker_24_magic_val]
      have hM2 : (back2 s7).val = s4.val ++ s7.val := by
        rw [hBack2 s7]
        simp only [Array.to_slice, Slice.from_val, hM1, List.setSlice!]
        have hMin : min s7.val.length ((s4.val ++ List.replicate 40 0#u8).length - 8) = 40 := by
          simp [hLen4, hLen7]
        have hTake : (s4.val ++ List.replicate 40 0#u8).take 8 = s4.val := by
          rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
        have hDrop : (s4.val ++ List.replicate 40 0#u8).drop (8 + 40) = [] := by
          rw [List.drop_eq_nil_iff, List.length_append, List.length_replicate]; omega
        rw [hMin, hTake, List.take_of_length_le (by omega), hDrop, List.append_nil]
      simpa [Array.to_slice, markerImage24Bytes, hs4, hs7] using hM2
    · simp at h3
  · simp at h1

/-- **Unfolding Pinned `ASQ2` (`write_terminal_state_w24`) — S1-post, S2, and Vault Preservation**:
directly unfolds pinned `pair_forest_w24.write_terminal_state_w24`, extracting all 3 writes
(`lane` `0..928`, `write_root_page_24`, `marker` `0..48` with exact `markerImage24Bytes nf_bytes`)
and proving:
1. **S1-post**: `MarkerOccupied24 program_id sPost markerAi.key`;
2. **S2**: if `¬ MarkerOccupied24 program_id sPre markerAi.key` (from `prepare_marker_account_24_sound`),
   then `∀ k, MarkerOccupied24 program_id sPre k → MarkerOccupied24 program_id sPost k`;
3. **Vault preservation**: for EVERY tracked native vault `nv`,
   `NativeVaultAccountSafe24 program_id nv sPre → NativeVaultAccountSafe24 program_id nv sPost ∧ (sPost nv.vaultKey).copied_lamports = (sPre nv.vaultKey).copied_lamports`. -/
theorem write_terminal_state_w24_s1_s2_and_vaults
    {program_id : solana_pubkey.Pubkey}
    (accounts : Slice solana_account_info.AccountInfo)
    (lane_old_root : Array aspis_core.field.M31 10#usize)
    (lane_bytes : Array U8 928#usize)
    (next_root : Array aspis_core.field.M31 10#usize) (next_pair_index : U64)
    (page_mode : pair_forest_w24.SpendPageMode24)
    (nf_bytes : Array U8 40#usize) (marker_index : Usize)
    (created_marker_len : Option Usize)
    (hWrite : pair_forest_w24.write_terminal_state_w24 accounts lane_old_root lane_bytes
      next_root next_pair_index page_mode nf_bytes marker_index created_marker_len = .ok (.Ok ())) :
    ∃ (laneAi pageAi markerAi : solana_account_info.AccountInfo) (page_idx : Usize)
      (page_write : pair_forest_w24.RootPageWrite24) (mSlice : Slice U8),
      Slice.index_usize accounts 2#usize = .ok laneAi ∧
      Slice.index_usize accounts page_idx = .ok pageAi ∧
      Slice.index_usize accounts marker_index = .ok markerAi ∧
      mSlice.val = markerImage24Bytes nf_bytes ∧
      account_write.write_account_data_v1 laneAi 0#usize 928#usize (Array.to_slice lane_bytes) = .ok (.Ok ()) ∧
      pair_forest_w24.write_root_page_24 pageAi page_write = .ok (.Ok ()) ∧
      account_write.write_account_data_v1 markerAi 0#usize 48#usize mSlice = .ok (.Ok ()) ∧
      (∀ sPre s1 s2 sPost,
        WriteAccountDataEffect24 sPre s1 laneAi 0#usize 928#usize (Array.to_slice lane_bytes) →
        WriteRootPageEffectLink24 pageAi page_write s1 s2 →
        WriteAccountDataEffect24 s2 sPost markerAi 0#usize 48#usize mSlice →
        (s2 markerAi.key).copied_owner = program_id →
        (s2 markerAi.key).copied_data.val.length = 48 →
        ¬ MarkerOccupied24 program_id sPre markerAi.key →
        MarkerOccupied24 program_id sPost markerAi.key ∧
        (∀ k, MarkerOccupied24 program_id sPre k → MarkerOccupied24 program_id sPost k) ∧
        (∀ nv, NativeVaultAccountSafe24 program_id nv sPre →
          NativeVaultAccountSafe24 program_id nv sPost ∧
          (sPost nv.vaultKey).copied_lamports = (sPre nv.vaultKey).copied_lamports)) := by
  unfold pair_forest_w24.write_terminal_state_w24 at hWrite
  rw [std_bind_eq_ok_iff] at hWrite; obtain ⟨laneAi, hLane, hWrite⟩ := hWrite
  rw [std_bind_eq_ok_iff] at hWrite; obtain ⟨rT, _, hWrite⟩ := hWrite
  rw [std_bind_eq_ok_iff] at hWrite; obtain ⟨cf, hcf, hWrite⟩ := hWrite
  cases rT with
  | Err e =>
    rw [try_branch_err] at hcf; rw [show cf = .Break (.Err e) by simpa using hcf.symm] at hWrite
    exact False.elim (from_residual_err_ne_ok _ e () hWrite)
  | Ok triple =>
    obtain ⟨page_idx, page_write, page_err⟩ := triple
    rw [try_branch_ok] at hcf
    rw [show cf = .Continue (page_idx, page_write, page_err) by simpa using hcf.symm] at hWrite
    dsimp only [Aeneas.Std.uncurry] at hWrite
    rw [std_bind_eq_ok_iff] at hWrite; obtain ⟨pageAi, hPage, hWrite⟩ := hWrite
    rw [std_bind_eq_ok_iff] at hWrite; obtain ⟨markerAi, hMarker, hWrite⟩ := hWrite
    rw [std_bind_eq_ok_iff] at hWrite; obtain ⟨r1, _, hWrite⟩ := hWrite
    cases r1 with | Err _ => simp at hWrite | Ok len =>
    rw [std_bind_eq_ok_iff] at hWrite; obtain ⟨r2, _, hWrite⟩ := hWrite
    cases r2 with | Err _ => simp at hWrite | Ok len1 =>
    rw [std_bind_eq_ok_iff] at hWrite; obtain ⟨r3, _, hWrite⟩ := hWrite
    cases r3 with | Err _ => simp at hWrite | Ok len2 =>
    dsimp only at hWrite
    rw [lane_account_24_bytes_eq, bind_ok] at hWrite
    by_cases hNeL : (len != 928#usize) = true
    · simp only [hNeL, ↓reduceIte] at hWrite
      rw [std_bind_eq_ok_iff] at hWrite; obtain ⟨_, _, hErr⟩ := hWrite; simp at hErr
    · simp only [hNeL, Bool.false_eq_true, ↓reduceIte, result_lift_eq_ok, bind_ok] at hWrite
      rw [std_bind_eq_ok_iff] at hWrite; obtain ⟨b0, _, hWrite⟩ := hWrite
      cases b0 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hWrite
        rw [std_bind_eq_ok_iff] at hWrite; obtain ⟨_, _, hErr⟩ := hWrite; simp at hErr
      | true =>
        simp only [↓reduceIte] at hWrite
        rw [std_bind_eq_ok_iff] at hWrite; obtain ⟨b1, _, hWrite⟩ := hWrite
        cases b1 with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hWrite
          rw [std_bind_eq_ok_iff] at hWrite; obtain ⟨_, _, hErr⟩ := hWrite; simp at hErr
        | true =>
          simp only [↓reduceIte, nullifier_marker_24_bytes_eq_48, bind_ok] at hWrite
          by_cases hNeM : (len2 != 48#usize) = true
          · simp only [hNeM, ↓reduceIte] at hWrite
            rw [std_bind_eq_ok_iff] at hWrite; obtain ⟨_, _, hErr⟩ := hWrite; simp at hErr
          · simp only [hNeM, Bool.false_eq_true, ↓reduceIte] at hWrite
            rw [std_bind_eq_ok_iff] at hWrite; obtain ⟨b2, _, hWrite⟩ := hWrite
            cases b2 with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hWrite
              rw [std_bind_eq_ok_iff] at hWrite; obtain ⟨_, _, hErr⟩ := hWrite; simp at hErr
            | true =>
              simp only [↓reduceIte] at hWrite
              rw [std_bind_eq_ok_iff] at hWrite; obtain ⟨r4, hr4, hWrite⟩ := hWrite
              cases r4 with | Err _ => simp at hWrite | Ok u4 =>
              cases u4
              rw [std_bind_eq_ok_iff] at hWrite; obtain ⟨r5, hr5, hWrite⟩ := hWrite
              cases r5 with | Err _ => simp at hWrite | Ok u5 =>
              cases u5
              rw [std_bind_eq_ok_iff] at hWrite; obtain ⟨⟨s2, back1⟩, hIdx1, hWrite⟩ := hWrite
              dsimp only [Aeneas.Std.uncurry] at hWrite
              rw [std_bind_eq_ok_iff] at hWrite; obtain ⟨s4, hCopy1, hWrite⟩ := hWrite
              rw [std_bind_eq_ok_iff] at hWrite; obtain ⟨⟨s5, back2⟩, hIdx2, hWrite⟩ := hWrite
              dsimp only [Aeneas.Std.uncurry] at hWrite
              rw [std_bind_eq_ok_iff] at hWrite; obtain ⟨s7, hCopy2, hWrite⟩ := hWrite
              have hImgEq := write_terminal_marker_image_val_eq nf_bytes s2 back1 s4 s5 back2 s7
                hIdx1 hCopy1 hIdx2 hCopy2
              refine ⟨laneAi, pageAi, markerAi, page_idx, page_write, Array.to_slice (back2 s7),
                hLane, hPage, hMarker, hImgEq, hr4, hr5, hWrite, ?_⟩
              intro sPre s1 s2s sPost hEffL hEffP hEffM hMOwn hMLen hNotOccPre
              have ⟨hM2, hV2⟩ := write_root_page_24_preserves_markers_and_vaults (program_id := program_id) hEffP
              have ⟨hOccPost, _, hFrameM⟩ := write_marker_image_sets_occupied hMOwn hMLen hImgEq hEffM
              refine ⟨hOccPost, ?_, ?_⟩
              · intro k hkPre
                have hNe : k ≠ markerAi.key := fun hEq => hNotOccPre (hEq ▸ hkPre)
                have hk1 := write_gt48_preserves_markerOccupied (by decide) hEffL hkPre
                have hk2 := hM2 k hk1
                exact markerOccupied_preserved_other_write hEffM hNe hk2
              · intro nv hSafe0
                have ⟨hSafe1, hL1⟩ := write_pos_preserves_nativeVault (by decide) hEffL hSafe0
                have ⟨hSafe2, hL2⟩ := hV2 nv hSafe1
                have ⟨hSafe3, hL3⟩ := write_pos_preserves_nativeVault (by decide) hEffM hSafe2
                exact ⟨hSafe3, by rw [hL3, hL2, hL1]⟩

/-! ## 5. Refined Whole-Processor Root Steps (`RefinedProcessorRoot24` → `WholeProcessorRoot24`)

Every `WholeProcessorRoot24` field (`hDispatched`, `hMarker`, `hVaults`) is now **derived** from
the unfolded pinned `AspisV2Pool` handlers above + V1 owner-adopted runtime rows, while all
remaining physical-layer assumptions are isolated as explicitly named open premises:

1. **Named Open Premise 1 (`EffectLinkOpenPremise`)**: links Aeneas's stateless `Result` calls
   (`write_account_data_v1`, `transfer_lamports_v1`, `invoke_copy_two_v1`, `create_account` CPI)
   inside each handler to concrete intermediate physical state transitions `s_0 → s_1 → ... → s_post`.
2. **Named Open Premise 2 (`OtherPoolOrV1FrameOpenPremise`)**: for V1 (`AS8*`/`ASQ8`) or other-pool
   instructions sharing `program_id`, states they preserve `MarkerOccupied24` and tracked native
   vaults `natives` (V1-vs-V2 magic separation `v2_lane_magic_ne_v1_lane_magic` /
   `v2_checkpoint_magic_ne_v1_checkpoint_magic` is proved; full V1 handler unfolding is out of V2 scope).
3. **Named Open Premise 3 (`PhysicalForestDecodeOpenPremise`)**: links physical serialized account
   bytes in `sPre`/`sPost` to the algebraic `ValidForestTrace24` sequence (the pure Poseidon2-24
   tree and forest-root transitions are already proved in `funds3/AppendInvariant24.lean`; the
   account byte-codec round-trip `decode_lane_account_24` / `encode_lane_account_24` remains open). -/

/-- **Named Open Premise (`OtherPoolOrV1FrameOpenPremise`)**: frame property for a Pool root
instruction targeting either V1 (`AS8*`/`ASQ8`) or a different V2 pool (`master ≠ masterKey`). -/
def OtherPoolOrV1FrameOpenPremise (program_id : solana_pubkey.Pubkey)
    (natives : List NativeVaultSpec24) (sPre sPost : PhysicalAccountState24) : Prop :=
  (∀ k, MarkerOccupied24 program_id sPre k → MarkerOccupied24 program_id sPost k) ∧
  (∀ nv' ∈ natives, NativeVaultAccountSafe24 program_id nv' sPre →
    NativeVaultAccountSafe24 program_id nv' sPost ∧
    (sPre nv'.vaultKey).copied_lamports.val ≤ (sPost nv'.vaultKey).copied_lamports.val)

/-- **Named Open Premise (`PhysicalForestDecodeOpenPremise`)**: links a whole-processor trace's
committed root steps to `ValidForestTrace24 poseidon24Ops (genesisForestSnapshot24 poseidon24Ops)`. -/
def PhysicalForestDecodeOpenPremise (steps : List (PinnedForestStep24 poseidon24Ops)) : Prop :=
  ValidForestTrace24 poseidon24Ops (genesisForestSnapshot24 poseidon24Ops) steps

/-- **Refined per-root execution witness (`RefinedRootWitness24`)**:
replaces `WholeProcessorRoot24`'s assumed `hDispatched`, `hMarker`, and `hVaults` with concrete
handler-unfolding witnesses against the ACTUAL `(accounts, ix)` passed to
`processor.process_instruction`! -/
inductive RefinedRootWitness24
    (program_id : solana_pubkey.Pubkey)
    (masterKey : solana_pubkey.Pubkey)
    (natives : List NativeVaultSpec24) (nv : NativeVaultSpec24)
    (nfToBytes : Digest24 → Array U8 40#usize)
    (cellBytes : PoolCellBytes24) (refBytes : PoolRefBytes24) (cellLamports : PoolCellLamports24)
    (rent : solana_rent.Rent)
    (pre post : PhysicalAccountState24) : WholeRootKind24 poseidon24Ops → Type where
  /-- **Non-Pool root instruction**: handled directly by V1 owner-adopted `AtomPoolOwnerWriteRow24`. -/
  | nonPool (hNonPool : AtomPoolOwnerWriteRow24 program_id pre post) :
      RefinedRootWitness24 program_id masterKey natives nv nfToBytes cellBytes refBytes cellLamports
        rent pre post .neutral
  /-- **Pinned `AS2I` initialization**: actual `(accounts, ix)` dispatched through
  `processor.process_instruction` → `process_pair_forest_initialize_w24`, with System account-creation
  CPI (`AtomPoolOwnerWriteRow24`) followed by unfolded `write_initialize_accounts_24`. -/
  | as2i (accounts : Slice solana_account_info.AccountInfo) (ix : Slice U8)
      (hProc : processor.process_instruction program_id accounts ix = .ok (.Ok ()))
      (hMagic : classifyPoolMagic ix = .as2i)
      (sCreated : PhysicalAccountState24)
      (hCreateCpi : AtomPoolOwnerWriteRow24 program_id pre sCreated)
      (created : pair_forest_w24.InitCreated24)
      (master_image : Array U8 384#usize) (lane_images : Slice (Array U8 928#usize))
      (hWrite : pair_forest_w24.write_initialize_accounts_24 accounts created master_image lane_images = .ok (.Ok ()))
      (hEffLink : ∀ (mAi l0 l1 l2 l3 l4 l5 l6 l7 : solana_account_info.AccountInfo)
        (a0 a1 a2 a3 a4 a5 a6 a7 : Array U8 928#usize),
        account_write.write_account_data_v1 mAi 0#usize 384#usize (Array.to_slice master_image) = .ok (.Ok ()) →
        account_write.write_account_data_v1 l0 0#usize 928#usize (Array.to_slice a0) = .ok (.Ok ()) →
        account_write.write_account_data_v1 l1 0#usize 928#usize (Array.to_slice a1) = .ok (.Ok ()) →
        account_write.write_account_data_v1 l2 0#usize 928#usize (Array.to_slice a2) = .ok (.Ok ()) →
        account_write.write_account_data_v1 l3 0#usize 928#usize (Array.to_slice a3) = .ok (.Ok ()) →
        account_write.write_account_data_v1 l4 0#usize 928#usize (Array.to_slice a4) = .ok (.Ok ()) →
        account_write.write_account_data_v1 l5 0#usize 928#usize (Array.to_slice a5) = .ok (.Ok ()) →
        account_write.write_account_data_v1 l6 0#usize 928#usize (Array.to_slice a6) = .ok (.Ok ()) →
        account_write.write_account_data_v1 l7 0#usize 928#usize (Array.to_slice a7) = .ok (.Ok ()) →
        ∃ s1 s2 s3 s4 s5 s6 s7 s8,
          WriteAccountDataEffect24 sCreated s1 mAi 0#usize 384#usize (Array.to_slice master_image) ∧
          WriteAccountDataEffect24 s1 s2 l0 0#usize 928#usize (Array.to_slice a0) ∧
          WriteAccountDataEffect24 s2 s3 l1 0#usize 928#usize (Array.to_slice a1) ∧
          WriteAccountDataEffect24 s3 s4 l2 0#usize 928#usize (Array.to_slice a2) ∧
          WriteAccountDataEffect24 s4 s5 l3 0#usize 928#usize (Array.to_slice a3) ∧
          WriteAccountDataEffect24 s5 s6 l4 0#usize 928#usize (Array.to_slice a4) ∧
          WriteAccountDataEffect24 s6 s7 l5 0#usize 928#usize (Array.to_slice a5) ∧
          WriteAccountDataEffect24 s7 s8 l6 0#usize 928#usize (Array.to_slice a6) ∧
          WriteAccountDataEffect24 s8 post l7 0#usize 928#usize (Array.to_slice a7)) :
      RefinedRootWitness24 program_id masterKey natives nv nfToBytes cellBytes refBytes cellLamports
        rent pre post .neutral
  /-- **Other-pool or V1 Pool root instruction** (named open premise `OtherPoolOrV1FrameOpenPremise`). -/
  | otherPoolOrV1 (hFrame : OtherPoolOrV1FrameOpenPremise program_id natives pre post) :
      RefinedRootWitness24 program_id masterKey natives nv nfToBytes cellBytes refBytes cellLamports
        rent pre post .neutral
  /-- **Pinned Native-SOL `AS2D` deposit**: actual `(accounts, ix)` dispatched through
  `processor.process_instruction` → `process_pair_forest_deposit_w24`, with unfolded
  `plan_native_deposit_transfer_from_identity_v1`, `adjust_deposit_transfer_plan_24`,
  `settle_deposit_transfer_24`, and `write_deposit_accounts_24`. -/
  | as2d (laneId : Fin 8) (owner : Digest24) (amount : Fin (2 ^ 30))
      (assetId : M24) (salt : Digest24)
      (accounts : Slice solana_account_info.AccountInfo) (ix : Slice U8)
      (hProc : processor.process_instruction program_id accounts ix = .ok (.Ok ()))
      (hMagic : classifyPoolMagic ix = .as2d)
      (sPagePrep sSettled : PhysicalAccountState24)
      (hPagePrepCpi : AtomPoolOwnerWriteRow24 program_id pre sPagePrep)
      (hPagePrepVaultSame : (sPagePrep nv.vaultKey).copied_lamports = (pre nv.vaultKey).copied_lamports)
      -- Unfolded native deposit planning & settlement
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
      -- Unfolded `write_deposit_accounts_24`
      (writable_page_idx : Usize) (created_page_data_len : Option Usize)
      (mode : pair_forest_w24.DepositPageMode24) (inputs : pair_forest_w24.DepositInputs24)
      (hWrite : pair_forest_w24.write_deposit_accounts_24 accounts writable_page_idx
        created_page_data_len mode inputs = .ok (.Ok ()))
      (hWriteLink : ∀ laneAi pageAi page_idx page_write,
        Slice.index_usize accounts 1#usize = .ok laneAi →
        Slice.index_usize accounts page_idx = .ok pageAi →
        account_write.write_account_data_v1 laneAi 0#usize 928#usize
          (Array.to_slice inputs.next_lane_image) = .ok (.Ok ()) →
        pair_forest_w24.write_root_page_24 pageAi page_write = .ok (.Ok ()) →
        ∃ sMid,
          WriteAccountDataEffect24 sSettled sMid laneAi 0#usize 928#usize
            (Array.to_slice inputs.next_lane_image) ∧
          WriteRootPageEffectLink24 pageAi page_write sMid post) :
      RefinedRootWitness24 program_id masterKey natives nv nfToBytes cellBytes refBytes cellLamports
        rent pre post (.as2d laneId owner amount assetId salt)
  /-- **Pinned `AS2C` checkpoint**: actual `(accounts, ix)` dispatched through
  `processor.process_instruction` → `process_pair_forest_checkpoint_w24`, with System CPI
  (`AtomPoolOwnerWriteRow24`) followed by unfolded `write_checkpoint_accounts_24`. -/
  | as2c (seq : U64)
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
      RefinedRootWitness24 program_id masterKey natives nv nfToBytes cellBytes refBytes cellLamports
        rent pre post (.as2c seq)
  /-- **Pinned Native-SOL `ASQ2` terminal spend**: actual `(accounts, ix)` dispatched through
  `processor.process_instruction` → `process_pair_forest_terminal_w24`, with unfolded:
  - `plan_custody_transfers_w24` (both `Withdrawal` and `PrivateTransfer` fee debits),
  - `prepare_marker_account_24` (B1 `create_with_seed` uniqueness & S1-pre unoccupied check),
  - `settle_custody_w24` (all 4 native-SOL `(wd_plan, fee_plan)` branches),
  - `write_terminal_state_w24` (S1-post `MarkerOccupied24`, automatic S2 marker disjointness,
    and automatic native-vault preservation). -/
  | asq2 (laneId : Fin 8) (pub : PublicPayment24) (reqSeq : U64)
      (hPair : (terminalPairLeaf24 poseidon24Ops pub).isSome)
      (accounts : Slice solana_account_info.AccountInfo) (ix : Slice U8)
      (hProc : processor.process_instruction program_id accounts ix = .ok (.Ok ()))
      (hMagic : classifyPoolMagic ix = .asq2)
      -- Intermediate states: pre -> sMarkerPrep (marker creation CPI) -> sSettled (custody) -> post (writes)
      (sMarkerPrep sSettled : PhysicalAccountState24)
      (hMarkerPrepCpi : AtomPoolOwnerWriteRow24 program_id pre sMarkerPrep)
      (hMarkerPrepVaultSame : (sMarkerPrep nv.vaultKey).copied_lamports = (pre nv.vaultKey).copied_lamports)
      -- Unfolded `plan_custody_transfers_w24` & `settle_custody_w24`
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
      (hVaultMatch : ∀ vaultAi, Slice.index_usize accounts token_start = .ok vaultAi →
        vaultAi.key = nv.vaultKey ∧
        AccountMatchesState24 cellBytes cellLamports sMarkerPrep vaultAi)
      (hSettle : pair_forest_w24.settle_custody_w24 accounts master_acct token_start
        (match req.payment with | .Withdrawal _ => true | .PrivateTransfer _ => false)
        wdOpt feeOpt = .ok (.Ok ()))
      (hSettleLink : SettleCustodyNativeEffectLink24 accounts token_start
        (match req.payment with | .Withdrawal _ => true | .PrivateTransfer _ => false)
        wdOpt feeOpt sMarkerPrep sSettled)
      -- Unfolded `prepare_marker_account_24` (B1 uniqueness + S1-pre)
      (payer marker sys : solana_account_info.AccountInfo)
      (created_marker_len : Option Usize)
      (hMarkerMatch : AccountMatchesState24 cellBytes cellLamports pre marker)
      (hPrep : pair_forest_w24.prepare_marker_account_24
        processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
        () program_id master_acct master.identity.asset_mint master.bump
        (nfToBytes pub.nullifier) payer marker sys rent = .ok (.Ok created_marker_len, ()))
      -- Unfolded `write_terminal_state_w24` (S1-post + S2 + vault preservation)
      (lane_old_root : Array aspis_core.field.M31 10#usize)
      (lane_bytes : Array U8 928#usize)
      (next_root : Array aspis_core.field.M31 10#usize) (next_pair_index : U64)
      (page_mode : pair_forest_w24.SpendPageMode24) (marker_index : Usize)
      (hMarkerIdx : Slice.index_usize accounts marker_index = .ok marker)
      (hWrite : pair_forest_w24.write_terminal_state_w24 accounts lane_old_root lane_bytes
        next_root next_pair_index page_mode (nfToBytes pub.nullifier) marker_index
        created_marker_len = .ok (.Ok ()))
      (hWriteLink : ∀ laneAi pageAi markerAi page_idx page_write mSlice,
        Slice.index_usize accounts 2#usize = .ok laneAi →
        Slice.index_usize accounts page_idx = .ok pageAi →
        Slice.index_usize accounts marker_index = .ok markerAi →
        mSlice.val = markerImage24Bytes (nfToBytes pub.nullifier) →
        account_write.write_account_data_v1 laneAi 0#usize 928#usize (Array.to_slice lane_bytes) = .ok (.Ok ()) →
        pair_forest_w24.write_root_page_24 pageAi page_write = .ok (.Ok ()) →
        account_write.write_account_data_v1 markerAi 0#usize 48#usize mSlice = .ok (.Ok ()) →
        ∃ s1 s2,
          WriteAccountDataEffect24 sSettled s1 laneAi 0#usize 928#usize (Array.to_slice lane_bytes) ∧
          WriteRootPageEffectLink24 pageAi page_write s1 s2 ∧
          WriteAccountDataEffect24 s2 post markerAi 0#usize 48#usize mSlice ∧
          (s2 markerAi.key).copied_owner = program_id ∧
          (s2 markerAi.key).copied_data.val.length = 48) :
      RefinedRootWitness24 program_id masterKey natives nv nfToBytes cellBytes refBytes cellLamports
        rent pre post (.asq2 laneId pub reqSeq hPair)

/-- **One Refined Root Step (`RefinedProcessorRoot24`)**: carries ONLY the concrete
`RefinedRootWitness24` (NO assumed `hDispatched`, `hMarker`, or `hVaults`!). -/
structure RefinedProcessorRoot24 (program_id masterKey : solana_pubkey.Pubkey)
    (natives : List NativeVaultSpec24) (nv : NativeVaultSpec24)
    (nfToBytes : Digest24 → Array U8 40#usize)
    (cellBytes : PoolCellBytes24) (refBytes : PoolRefBytes24) (cellLamports : PoolCellLamports24)
    (rent : solana_rent.Rent) where
  pre : PhysicalAccountState24
  post : PhysicalAccountState24
  kind : WholeRootKind24 poseidon24Ops
  witness : RefinedRootWitness24 program_id masterKey natives nv nfToBytes
    cellBytes refBytes cellLamports rent pre post kind

/-- **Main Item 2 Refinement Theorem (`refinedRoot_to_wholeProcessorRoot24`)**:
**derives** ALL THREE per-root refinement fields (`hDispatched`, `hMarker`, `hVaults`) of
`WholeProcessorRoot24` automatically from the unfolded pinned `AspisV2Pool` handlers in
`RefinedProcessorRoot24` + V1 owner-adopted SDK/runtime rows (`AdoptedV1SdkRows24`,
`ClusterRentMinRow24`)! -/
noncomputable def refinedRoot_to_wholeProcessorRoot24
    {program_id system masterKey : solana_pubkey.Pubkey}
    {natives : List NativeVaultSpec24} {nv : NativeVaultSpec24}
    {nfToBytes : Digest24 → Array U8 40#usize}
    {cellBytes : PoolCellBytes24} {refBytes : PoolRefBytes24} {cellLamports : PoolCellLamports24}
    {rent : solana_rent.Rent}
    (sdk : AdoptedV1SdkRows24 program_id system cellBytes refBytes cellLamports)
    (hRentRow : ClusterRentMinRow24 rent nv.rentMin)
    (hRentZeroPos : ∀ r0, solana_rent.Rent.minimum_balance rent 0#usize = .ok r0 → 1 ≤ r0.val)
    (hDistinctVaultKeys : ∀ nv' ∈ natives, nv' ≠ nv → nv'.vaultKey ≠ nv.vaultKey)
    (r : RefinedProcessorRoot24 program_id masterKey natives nv nfToBytes
      cellBytes refBytes cellLamports rent) :
    WholeProcessorRoot24 program_id poseidon24Ops masterKey natives nv nfToBytes := by
  rcases r with ⟨rPre, rPost, rKind, rWit⟩
  refine
    { pre := rPre
      post := rPost
      kind := rKind
      hDispatched := ?_
      hMarker := ?_
      vaultKindOther := fun _ => .neutral
      hVaults := ?_ }
  -- 1. Derive `hDispatched` directly from the actual `(accounts, ix)` witness
  · cases rWit with
    | nonPool _ => trivial
    | as2i _ _ _ _ _ _ _ _ _ _ _ => trivial
    | otherPoolOrV1 _ => trivial
    | as2d _ _ _ _ _ accounts ix hProc hMagic _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      exact ⟨accounts, ix, hProc, hMagic⟩
    | as2c _ accounts ix hProc hMagic _ _ _ _ _ _ _ _ _ =>
      exact ⟨accounts, ix, hProc, hMagic⟩
    | asq2 _ _ _ _ accounts ix hProc hMagic _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      exact ⟨accounts, ix, hProc, hMagic⟩
  -- 2. Derive `hMarker` (S1-pre, S1-post, S2) directly from unfolded pinned handlers
  · cases rWit with
    | nonPool hNonPool =>
      exact fun k hk => markerOccupied_preserved_nonPool hNonPool hk
    | as2i accounts ix _ _ sCreated hCreateCpi created master_image lane_images hWrite hEffLink =>
      obtain ⟨mAi, l0, l1, l2, l3, l4, l5, l6, l7, a0, a1, a2, a3, a4, a5, a6, a7,
        hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9, hPres⟩ :=
        write_initialize_accounts_24_unfold_and_preserve (program_id := program_id)
          accounts created master_image lane_images hWrite
      obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, e0, e1, e2, e3, e4, e5, e6, e7, e8⟩ :=
        hEffLink mAi l0 l1 l2 l3 l4 l5 l6 l7 a0 a1 a2 a3 a4 a5 a6 a7
          hr1 hr2 hr3 hr4 hr5 hr6 hr7 hr8 hr9
      have ⟨hM, _⟩ := hPres sCreated s1 s2 s3 s4 s5 s6 s7 s8 rPost e0 e1 e2 e3 e4 e5 e6 e7 e8
      exact fun k hk => hM k (markerOccupied_preserved_nonPool hCreateCpi hk)
    | otherPoolOrV1 hFrame =>
      exact hFrame.1
    | as2d laneId owner amount assetId salt accounts ix _ _ sPagePrep sSettled hPagePrepCpi
        hPagePrepVaultSame token_start amountU32 hAmtEq identity nativeSlice plan0 planAdj upd
        hPlan hVaultMatch hAdj hSettle hSysCpi hReadback wIdx cLen mode inputs hWrite hWriteLink =>
      obtain ⟨three, ai1, hThree, hAi1, _, _, hP0Vault, hP0Amt, hP0Bef, hP0Add⟩ :=
        plan_native_deposit_transfer_sound sdk.pubkeyEq sdk.lamportsCarried sdk.dataIsEmpty
          program_id masterKey identity nativeSlice amountU32 rent plan0 hPlan
      obtain ⟨hKeyEq, hMatchPre⟩ := hVaultMatch three ai1 hThree hAi1
      obtain ⟨p', hPEq, hPV, hPA, hPB, hPAdd⟩ :=
        adjust_deposit_transfer_plan_native_preserves_vault plan0 upd _ hAdj
      cases hPEq
      have ⟨hMSettle, _⟩ := settle_deposit_transfer_native_sound
        processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
        sdk.pubkeyEq program_id () () accounts token_start planAdj amount.val (natives := natives)
        (nv := nv) sPagePrep sSettled (hPV.trans (hP0Vault.trans hKeyEq))
        (by rw [hPB, hP0Bef, hMatchPre.2.1, hKeyEq, hPagePrepVaultSame])
        (by rw [hPA, hP0Amt, hAmtEq]) (by rw [hPAdd, hPB, hPA]; exact hP0Add)
        hSettle hSysCpi hReadback
      obtain ⟨laneAi, pageAi, page_idx, page_write, hLIdx, hPIdx, hWL, hWP, hWPres⟩ :=
        write_deposit_accounts_24_unfold_and_preserve (program_id := program_id)
          accounts wIdx cLen mode inputs hWrite
      obtain ⟨sMid, hEffL, hEffP⟩ := hWriteLink laneAi pageAi page_idx page_write hLIdx hPIdx hWL hWP
      have ⟨hMW, _⟩ := hWPres sSettled sMid rPost hEffL hEffP
      exact fun k hk => hMW k (hMSettle k (markerOccupied_preserved_nonPool hPagePrepCpi hk))
    | as2c seq accounts ix _ _ sCreated hCreateCpi checkpoint master ckLen ckImg mImg hWrite hWriteLink =>
      have ⟨_, _, hPres⟩ := write_checkpoint_accounts_24_unfold_and_preserve (program_id := program_id)
        checkpoint master ckLen ckImg mImg hWrite
      obtain ⟨sMid, hEffC, hEffM⟩ := hWriteLink
      have ⟨hMW, _⟩ := hPres sCreated sMid rPost hEffC hEffM
      exact fun k hk => hMW k (markerOccupied_preserved_nonPool hCreateCpi hk)
    | asq2 laneId pub reqSeq hPair accounts ix _ _ sMarkerPrep sSettled hMarkerPrepCpi
        hMarkerPrepVaultSame master_acct hMasterKey master req hPayMatch token_start vault_hints
        wdOpt feeOpt hPlan hVaultMatch hSettle hSettleLink payer marker sys created_marker_len
        hMarkerMatch hPrep lane_old_root lane_bytes next_root next_pair_index page_mode
        marker_index hMarkerIdx hWrite hWriteLink =>
      -- B1 uniqueness + S1-pre from `prepare_marker_account_24_sound`
      have ⟨hDerived, _, hNotOccPre⟩ :=
        prepare_marker_account_24_sound
          processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
          sdk.pubkeyEq sdk.borrowCarried rPre () () program_id master_acct
          master.identity.asset_mint master.bump (nfToBytes pub.nullifier)
          payer marker sys rent created_marker_len hMarkerMatch hPrep
      rw [hMasterKey] at hDerived
      -- S2 across custody settlement
      have ⟨hMCustody, _⟩ :=
        settle_custody_w24_native_sound sdk.pubkeyEq sdk.lamportsCarried sdk.dataIsEmpty
          rent hRentRow hRentZeroPos hDistinctVaultKeys accounts master_acct master req
          token_start vault_hints wdOpt feeOpt sMarkerPrep sSettled hVaultMatch hPlan hSettleLink
      -- S1-post + S2 across `write_terminal_state_w24`
      obtain ⟨laneAi, pageAi, markerAi, page_idx, page_write, mSlice,
        hLIdx, hPIdx, hMIdx2, hImgEq, hWL, hWP, hWM, hWPres⟩ :=
        write_terminal_state_w24_s1_s2_and_vaults (program_id := program_id)
          accounts lane_old_root lane_bytes next_root next_pair_index page_mode
          (nfToBytes pub.nullifier) marker_index created_marker_len hWrite
      have hMEq : markerAi = marker := Result.ok_injective (hMIdx2.symm.trans hMarkerIdx)
      subst hMEq
      obtain ⟨s1, s2, hEffL, hEffP, hEffM, hMOwn, hMLen⟩ :=
        hWriteLink laneAi pageAi markerAi page_idx page_write mSlice
          hLIdx hPIdx hMIdx2 hImgEq hWL hWP hWM
      have ⟨hOccPost, _, hFrameM⟩ := write_marker_image_sets_occupied hMOwn hMLen hImgEq hEffM
      have ⟨hMP, _⟩ := write_root_page_24_preserves_markers_and_vaults (program_id := program_id) hEffP
      refine ⟨markerAi.key, hDerived, hNotOccPre, hOccPost, ?_⟩
      intro k hkPre
      have hNe : k ≠ markerAi.key := fun hEq => hNotOccPre (hEq ▸ hkPre)
      have hk1 := markerOccupied_preserved_nonPool hMarkerPrepCpi hkPre
      have hk2 := hMCustody k hk1
      have hk3 := write_gt48_preserves_markerOccupied (by decide) hEffL hk2
      have hk4 := hMP k hk3
      exact markerOccupied_preserved_other_write hEffM hNe hk4
  -- 3. Derive `hVaults` directly from unfolded pinned handlers for ALL `nv' ∈ natives`
  · intro nv' hMem hSafePre
    cases rWit with
    | nonPool hNonPool =>
      have ⟨hSafePost, hGe⟩ := nativeVault_preserved_nonPool hNonPool hSafePre
      exact ⟨hSafePost, by split_ifs <;> exact hGe⟩
    | as2i accounts ix _ _ sCreated hCreateCpi created master_image lane_images hWrite hEffLink =>
      have ⟨hSafe1, hGe1⟩ := nativeVault_preserved_nonPool hCreateCpi hSafePre
      obtain ⟨mAi, l0, l1, l2, l3, l4, l5, l6, l7, a0, a1, a2, a3, a4, a5, a6, a7,
        hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9, hPres⟩ :=
        write_initialize_accounts_24_unfold_and_preserve (program_id := program_id)
          accounts created master_image lane_images hWrite
      obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, e0, e1, e2, e3, e4, e5, e6, e7, e8⟩ :=
        hEffLink mAi l0 l1 l2 l3 l4 l5 l6 l7 a0 a1 a2 a3 a4 a5 a6 a7
          hr1 hr2 hr3 hr4 hr5 hr6 hr7 hr8 hr9
      have ⟨_, hVW⟩ := hPres sCreated s1 s2 s3 s4 s5 s6 s7 s8 rPost e0 e1 e2 e3 e4 e5 e6 e7 e8
      have ⟨hSafe2, hL2⟩ := hVW nv' hSafe1
      exact ⟨hSafe2, by split_ifs <;> (rw [hL2]; exact hGe1)⟩
    | otherPoolOrV1 hFrame =>
      have ⟨hSafePost, hGe⟩ := hFrame.2 nv' hMem hSafePre
      exact ⟨hSafePost, by split_ifs <;> exact hGe⟩
    | as2d laneId owner amount assetId salt accounts ix _ _ sPagePrep sSettled hPagePrepCpi
        hPagePrepVaultSame token_start amountU32 hAmtEq identity nativeSlice plan0 planAdj upd
        hPlan hVaultMatch hAdj hSettle hSysCpi hReadback wIdx cLen mode inputs hWrite hWriteLink =>
      have ⟨hSafe1, hGe1⟩ := nativeVault_preserved_nonPool hPagePrepCpi hSafePre
      obtain ⟨three, ai1, hThree, hAi1, _, _, hP0Vault, hP0Amt, hP0Bef, hP0Add⟩ :=
        plan_native_deposit_transfer_sound sdk.pubkeyEq sdk.lamportsCarried sdk.dataIsEmpty
          program_id masterKey identity nativeSlice amountU32 rent plan0 hPlan
      obtain ⟨hKeyEq, hMatchPre⟩ := hVaultMatch three ai1 hThree hAi1
      obtain ⟨p', hPEq, hPV, hPA, hPB, hPAdd⟩ :=
        adjust_deposit_transfer_plan_native_preserves_vault plan0 upd _ hAdj
      cases hPEq
      have ⟨_, hVSettle⟩ := settle_deposit_transfer_native_sound
        processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
        sdk.pubkeyEq program_id () () accounts token_start planAdj amount.val (natives := natives)
        (nv := nv) sPagePrep sSettled (hPV.trans (hP0Vault.trans hKeyEq))
        (by rw [hPB, hP0Bef, hMatchPre.2.1, hKeyEq, hPagePrepVaultSame])
        (by rw [hPA, hP0Amt, hAmtEq]) (by rw [hPAdd, hPB, hPA]; exact hP0Add)
        hSettle hSysCpi hReadback
      have ⟨hSafe2, hBal2⟩ := hVSettle nv' hMem hSafe1
      obtain ⟨laneAi, pageAi, page_idx, page_write, hLIdx, hPIdx, hWL, hWP, hWPres⟩ :=
        write_deposit_accounts_24_unfold_and_preserve (program_id := program_id)
          accounts wIdx cLen mode inputs hWrite
      obtain ⟨sMid, hEffL, hEffP⟩ := hWriteLink laneAi pageAi page_idx page_write hLIdx hPIdx hWL hWP
      have ⟨_, hVW⟩ := hWPres sSettled sMid rPost hEffL hEffP
      have ⟨hSafe3, hL3⟩ := hVW nv' hSafe2
      refine ⟨hSafe3, ?_⟩
      by_cases hEqNv : nv' = nv
      · subst hEqNv
        simp only [↓reduceIte, WholeRootKind24.toVaultKind] at hBal2 ⊢
        rw [hL3]; rw [hPagePrepVaultSame] at hBal2; exact hBal2
      · simp only [hEqNv, ↓reduceIte] at hBal2 ⊢
        rw [hL3]; omega
    | as2c seq accounts ix _ _ sCreated hCreateCpi checkpoint master ckLen ckImg mImg hWrite hWriteLink =>
      have ⟨hSafe1, hGe1⟩ := nativeVault_preserved_nonPool hCreateCpi hSafePre
      have ⟨_, _, hPres⟩ := write_checkpoint_accounts_24_unfold_and_preserve (program_id := program_id)
        checkpoint master ckLen ckImg mImg hWrite
      obtain ⟨sMid, hEffC, hEffM⟩ := hWriteLink
      have ⟨_, hVW⟩ := hPres sCreated sMid rPost hEffC hEffM
      have ⟨hSafe2, hL2⟩ := hVW nv' hSafe1
      exact ⟨hSafe2, by split_ifs <;> (rw [hL2]; exact hGe1)⟩
    | asq2 laneId pub reqSeq hPair accounts ix _ _ sMarkerPrep sSettled hMarkerPrepCpi
        hMarkerPrepVaultSame master_acct hMasterKey master req hPayMatch token_start vault_hints
        wdOpt feeOpt hPlan hVaultMatch hSettle hSettleLink payer marker sys created_marker_len
        hMarkerMatch hPrep lane_old_root lane_bytes next_root next_pair_index page_mode
        marker_index hMarkerIdx hWrite hWriteLink =>
      have ⟨hSafe1, hGe1⟩ := nativeVault_preserved_nonPool hMarkerPrepCpi hSafePre
      have ⟨_, hVCustody⟩ :=
        settle_custody_w24_native_sound sdk.pubkeyEq sdk.lamportsCarried sdk.dataIsEmpty
          rent hRentRow hRentZeroPos hDistinctVaultKeys accounts master_acct master req
          token_start vault_hints wdOpt feeOpt sMarkerPrep sSettled hVaultMatch hPlan hSettleLink
      have ⟨hSafe2, hBal2⟩ := hVCustody nv' hMem hSafe1
      obtain ⟨laneAi, pageAi, markerAi, page_idx, page_write, mSlice,
        hLIdx, hPIdx, hMIdx2, hImgEq, hWL, hWP, hWM, _⟩ :=
        write_terminal_state_w24_s1_s2_and_vaults (program_id := program_id)
          accounts lane_old_root lane_bytes next_root next_pair_index page_mode
          (nfToBytes pub.nullifier) marker_index created_marker_len hWrite
      obtain ⟨s1, s2, hEffL, hEffP, hEffM, _, _⟩ :=
        hWriteLink laneAi pageAi markerAi page_idx page_write mSlice
          hLIdx hPIdx hMIdx2 hImgEq hWL hWP hWM
      have ⟨_, hVP⟩ := write_root_page_24_preserves_markers_and_vaults (program_id := program_id) hEffP
      have ⟨hSafe3, hL3⟩ := write_pos_preserves_nativeVault (by decide) hEffL hSafe2
      have ⟨hSafe4, hL4⟩ := hVP nv' hSafe3
      have ⟨hSafe5, hL5⟩ := write_pos_preserves_nativeVault (by decide) hEffM hSafe4
      refine ⟨hSafe5, ?_⟩
      by_cases hEqNv : nv' = nv
      · subst hEqNv
        simp only [↓reduceIte, WholeRootKind24.toVaultKind] at hBal2 ⊢
        rw [hL5, hL4, hL3]
        rw [hMarkerPrepVaultSame, hPayMatch.1, hPayMatch.2] at hBal2
        exact hBal2
      · simp only [hEqNv, ↓reduceIte] at hBal2 ⊢
        rw [hL5, hL4, hL3]; omega

/-- One atomic transaction over refined handler-unfolded root steps. -/
structure RefinedProcessorTx24 (program_id system masterKey : solana_pubkey.Pubkey)
    (natives : List NativeVaultSpec24) (nv : NativeVaultSpec24)
    (nfToBytes : Digest24 → Array U8 40#usize)
    (cellBytes : PoolCellBytes24) (refBytes : PoolRefBytes24) (cellLamports : PoolCellLamports24)
    (rent : solana_rent.Rent) where
  pre : PhysicalAccountState24
  entry : PhysicalAccountState24
  tentative : PhysicalAccountState24
  post : PhysicalAccountState24
  committed : Bool
  roots : List (RefinedProcessorRoot24 program_id masterKey natives nv nfToBytes
    cellBytes refBytes cellLamports rent)
  hPreprocess : committed = true → PreprocessFeePayerOwnerRow24 system pre entry
  hCommitAfter : committed = true → post = tentative
  hRootsThread : committed = true → Sequence (·.pre) (·.post) roots entry tentative
  hRollback : committed = false → FailedTransactionRollbackRow24 system pre post

/-- Projected committed forest steps from a refined transaction trace. -/
def refinedTraceForestSteps {program_id system masterKey : solana_pubkey.Pubkey}
    {natives : List NativeVaultSpec24} {nv : NativeVaultSpec24}
    {nfToBytes : Digest24 → Array U8 40#usize}
    {cellBytes : PoolCellBytes24} {refBytes : PoolRefBytes24} {cellLamports : PoolCellLamports24}
    {rent : solana_rent.Rent}
    (txs : List (RefinedProcessorTx24 program_id system masterKey natives nv nfToBytes
      cellBytes refBytes cellLamports rent)) : List (PinnedForestStep24 poseidon24Ops) :=
  txs.flatMap fun tx =>
    if tx.committed then tx.roots.map (fun r => r.kind.toForestStep) else []

/-- Complete refined whole-processor trace where `hDispatched`, `hMarker`, and `hVaults` are
discharged from pinned `AspisV2Pool/Funs.lean`, leaving `hForestValid` as the named open premise
`PhysicalForestDecodeOpenPremise`. -/
structure RefinedProcessorTrace24 (program_id system masterKey : solana_pubkey.Pubkey)
    (natives : List NativeVaultSpec24) (nv : NativeVaultSpec24)
    (cellBytes : PoolCellBytes24) (refBytes : PoolRefBytes24) (cellLamports : PoolCellLamports24)
    (rent : solana_rent.Rent) where
  hNvMem : nv ∈ natives
  hDistinctVaultKeys : ∀ nv' ∈ natives, nv' ≠ nv → nv'.vaultKey ≠ nv.vaultKey
  sInit : PhysicalAccountState24
  sAfter : PhysicalAccountState24
  nfToBytes : Digest24 → Array U8 40#usize
  hNfToBytesInj : Function.Injective nfToBytes
  txs : List (RefinedProcessorTx24 program_id system masterKey natives nv nfToBytes
    cellBytes refBytes cellLamports rent)
  hThread : Sequence (·.pre) (·.post) txs sInit sAfter
  hVaultInitSafe : AllNativeVaultsSafe24 program_id natives sInit
  /-- Named open premise linking physical account bytes to the algebraic forest trace. -/
  hForestValid : PhysicalForestDecodeOpenPremise (refinedTraceForestSteps txs)

private theorem sequence_map_v4 {α β S : Type} (preA : α → S) (postA : α → S)
    (preB : β → S) (postB : β → S) (f : α → β)
    (hPre : ∀ a, preB (f a) = preA a) (hPost : ∀ a, postB (f a) = postA a)
    {xs : List α} {s0 s1 : S}
    (hSeq : Sequence preA postA xs s0 s1) :
    Sequence preB postB (xs.map f) s0 s1 := by
  induction xs generalizing s0 with
  | nil => exact hSeq
  | cons x rest ih =>
    obtain ⟨h1, hRest⟩ := hSeq
    exact ⟨by rw [hPre]; exact h1, by rw [hPost]; exact ih hRest⟩

/-- **Trace-Level Compilation (`refinedTrace_to_wholeProcessorTrace24`)**:
compiles any `RefinedProcessorTrace24` directly into `WholeProcessorTrace24`, preserving the exact
committed `LedgerEvent24` list, `sInit`, `sAfter`, and `txs` structure. -/
noncomputable def refinedTrace_to_wholeProcessorTrace24
    {program_id system masterKey : solana_pubkey.Pubkey}
    {natives : List NativeVaultSpec24} {nv : NativeVaultSpec24}
    {cellBytes : PoolCellBytes24} {refBytes : PoolRefBytes24} {cellLamports : PoolCellLamports24}
    {rent : solana_rent.Rent}
    (sdk : AdoptedV1SdkRows24 program_id system cellBytes refBytes cellLamports)
    (hRentRow : ClusterRentMinRow24 rent nv.rentMin)
    (hRentZeroPos : ∀ r0, solana_rent.Rent.minimum_balance rent 0#usize = .ok r0 → 1 ≤ r0.val)
    (tr : RefinedProcessorTrace24 program_id system masterKey natives nv
      cellBytes refBytes cellLamports rent) :
    WholeProcessorTrace24 program_id system masterKey natives nv := by
  let mapRoot := refinedRoot_to_wholeProcessorRoot24 (masterKey := masterKey)
    (nfToBytes := tr.nfToBytes) sdk hRentRow hRentZeroPos tr.hDistinctVaultKeys
  let mapTx : RefinedProcessorTx24 program_id system masterKey natives nv tr.nfToBytes
      cellBytes refBytes cellLamports rent →
      WholeProcessorTx24 program_id system poseidon24Ops masterKey natives nv tr.nfToBytes :=
    fun tx =>
      { pre := tx.pre
        entry := tx.entry
        tentative := tx.tentative
        post := tx.post
        committed := tx.committed
        roots := tx.roots.map mapRoot
        hPreprocess := tx.hPreprocess
        hCommitAfter := tx.hCommitAfter
        hRootsThread := fun hc =>
          sequence_map_v4 _ _ _ _ mapRoot (fun _ => rfl) (fun _ => rfl) (tx.hRootsThread hc)
        hRollback := tx.hRollback }
  have hStepsEq : wholeTraceForestSteps (tr.txs.map mapTx) = refinedTraceForestSteps tr.txs := by
    unfold wholeTraceForestSteps refinedTraceForestSteps
    rw [List.flatMap_map]
    congr 1
    funext tx
    dsimp only [mapTx, Function.comp]
    split_ifs <;> simp [List.map_map, mapRoot, refinedRoot_to_wholeProcessorRoot24]
  exact
    { hNvMem := tr.hNvMem
      sInit := tr.sInit
      sAfter := tr.sAfter
      nfToBytes := tr.nfToBytes
      hNfToBytesInj := tr.hNfToBytesInj
      txs := tr.txs.map mapTx
      hThread := sequence_map_v4 _ _ _ _ mapTx (fun _ => rfl) (fun _ => rfl) tr.hThread
      hVaultInitSafe := tr.hVaultInitSafe
      hForestValid := by rw [hStepsEq]; exact tr.hForestValid }

/-- Committed ledger events of a refined whole-processor trace. -/
def refinedTraceEvents24 {program_id system masterKey : solana_pubkey.Pubkey}
    {natives : List NativeVaultSpec24} {nv : NativeVaultSpec24}
    {cellBytes : PoolCellBytes24} {refBytes : PoolRefBytes24} {cellLamports : PoolCellLamports24}
    {rent : solana_rent.Rent}
    (tr : RefinedProcessorTrace24 program_id system masterKey natives nv
      cellBytes refBytes cellLamports rent) : List LedgerEvent24 :=
  forestTraceEvents24 poseidon24Ops (genesisForestSnapshot24 poseidon24Ops)
    (refinedTraceForestSteps tr.txs)

theorem refinedTrace_events_eq_whole
    {program_id system masterKey : solana_pubkey.Pubkey}
    {natives : List NativeVaultSpec24} {nv : NativeVaultSpec24}
    {cellBytes : PoolCellBytes24} {refBytes : PoolRefBytes24} {cellLamports : PoolCellLamports24}
    {rent : solana_rent.Rent}
    (sdk : AdoptedV1SdkRows24 program_id system cellBytes refBytes cellLamports)
    (hRentRow : ClusterRentMinRow24 rent nv.rentMin)
    (hRentZeroPos : ∀ r0, solana_rent.Rent.minimum_balance rent 0#usize = .ok r0 → 1 ≤ r0.val)
    (tr : RefinedProcessorTrace24 program_id system masterKey natives nv
      cellBytes refBytes cellLamports rent) :
    forestTraceEvents24 poseidon24Ops (genesisForestSnapshot24 poseidon24Ops)
      (wholeTraceForestSteps (refinedTrace_to_wholeProcessorTrace24 sdk hRentRow hRentZeroPos tr).txs) =
      refinedTraceEvents24 tr := by
  unfold refinedTraceEvents24 refinedTrace_to_wholeProcessorTrace24
  dsimp only
  congr 1
  unfold wholeTraceForestSteps refinedTraceForestSteps
  rw [List.flatMap_map]
  congr 1
  funext tx
  split_ifs <;> simp [List.map_map, refinedRoot_to_wholeProcessorRoot24]

#print axioms lane_account_24_bytes_eq
#print axioms page_one_root_prefix_24_eq
#print axioms page_two_root_prefix_24_eq
#print axioms write_gt48_preserves_markerOccupied
#print axioms write_pos_preserves_nativeVault
#print axioms plan_custody_transfers_w24_private_transfer_native_sound
#print axioms settle_custody_w24_none_native_unfold
#print axioms settle_custody_w24_native_none_unfold
#print axioms settle_custody_w24_native_native_unfold
#print axioms settle_custody_w24_native_sound
#print axioms plan_native_deposit_transfer_sound
#print axioms adjust_deposit_transfer_plan_native_preserves_vault
#print axioms validate_exact_native_deposit_delta_sound
#print axioms settle_deposit_transfer_native_sound
#print axioms write_root_page_24_preserves_markers_and_vaults
#print axioms write_deposit_accounts_24_unfold_and_preserve
#print axioms write_checkpoint_accounts_24_unfold_and_preserve
#print axioms write_initialize_accounts_24_unfold_and_preserve
#print axioms write_terminal_marker_image_val_eq
#print axioms write_terminal_state_w24_s1_s2_and_vaults
#print axioms refinedRoot_to_wholeProcessorRoot24
#print axioms refinedTrace_to_wholeProcessorTrace24

end V2.Funds4.NativePoolHandlers24
