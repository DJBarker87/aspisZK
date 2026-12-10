import E2EPoolDispatch32
import AspisGenesisPrefix27
import AspisRolloverPrefix30
import AspisPoolMarkerCreationCalls
import AspisPoolLoggedSeed28
import AspisVaultTerminalConfig8
import contracts.AccountWriteBoundary_poolWriteData

/-!
# E2ECheckpointRootInvariant — M-F1-6 Part (1): Accepted Anchor Roots Came From Earlier Pool Checkpoints

Proves Part (1) of `docs/end-to-end/E2E-SCOPE.md` row **M-F1-6 (`checkpoint_tree_sequence_invariant`)**
on the real `AspisX2` state layout (192 B `ASC8` checkpoints, 384 B `ASM8` master, 768 B `ASL8`
8-lane incremental Merkle trees, 8256 B `ASPR` root-history pages, 208 B `ASNM` nullifier markers),
reusing the `gm-dsinv5`-repaired `Transactions13` / `PoolBorrowCarried` + per-root `EntryData`
architecture and discharging `PoolRootSourceF16` from `processAt7_dispatch_faithful_f16`
(via ADOPTED per-invocation `AspisContracts.RuntimeFaithfulPool33` and
`processTraceAt7_logged_writes_and_transfers_ok` in `PoolInvocationEnv7.lean`):

- **NO single-snapshot all-states quantifier** and **NO 0-argument stack-height / Clock / Rent
  constants** anywhere in any premise.
- Covers **ALL 4 Pool instructions** (`AS8I` `initialize`, `AS8C` `checkpoint`, `AS8D` `deposit`,
  `ASQ8` `terminal`), **BOTH SPL and Native SOL**, **BOTH `PrivateTransfer` and `Withdrawal`**,
  arbitrary non-Pool root calls (with nested Pool CPIs rejected via adopted per-invocation
  `RuntimePoolNestedOutcome15At7`), and failed/rolled-back transactions (`FailedTransactionRow43`).
- Every hypothesis is explicitly classified:
  - **Adopted**: `PoolBorrowCarried`, `PoolLamportsCarried`, `AccountWriteBoundary.poolWriteData`,
    `AccountWriteBoundary.poolFrame12`, `AccountWriteBoundary.transferLamportsPoolFnV2`,
    `PoolCpiOwnerWriteRow` / `AtomPoolOwnerWrite` (`CandidateRuntimePoolOwnerWrite`, 8 Dec),
    `RuntimeFaithfulPool33` (9 Dec, with `processTraceAt7_logged_writes_and_transfers_ok`),
    `RuntimePoolNestedOutcome15At7` (9 Dec), `SystemBuilders12`, `SdkInstructionBuilders.*Writable`,
    `SdkTypeModels.poolPubkeyEq`, `SdkTypeModels.poolPubkeyBytes`, `poolAccountInfoClone`,
    `poolAccountMeta`, `RuntimeCpi.poolInvokeUnsignedFrame`, `RuntimeCpi.poolInvokeSignedFrame`,
    `RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne`, `RuntimeCpi_S2TrustedSdkBorrow.copyOneFrame`,
    `RuntimeCpi_RuntimeReturnData.invokeForReturnData`, `RuntimeCpi.poolInvokeFrame`,
    `FailedTransactionRow43`, `preprocess13`.
  - **Discharged from per-invocation `processAt7 env` (third pass)**:
    - `PoolRootSourceF16`, `DataOwnerFaithfulLogs`, `DataOwnerFaithfulTerminal` are **PROVED**
      from `PoolRootEntrypointF16 env` via `poolRootSourceF16_of_entrypoint`
      (`processAt7_dispatch_faithful_f16` + `run32_to_run30_data_owner`).
  - **Open named (NOT claimed adopted)**:
    - `ForeignZeroAssignAtom` / `ForeignZeroAssignCpi` (non-Pool owner assignment to `pool` leaves data zeroed),
    - `WriteLogInBounds32` (per-root bounds `stop ≤ live_len` at each `.WRITE` in a committed 32-bit log),
    - `BoxArrayFromVec8` (Rust stdlib `Vec::into_boxed_slice` + `Box<[T; 8]>::try_from`).

**Headline 1 (`checkpoint_root_sequence_invariant`)**:
Over any `Transactions13 ts before after` starting from a pre-init state with no Pool-owned `ASC8`
checkpoints for `master` (`PreInitNoCheckpoints pool masterBytes before`) — and corollary
`checkpoint_root_sequence_invariant_from_initialize` starting with an `AS8I` transaction — every
anchor root (`anchor_root`, `anchor_sequence`) accepted by any committed terminal root
(`PrivateTransfer` or `Withdrawal`, SPL or native) targeting `master` in `ts` equals the exact
8-lane global root `pool_v1_pair_forest_global_root_v1` (`= forestSuperRoot poolCompress laneRoots`)
of an earlier committed `AS8C` checkpoint in `ts` read from the Pool's 8 live `ASL8` lane accounts.

Zero `sorry`, zero `native_decide`, zero new axioms.
-/

set_option autoImplicit false
noncomputable section

namespace AspisE2E.CheckpointRoots

open Aeneas Aeneas.Std AspisX2
open AspisRefine.Pool AspisRefine.Payment
open AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30 AspisRefine.Pool.Faithful31
open AspisRefine.Pool.Combined32 AspisRefine.Pool.Faithful32
open AspisRefine.Pool.InvocationEnv7
open AspisSequenceInvariants.NativeBounds32
open AspisRefine.Pool.VaultConfig AspisRefine.Pool.VaultConfig.Write6
open AspisRefine.Pool.VaultConfig.Handlers12 AspisRefine.Pool.VaultConfig.Prefix8
open AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.Pool.VaultCons.Trace6
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix18 AspisRefine.BorrowFix43 AspisRefine.BorrowFix44
open AspisRefine.State.Log5 AspisRefine.State.Runtime6 AspisRefine.State.Fold8
open AspisRefine.State.MarkerFold33
open AspisRefine.PoolHash1 AspisRefine.PoolHash2 AspisRefine.PoolHash3 AspisRefine.PoolHash3.Cert
open AspisRefine.PoolHash4 AspisRefine.PoolHash27 AspisRefine.PoolHash30
open AspisE2E.MerkleForest AspisE2E.ForestBase AspisE2E.PoolDispatch32

attribute [local instance] Classical.propDecidable

local notation "solana" =>
  processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-! ## 1. Magic-Byte Disjointness, Write-Data Helpers & Checkpoint Codec Roundtrip -/

/-- Helper: extracts the exact 4-byte prefix `bytes.val.take 4 = magic.val` from a successful
magic check `bytes[..4] != magic` returning `false`. -/
theorem slice_eq_magic_take4
    (bytes s s1 : Slice U8) (magic : Array U8 4#usize)
    (hSlice : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
      bytes { «end» := 4#usize } = .ok s)
    (hMagic : core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice U8)) magic () = .ok s1)
    (hNeFalse : core.cmp.PartialEq.ne.trait_default
      (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) s s1 = .ok false) :
    bytes.val.take 4 = magic.val := by
  have hsEq : s.val = bytes.val.take 4 := by
    simp only [core.slice.index.Slice.index] at hSlice
    unfold core.slice.index.SliceIndexRangeToUsizeSlice.index at hSlice
    dsimp only at hSlice
    split at hSlice
    · have he := Result.ok_injective hSlice
      rw [← he]
      simp [Slice.val, Slice.from, List.slice, Data.ListN.ListN.from_to_inverse]
    · exact False.elim (fail_not_ok hSlice)
  have hs1Eq : s1.val = magic.val := by
    simp only [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
      core.slice.index.SliceIndexRangeFullSlice] at hMagic
    have he := Result.ok_injective hMagic
    rw [← he]
    simp [Array.to_slice, Slice.val, Slice.from, Data.ListN.ListN.from_to_inverse]
  unfold core.cmp.PartialEq.ne.trait_default at hNeFalse
  change (do let b ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s s1; Result.ok (!b)) = .ok false at hNeFalse
  rw [byte_slice_eq3, bind_tc_ok] at hNeFalse
  have hDec : decide (s = s1) = true := by
    have := Result.ok_injective hNeFalse
    cases hd : decide (s = s1) <;> simp_all
  have hsSame : s = s1 := of_decide_eq_true hDec
  exact hsEq.symm.trans ((congrArg Slice.val hsSame).trans hs1Eq)

/-- Every decoded `ASC8` checkpoint has byte 2 equal to `'C' = 67#u8`. -/
theorem decode_checkpoint_byte2_67
    (bytes : Slice U8)
    (ck : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestCheckpointV1)
    (h : aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_checkpoint_v1 bytes =
      .ok (.Ok ck)) :
    bytes.val[2]? = some 67#u8 := by
  have hLen := decode_checkpoint_len_192 bytes ck h
  unfold aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_checkpoint_v1 at h
  dsimp only at h
  have hLenEq : (Slice.len bytes !=
      aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES) = false := by
    rw [bne_eq_false_iff_eq]
    apply UScalar.eq_of_val_eq
    simpa [Slice.len,
      aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES] using hLen
  rw [hLenEq] at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨s, hs, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨s1, hs1, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨b, hb, h⟩ := bind_ok_inv _ _ _ h
  cases b with
  | true => simp at h
  | false =>
    have hT := slice_eq_magic_take4 bytes s s1
      aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_CHECKPOINT_MAGIC hs hs1 hb
    have h2 : (bytes.val.take 4)[2]? = some 67#u8 := by
      rw [hT]
      unfold aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_CHECKPOINT_MAGIC
      simp [Array.make_val]
    simpa [List.getElem?_take] using h2

/-- Every decoded `ASL8` lane (via `decode_lane_bytes_from_program_invariant_v1`) has byte 2 equal to `'L' = 76#u8`. -/
theorem decode_lane_inv_byte2_76
    (bytes : Slice U8) (master : solana_pubkey.Pubkey) (expected_lane bump : U8)
    (lane : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1)
    (h : pair_forest.decode_lane_bytes_from_program_invariant_v1 bytes master expected_lane bump =
      .ok (.Ok lane)) :
    bytes.val[2]? = some 76#u8 := by
  have hLen := decode_lane_inv_len_768 bytes master expected_lane bump lane h
  unfold pair_forest.decode_lane_bytes_from_program_invariant_v1 at h
  rw [lane_bytes_const_768, bind_ok] at h
  have hLenEq : (Slice.len bytes != 768#usize) = false := by
    rw [bne_eq_false_iff_eq]
    apply UScalar.eq_of_val_eq
    simpa [Slice.len] using hLen
  rw [hLenEq] at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨s, hs, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨s1, hs1, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨b, hb, h⟩ := bind_ok_inv _ _ _ h
  cases b with
  | true =>
    simp only [↓reduceIte] at h
    obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
    cases Result.ok_injective h
  | false =>
    have hT := slice_eq_magic_take4 bytes s s1
      aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_MAGIC hs hs1 hb
    have h2 : (bytes.val.take 4)[2]? = some 76#u8 := by
      rw [hT]
      unfold aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_MAGIC
      simp [Array.make_val]
    simpa [List.getElem?_take] using h2

/-- Using ADOPTED `AccountWriteBoundary.poolWriteData`, a write at `0..stop` with
`stop = bytes.length` preserves the target's total length and sets its prefix to `bytes.val`. -/
theorem write_zero_prefix_and_len
    (w : WriteDataPostState)
    (writeData : AspisContracts.AccountWriteBoundary.poolWriteData w)
    (a : solana_account_info.AccountInfo) (stop : Usize) (bytes : Slice U8)
    (before : PhysicalAccountState)
    (hStopEq : stop.val = bytes.val.length)
    (hInBounds : stop.val ≤ (before a.key).copied_data.deref.val.length)
    (hWriteOk : account_write.write_account_data_v1 a 0#usize stop bytes = .ok (.Ok ())) :
    (w a 0#usize stop bytes before a.key).copied_owner = (before a.key).copied_owner ∧
    (w a 0#usize stop bytes before a.key).copied_data.deref.val =
      bytes.val ++ (before a.key).copied_data.deref.val.drop stop.val ∧
    (w a 0#usize stop bytes before a.key).copied_data.deref.val.length =
      (before a.key).copied_data.deref.val.length ∧
    stop.val ≤ (w a 0#usize stop bytes before a.key).copied_data.deref.val.length ∧
    (∀ k, k ≠ a.key → w a 0#usize stop bytes before k = before k) := by
  have hwd := writeData a 0#usize stop bytes before (Nat.zero_le _) (by simpa using hStopEq) hInBounds hWriteOk
  obtain ⟨hOwn, _, hData, hFrame⟩ := hwd
  simp only [UScalar.ofNatCore_val_eq, List.take_zero, List.nil_append] at hData
  have hLen : (w a 0#usize stop bytes before a.key).copied_data.deref.val.length =
      (before a.key).copied_data.deref.val.length := by
    rw [hData, List.length_append, List.length_drop, ← hStopEq]
    omega
  exact ⟨hOwn, hData, hLen, hLen ▸ hInBounds, hFrame⟩

/-- Corollary: if the post-write length equals `bytes.val.length`, then the post-write slice equals
`bytes` verbatim (`drop stop = []`). -/
theorem write_zero_exact_slice_of_len
    (w : WriteDataPostState)
    (writeData : AspisContracts.AccountWriteBoundary.poolWriteData w)
    (a : solana_account_info.AccountInfo) (stop : Usize) (bytes : Slice U8)
    (before : PhysicalAccountState)
    (hStopEq : stop.val = bytes.val.length)
    (hInBounds : stop.val ≤ (before a.key).copied_data.deref.val.length)
    (hWriteOk : account_write.write_account_data_v1 a 0#usize stop bytes = .ok (.Ok ()))
    (hPostLen : (w a 0#usize stop bytes before a.key).copied_data.deref.val.length = bytes.val.length) :
    (w a 0#usize stop bytes before a.key).copied_data.deref = bytes := by
  obtain ⟨_, hData, hLen, _, _⟩ :=
    write_zero_prefix_and_len w writeData a stop bytes before hStopEq hInBounds hWriteOk
  have hPreLen : (before a.key).copied_data.deref.val.length = stop.val := by
    rw [← hLen, hPostLen, hStopEq]
  have hDrop : (before a.key).copied_data.deref.val.drop stop.val = [] :=
    List.drop_eq_nil_iff.mpr (Nat.le_of_eq hPreLen)
  rw [Slice.eq_iff]
  simpa [hDrop] using hData

/-- Corollary: if `bytes.val[2]? = some b` with `3 ≤ bytes.val.length`, then a `0..stop` write sets
byte 2 of the post-write data to `some b`. -/
theorem write_zero_byte2
    (w : WriteDataPostState)
    (writeData : AspisContracts.AccountWriteBoundary.poolWriteData w)
    (a : solana_account_info.AccountInfo) (stop : Usize) (bytes : Slice U8)
    (before : PhysicalAccountState) (b : U8)
    (hStopEq : stop.val = bytes.val.length)
    (hInBounds : stop.val ≤ (before a.key).copied_data.deref.val.length)
    (hWriteOk : account_write.write_account_data_v1 a 0#usize stop bytes = .ok (.Ok ()))
    (hb : bytes.val[2]? = some b) :
    (w a 0#usize stop bytes before a.key).copied_data.deref.val[2]? = some b := by
  obtain ⟨_, hData, _, _, _⟩ :=
    write_zero_prefix_and_len w writeData a stop bytes before hStopEq hInBounds hWriteOk
  rw [hData]
  have hlt : 2 < bytes.val.length := by
    by_contra hge
    have hnone : bytes.val[2]? = none := List.getElem?_eq_none (by omega)
    rw [hnone] at hb; cases hb
  rw [List.getElem?_append_left hlt]
  exact hb

/-- `processor.plan_fresh_program_pda` forbids any already-nonzero Pool-owned account (`PoolNonzeroAccount`). -/
theorem fresh_pda_not_pool_nonzero
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (cellBytes : PoolCellBytes)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (before : PhysicalAccountState)
    (pool : solana_pubkey.Pubkey)
    (a : solana_account_info.AccountInfo)
    (hOwnRead : a.owner = (before a.key).copied_owner)
    (hCell : cellBytes a.data = (before a.key).copied_data.deref)
    (expected : solana_pubkey.Pubkey) (exactBytes : Usize)
    (prep : processor.FreshPdaPreparationV1)
    (hPlan : processor.plan_fresh_program_pda a pool expected exactBytes = .ok (.Ok prep)) :
    ¬ PoolNonzeroAccount pool before a.key := by
  rintro ⟨hOwn, hNz⟩
  unfold processor.plan_fresh_program_pda at hPlan
  trace_steps hPlan
  all_goals
    try
      (have hNe : a.owner ≠ pool := by
         have hEqRes := eqRow a.owner pool
         simp_all
       exact hNe (hOwnRead.trans hOwn))
    try
      (have hData := borrow_data_carried cellBytes carried before a hCell _ _ _ (by assumption) (by assumption)
       have hZ := not_hasNonzeroByte_of_zeroed _ (by assumption)
       rw [hData] at hZ
       exact hZ hNz)

private theorem digest_is_canonical_loop_true (d : Digest12) (k : Usize) (hk : k.val ≤ 8)
    (h : aspis_statement.pool_v1.pair_forest_accounts.digest_is_canonical_loop d k = .ok true) :
    ∀ (j : Nat) (hj : j < 8), k.val ≤ j → (d.val[j]'(by simp; omega)).val < aspis_core.field.P.val := by
  intro j hj hkj
  have hkLt : k.val < 8 := by omega
  have hLen : Slice.len (Array.to_slice d) = 8#usize := by
    apply UScalar.val_eq_imp; simp [Array.to_slice, Slice.len]
  have hCond : k < 8#usize := by simpa only [UScalar.lt_equiv, UScalar.ofNatCore_val_eq] using hkLt
  have hIdx : Array.index_usize d k = .ok (d.val[k.val]'(by simp; omega)) := by
    simp [Array.index_usize, Array.getElem?_Usize_eq,
      List.getElem?_eq_getElem (show k.val < d.val.length by simp; omega)]
  unfold aspis_statement.pool_v1.pair_forest_accounts.digest_is_canonical_loop at h
  rw [loop.eq_1] at h
  obtain ⟨cf, hcf, h⟩ := bind_ok_inv _ _ _ h
  unfold aspis_statement.pool_v1.pair_forest_accounts.digest_is_canonical_loop.body at hcf
  simp only [lift, bind_ok, hLen, hCond, ↓reduceIte, hIdx] at hcf
  by_cases hBig : (d.val[k.val]'(by simp; omega)) ≥ aspis_core.field.P
  · simp only [hBig, ↓reduceIte, Result.ok.injEq] at hcf
    subst hcf; simp at h
  · simp only [hBig, ↓reduceIte, Result.ok.injEq] at hcf
    subst hcf; dsimp only at h
    by_cases hEq : k.val = j
    · subst hEq; change ¬ (aspis_core.field.P.val ≤ (d.val[k.val]'(by simp; omega)).val) at hBig; omega
    · have hNext : (Usize.wrapping_add k 1#usize).val = k.val + 1 := by
        rw [Usize.wrapping_add_val_eq, Nat.mod_eq_of_lt (by
          have hSz : 8 < UScalar.size .Usize := by
            cases System.Platform.numBits_eq <;> simp [Usize.size, Usize.numBits, *]
          have h1 : (1#usize).val = 1 := rfl
          omega)]
        rfl
      exact digest_is_canonical_loop_true d (Usize.wrapping_add k 1#usize) (by omega) h j hj (by omega)
termination_by 8 - k.val
decreasing_by
  have : (Usize.wrapping_add k 1#usize).val = k.val + 1 := hNext
  omega

private theorem canonical_of_digest_is_canonical (d : Digest12)
    (h : aspis_statement.pool_v1.pair_forest_accounts.digest_is_canonical d = .ok true) :
    CanonicalWords11 d := by
  intro w hw
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
  have hj8 : j < 8 := by simpa using hj
  simpa [aspis_core.field.P] using digest_is_canonical_loop_true d 0#usize (by decide) h j hj8 (Nat.zero_le _)

private theorem any_lane_seq_above_cap_loop_false (seqs : Array U64 8#usize) (k : Usize) (hk : k.val ≤ 8)
    (h : aspis_statement.pool_v1.pair_forest_accounts.any_lane_sequence_above_capacity_loop seqs k = .ok false) :
    ∀ (j : Nat) (hj : j < 8), k.val ≤ j → (seqs.val[j]'(by simp; omega)).val ≤ 1048576 := by
  intro j hj hkj
  have hkLt : k.val < 8 := by omega
  have hCond : k < aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_COUNT := by
    simpa [aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_COUNT,
      UScalar.lt_equiv, UScalar.ofNatCore_val_eq] using hkLt
  have hIdx : Array.index_usize seqs k = .ok (seqs.val[k.val]'(by simp; omega)) := by
    simp [Array.index_usize, Array.getElem?_Usize_eq,
      List.getElem?_eq_getElem (show k.val < seqs.val.length by simp; omega)]
  have hCap : aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_CAPACITY = .ok 1048576#u64 := by
    simp only [aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_CAPACITY,
      aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_TREE_DEPTH,
      HShiftLeft.hShiftLeft, UScalar.shiftLeft_UScalar, UScalar.shiftLeft,
      UScalar.ofNatCore_val_eq, UScalarTy.U64_numBits_eq, Nat.reduceLT, ite_true]
    congr 1
  unfold aspis_statement.pool_v1.pair_forest_accounts.any_lane_sequence_above_capacity_loop at h
  rw [loop.eq_1] at h
  obtain ⟨cf, hcf, h⟩ := bind_ok_inv _ _ _ h
  unfold aspis_statement.pool_v1.pair_forest_accounts.any_lane_sequence_above_capacity_loop.body at hcf
  simp only [lift, bind_ok, hCond, ↓reduceIte, hIdx, hCap] at hcf
  by_cases hBig : (seqs.val[k.val]'(by simp; omega)) > 1048576#u64
  · simp only [hBig, ↓reduceIte, Result.ok.injEq] at hcf
    subst hcf; simp at h
  · simp only [hBig, ↓reduceIte, Result.ok.injEq] at hcf
    subst hcf; dsimp only at h
    by_cases hEq : k.val = j
    · subst hEq; change ¬ (1048576 < (seqs.val[k.val]'(by simp; omega)).val) at hBig; omega
    · have hNext : (Usize.wrapping_add k 1#usize).val = k.val + 1 := by
        rw [Usize.wrapping_add_val_eq, Nat.mod_eq_of_lt (by
          have hSz : 8 < UScalar.size .Usize := by
            cases System.Platform.numBits_eq <;> simp [Usize.size, Usize.numBits, *]
          have h1 : (1#usize).val = 1 := rfl
          omega)]
        rfl
      exact any_lane_seq_above_cap_loop_false seqs (Usize.wrapping_add k 1#usize) (by omega) h j hj (by omega)
termination_by 8 - k.val
decreasing_by
  have : (Usize.wrapping_add k 1#usize).val = k.val + 1 := hNext
  omega

private theorem seqs_le_cap_of_any_above_false (seqs : Array U64 8#usize)
    (h : aspis_statement.pool_v1.pair_forest_accounts.any_lane_sequence_above_capacity seqs = .ok false) :
    ∀ n ∈ seqs.val, n.val ≤ 1048576 := by
  intro n hn
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
  have hj8 : j < 8 := by simpa using hj
  exact any_lane_seq_above_cap_loop_false seqs 0#usize (by decide) h j hj8 (Nat.zero_le _)

/-- Exact checkpoint encode → decode roundtrip: if `encode_pool_v1_pair_forest_checkpoint_v1 ck`
succeeds with `img`, then `decode_pool_v1_pair_forest_checkpoint_v1 (Array.to_slice img) = .ok (.Ok ck)`.
Uses `AspisPoolHashCheckpointEncode4.checkpoint_encode4` and `AspisPoolHashCheckpointCodec4.checkpoint_decode4`. -/
theorem encode_checkpoint_decode_roundtrip
    (ck : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestCheckpointV1)
    (img : Array U8 192#usize)
    (hEnc : aspis_statement.pool_v1.pair_forest_accounts.encode_pool_v1_pair_forest_checkpoint_v1 ck =
      .ok (.Ok img)) :
    aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_checkpoint_v1
      (Array.to_slice img) = .ok (.Ok ck) := by
  have hGuards : NonzeroBytes18 ck.master ∧ NonzeroBytes18 ck.deployment_domain ∧
      CanonicalWords11 ck.global_root ∧ ∀ n ∈ ck.lane_sequences.val, n.val ≤ 1048576 := by
    have hE := hEnc
    unfold aspis_statement.pool_v1.pair_forest_accounts.encode_pool_v1_pair_forest_checkpoint_v1 at hE
    dsimp only at hE
    rw [byte_array_eq3, bind_ok] at hE
    cases h1 : decide (ck.master.val = (Array.repeat 32#usize 0#u8).val) with
    | true => rw [h1] at hE; simp at hE
    | false =>
      rw [h1] at hE; simp only [Bool.false_eq_true, ↓reduceIte] at hE
      rw [byte_array_eq3, bind_ok] at hE
      cases h2 : decide (ck.deployment_domain.val = (Array.repeat 32#usize 0#u8).val) with
      | true => rw [h2] at hE; simp at hE
      | false =>
        rw [h2] at hE; simp only [Bool.false_eq_true, ↓reduceIte] at hE
        obtain ⟨b2, hb2, hE⟩ := bind_ok_inv _ _ _ hE
        cases b2 with
        | false => simp at hE
        | true =>
          simp only [↓reduceIte] at hE
          obtain ⟨b3, hb3, hE⟩ := bind_ok_inv _ _ _ hE
          cases b3 with
          | true => simp at hE
          | false =>
            exact ⟨by simpa [NonzeroBytes18, Array.repeat_val] using of_decide_eq_false h1,
              by simpa [NonzeroBytes18, Array.repeat_val] using of_decide_eq_false h2,
              canonical_of_digest_is_canonical ck.global_root hb2,
              seqs_le_cap_of_any_above_false ck.lane_sequences hb3⟩
  obtain ⟨hm, hd, hr, hs⟩ := hGuards
  have hImgEq : img = checkpointImage4 ck :=
    core.result.Result.Ok.inj (Result.ok_injective (hEnc.symm.trans (checkpoint_encode4 ck hm hd hr hs)))
  rw [hImgEq]
  exact checkpoint_decode4 ck hm hd hr hs

/-! ## 2. Shared M-F1-6 Transaction Classification (`PoolRootSourceF16`, `RootClassF16`, `TxClassF16`) -/

/-- OPEN NAMED HYPOTHESIS (Rust stdlib `Vec::into_boxed_slice` + `Box<[T; 8]>::try_from`, NOT in
adopted `SdkTypeModels`): converting an 8-element `Vec T` into a boxed slice and then into a
fixed-length `Array T 8#usize` preserves the underlying element list (`arr.val = v.val`). -/
def BoxArrayFromVec8 (T : Type) : Prop :=
  ∀ (v : alloc.vec.Vec T) (s : Slice T) (arr : Array T 8#usize),
    alloc.vec.Vec.into_boxed_slice alloc.alloc.Global v = .ok s →
    BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from 8#usize s = .ok (.Ok arr) →
    arr.val = v.val

/-- Helper: pack a function `Fin 8 → α` into an `Array α 8#usize`. -/
def arrayOfFin8 {α : Type} (f : Fin 8 → α) : Array α 8#usize :=
  Array.make 8#usize
    [f ⟨0, by decide⟩, f ⟨1, by decide⟩, f ⟨2, by decide⟩, f ⟨3, by decide⟩,
     f ⟨4, by decide⟩, f ⟨5, by decide⟩, f ⟨6, by decide⟩, f ⟨7, by decide⟩]

/-- Extract the accepted anchor root from a `PoolV1PairForestTerminalRequestV1`
(covers BOTH `PrivateTransfer` AND `Withdrawal`). -/
def terminalAnchorRoot
    (req : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1) : Digest12 :=
  match req.public with
  | .PrivateTransfer p => p.anchor_root
  | .Withdrawal w => w.anchor_root

/-- Extract the accepted anchor sequence from a `PoolV1PairForestTerminalRequestV1`. -/
def terminalAnchorSeq
    (req : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1) : U64 :=
  match req.public with
  | .PrivateTransfer p => p.anchor_sequence
  | .Withdrawal w => w.anchor_sequence

/-- Extract the target master pool pubkey bytes from a `PoolV1PairForestTerminalRequestV1`. -/
def terminalPoolBytes
    (req : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1) :
    Array U8 32#usize :=
  match req.public with
  | .PrivateTransfer p => p.pool
  | .Withdrawal w => w.pool

/-- **Unified Per-Invocation Pool Entrypoint Hypothesis (`PoolRootEntrypointF16`)** (third pass):
A committed Pool root executes the per-invocation entrypoint `processAt7 env` under its own
`env : InvocationSyscalls7` (stack height, `Clock`, `Rent`) with ADOPTED
`AspisContracts.RuntimeFaithfulPool33 env` (covering all 4 handlers and both SPL and Native SOL
lamports, with `processTraceAt7_logged_writes_and_transfers_ok` confirming every logged `.WRITE`
and `.TRANSFER_LAMPORTS` entry succeeded with `Ok ()`), per-root `WriteLogInBounds32`,
`EntryOwner8`, `EntryData`, and `EntryLamports`. ZERO 0-argument syscall constants! -/
inductive PoolRootEntrypointF16
    (env : InvocationSyscalls7)
    (pool : solana_pubkey.Pubkey)
    (cellBytes : PoolCellBytes)
    (cellLamports : PoolCellLamports)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (lamportPost : AspisRefine.NativeSol.TransferLamportsPostState)
    (root : Execution21) : Prop where
  | mk
      (ix : solana_instruction.Instruction)
      (infos : Slice solana_account_info.AccountInfo)
      (sg : List solana_pubkey.Pubkey)
      (b a : PhysicalAccountState) (ok : Bool) (body : Execution21)
      (hEq : root = .call ix infos sg b a ok body)
      (hProg : ix.program_id = pool)
      (hProc : processAt7 env pool infos ix.data.slice = .ok (.Ok ()))
      (hFaith : AspisContracts.RuntimeFaithfulPool33 env pool infos ix.data.slice u s v w lamportPost root)
      (hBounds : ∀ log, processTraceAt7 env pool infos ix.data.slice [] = .ok (.Ok (), log) →
        WriteLogInBounds32 u s v w lamportPost root.pre log)
      (hEntryOwner : EntryOwner8 infos root.pre)
      (hEntryData : AspisContracts.EntryData cellBytes infos root)
      (hEntryLamports : AspisContracts.EntryLamports cellLamports infos root) :
      PoolRootEntrypointF16 env pool cellBytes cellLamports u s v w lamportPost root

/-- Internal 4-way dispatched Pool handler classification (`PoolRootSourceF16`), **DISCHARGED**
from `PoolRootEntrypointF16` by `poolRootSourceF16_of_entrypoint` via
`processAt7_dispatch_faithful_f16` and `run32_to_run30_data_owner`. -/
inductive PoolRootSourceF16
    (env : InvocationSyscalls7)
    (pool : solana_pubkey.Pubkey)
    (cellBytes : PoolCellBytes)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (root : Execution21) : Prop where
  | initialize
      (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
      (sg : List solana_pubkey.Pubkey) (b a : PhysicalAccountState) (ok : Bool) (body : Execution21)
      (hEq : root = .call ix infos sg b a ok body)
      (hProg : ix.program_id = pool)
      (rent : solana_rent.Rent)
      (hRent : env.rent = .ok (.Ok rent))
      (r0 r1 : Unit) (log : List (Entry Unit))
      (hSrc : initializeTrace solana pool infos ix.data.slice rent r0 [] = .ok ((.Ok (), r1), log))
      (hFaithful : DataOwnerFaithfulLogs
        (fun l => ∃ st, initializeTrace solana pool infos ix.data.slice rent r0 [] = .ok ((.Ok (), st), l))
        u s v w root)
      (hBounds : WriteLogInBounds u s v w root.pre log)
      (hEntryOwner : EntryOwner8 infos root.pre)
      (hEntryData : AspisContracts.EntryData cellBytes infos root)
  | checkpoint
      (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
      (sg : List solana_pubkey.Pubkey) (b a : PhysicalAccountState) (ok : Bool) (body : Execution21)
      (hEq : root = .call ix infos sg b a ok body)
      (hProg : ix.program_id = pool)
      (rent : solana_rent.Rent)
      (hRent : env.rent = .ok (.Ok rent))
      (r0 r1 : Unit) (log : List (Entry Unit))
      (hSrc : checkpointTrace solana pool infos ix.data.slice rent r0 [] = .ok ((.Ok (), r1), log))
      (hFaithful : DataOwnerFaithfulLogs
        (fun l => ∃ st, checkpointTrace solana pool infos ix.data.slice rent r0 [] = .ok ((.Ok (), st), l))
        u s v w root)
      (hBounds : WriteLogInBounds u s v w root.pre log)
      (hEntryOwner : EntryOwner8 infos root.pre)
      (hEntryData : AspisContracts.EntryData cellBytes infos root)
  | deposit
      (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
      (sg : List solana_pubkey.Pubkey) (b a : PhysicalAccountState) (ok : Bool) (body : Execution21)
      (hEq : root = .call ix infos sg b a ok body)
      (hProg : ix.program_id = pool)
      (rent : solana_rent.Rent)
      (hRent : env.rent = .ok (.Ok rent))
      (r0 r1 : Unit) (log : List (Entry Unit))
      (hSrc : depositTrace solana pool infos ix.data.slice rent r0 [] = .ok ((.Ok (), r1), log))
      (hFaithful : DataOwnerFaithfulLogs
        (fun l => ∃ st, depositTrace solana pool infos ix.data.slice rent r0 [] = .ok ((.Ok (), st), l))
        u s v w root)
      (hBounds : WriteLogInBounds u s v w root.pre log)
      (hEntryOwner : EntryOwner8 infos root.pre)
      (hEntryData : AspisContracts.EntryData cellBytes infos root)
  | terminal
      (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
      (sg : List solana_pubkey.Pubkey) (b a : PhysicalAccountState) (ok : Bool) (body : Execution21)
      (hEq : root = .call ix infos sg b a ok body)
      (hProg : ix.program_id = pool)
      (clock : solana_clock.Clock) (rent : solana_rent.Rent)
      (hClock : env.clock = .ok (.Ok clock))
      (hRent : env.rent = .ok (.Ok rent))
      (r0 r1 : Unit) (log : List (Entry Unit))
      (hSrc : run solana pool infos ix.data.slice clock.slot rent r0 [] = .ok ((.Ok (), r1), log))
      (hFaithful : DataOwnerFaithfulTerminal solana pool infos ix.data.slice clock.slot rent r0 u s v w root)
      (hBounds : WriteLogInBounds u s v w root.pre log)
      (hEntryOwner : EntryOwner8 infos root.pre)
      (hEntryData : AspisContracts.EntryData cellBytes infos root)

private theorem dataOwnerFaithfulLogs_of_faithfulLogs6 {R : Type}
    {successLogs : List (Entry R) → Prop}
    {u : InvocationPostState} {s : SignedInvocationPostState}
    {v : InvocationPostState} {w : WriteDataPostState}
    {root : Execution21}
    (h : FaithfulLogs6 successLogs u s v w root) :
    DataOwnerFaithfulLogs successLogs u s v w root := by
  intro hSucc log hLog k
  have hEnd := h hSucc log hLog
  unfold Endpoint at hEnd
  rw [hEnd]
  exact ⟨rfl, rfl⟩

/-- **Discharge `PoolRootSourceF16` from `PoolRootEntrypointF16`**:
Uses `processAt7_dispatch_faithful_f16` (via ADOPTED `RuntimeFaithfulPool33` and
`processTraceAt7_logged_writes_and_transfers_ok`) and `run32_to_run30_data_owner` to prove that
every Pool root executing `processAt7 env` with `RuntimeFaithfulPool33 env` satisfies the 4-way
dispatched `PoolRootSourceF16 env` (including `DataOwnerFaithfulLogs` / `DataOwnerFaithfulTerminal`
and `WriteLogInBounds`). -/
theorem poolRootSourceF16_of_entrypoint
    (env : InvocationSyscalls7)
    (pool : solana_pubkey.Pubkey)
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (createExecute : SignedCopyOneSemantics)
    (createBoundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne createExecute)
    (createMeta : AspisContracts.SdkInstructionBuilders.createWithSeedWritable)
    (allocateMeta : AspisContracts.SdkInstructionBuilders.allocateWithSeedWritable)
    (assignMeta : AspisContracts.SdkInstructionBuilders.assignWithSeedWritable)
    (transferMeta : AspisContracts.SdkInstructionBuilders.transferWritable)
    (invoke : InvocationSemantics)
    (verifierBoundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData invoke)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (lamportPost : AspisRefine.NativeSol.TransferLamportsPostState)
    (unsignedFrame : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame u)
    (signedFrame : AspisContracts.RuntimeCpi.poolInvokeSignedFrame s)
    (createFrame : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneFrame createExecute s)
    (verifierFrame : AspisContracts.RuntimeCpi.poolInvokeFrame invoke v)
    (writeData : AspisContracts.AccountWriteBoundary.poolWriteData w)
    (lamportBoundary : AspisContracts.AccountWriteBoundary.transferLamportsPoolFnV2 lamportPost)
    (cellBytes : PoolCellBytes)
    (cellLamports : PoolCellLamports)
    (lamportsCarried : PoolLamportsCarried cellLamports)
    (root : Execution21)
    (hEp : PoolRootEntrypointF16 env pool cellBytes cellLamports u s v w lamportPost root) :
    PoolRootSourceF16 env pool cellBytes u s v w root := by
  cases hEp with
  | mk ix infos sg b a ok body hEq hProg hProc hFaith hBounds32 hEO hED hEL =>
    rcases processAt7_dispatch_faithful_f16 env pool infos ix.data.slice u s v w lamportPost root
      hProc hFaith with
      ⟨rent, log30, hRent, hInit, hTr32, _, hF6, _⟩ |
      ⟨rent, log30, hRent, hChk, hTr32, _, hF6, _⟩ |
      ⟨rent, log30, hRent, hDep, hTr32, _, hF6, _⟩ |
      ⟨clock, rent, log32, hClock, hRent, hRun32, hTr32, _, hF32, _⟩
    · exact PoolRootSourceF16.initialize ix infos sg b a ok body hEq hProg rent hRent () () log30 hInit
        (dataOwnerFaithfulLogs_of_faithfulLogs6 hF6)
        ((writeLogInBounds32_map_liftEntry30 u s v w lamportPost root.pre log30).mp (hBounds32 _ hTr32))
        hEO hED
    · exact PoolRootSourceF16.checkpoint ix infos sg b a ok body hEq hProg rent hRent () () log30 hChk
        (dataOwnerFaithfulLogs_of_faithfulLogs6 hF6)
        ((writeLogInBounds32_map_liftEntry30 u s v w lamportPost root.pre log30).mp (hBounds32 _ hTr32))
        hEO hED
    · exact PoolRootSourceF16.deposit ix infos sg b a ok body hEq hProg rent hRent () () log30 hDep
        (dataOwnerFaithfulLogs_of_faithfulLogs6 hF6)
        ((writeLogInBounds32_map_liftEntry30 u s v w lamportPost root.pre log30).mp (hBounds32 _ hTr32))
        hEO hED
    · obtain ⟨log30, hRun30, hBnd30, hDataOwn⟩ :=
        run32_to_run30_data_owner pool eqRow clone metas createExecute createBoundary
          createMeta allocateMeta assignMeta transferMeta invoke verifierBoundary
          u s v w lamportPost unsignedFrame signedFrame createFrame verifierFrame
          writeData lamportBoundary cellLamports lamportsCarried
          infos ix.data.slice clock.slot rent log32 root hEL hRun32 hF32 (hBounds32 _ hTr32)
      exact PoolRootSourceF16.terminal ix infos sg b a ok body hEq hProg clock rent hClock hRent
        () () log30 hRun30 hDataOwn hBnd30 hEO hED

private theorem bind_plain32_inv_c {R α β : Type}
    (m : Result α) (f : α → Trace32 R β)
    (s : List (Entry32 R)) (b : β) (sOut : List (Entry32 R))
    (h : StateT.bind (plain32 m) f s = .ok (b, sOut)) :
    ∃ a, m = .ok a ∧ f a s = .ok (b, sOut) := by
  unfold StateT.bind plain32 at h
  obtain ⟨⟨a, s'⟩, hm, hf⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  obtain ⟨a', hm', heq⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hm
  cases Result.ok_injective heq
  exact ⟨a, hm', hf⟩

private theorem bind_trace32_inv_c {R α β : Type}
    (t : Trace32 R α) (f : α → Trace32 R β)
    (s : List (Entry32 R)) (b : β) (sOut : List (Entry32 R))
    (h : StateT.bind t f s = .ok (b, sOut)) :
    ∃ a s', t s = .ok (a, s') ∧ f a s' = .ok (b, sOut) := by
  unfold StateT.bind at h
  obtain ⟨⟨a, s'⟩, ht, hf⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  exact ⟨a, s', ht, hf⟩

private theorem plain32_ok_inv_c {R α : Type} (m : Result α) (s s' : List (Entry32 R)) (a : α)
    (h : plain32 m s = .ok (a, s')) : m = .ok a ∧ s' = s := by
  unfold plain32 at h
  obtain ⟨a', hm, heq⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  cases Result.ok_injective heq
  exact ⟨hm, rfl⟩

/-- If a `PoolRootEntrypointF16` root carries the `AS8I` initialize 4-byte magic prefix
(`[65#u8, 83#u8, 56#u8, 73#u8]`), per-invocation `processAt7 env` MUST dispatch to
`initializeTrace` under `env.rent` (not checkpoint/deposit/terminal). -/
theorem initialize_of_entrypoint_magic
    (env : InvocationSyscalls7)
    (pool : solana_pubkey.Pubkey)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (lamportPost : AspisRefine.NativeSol.TransferLamportsPostState)
    (root : Execution21)
    (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
    (hProc : processAt7 env pool infos ix.data.slice = .ok (.Ok ()))
    (hFaith : AspisContracts.RuntimeFaithfulPool33 env pool infos ix.data.slice u s v w lamportPost root)
    (hBounds : ∀ log, processTraceAt7 env pool infos ix.data.slice [] = .ok (.Ok (), log) →
      WriteLogInBounds32 u s v w lamportPost root.pre log)
    (hMagic : ix.data.slice.val.take 4 = [65#u8, 83#u8, 56#u8, 73#u8]) :
    ∃ rent log30,
      env.rent = .ok (.Ok rent) ∧
      initializeTrace solana pool infos ix.data.slice rent () [] = .ok ((.Ok (), ()), log30) ∧
      DataOwnerFaithfulLogs
        (fun l => ∃ st, initializeTrace solana pool infos ix.data.slice rent () [] = .ok ((.Ok (), st), l))
        u s v w root ∧
      WriteLogInBounds u s v w root.pre log30 := by
  obtain ⟨log, hTr⟩ := processAt7_success_logged env pool infos ix.data.slice hProc
  have hDisp : dispatchTraceAt7 env pool infos ix.data.slice [] = .ok (.Ok (.Ok ()), log) := by
    unfold processTraceAt7 at hTr
    dsimp only [StateT.instMonad, Bind.bind, MonadLift.monadLift, liftM, MonadLiftT.monadLift,
      SeqRight.seqRight] at hTr
    obtain ⟨_, _, hTr⟩ := bind_plain32_inv_c _ _ _ _ _ hTr
    obtain ⟨_, _, hTr⟩ := bind_plain32_inv_c _ _ _ _ _ hTr
    obtain ⟨_, _, hTr⟩ := bind_plain32_inv_c _ _ _ _ _ hTr
    obtain ⟨r0, _, hTr⟩ := bind_plain32_inv_c _ _ _ _ _ hTr
    obtain ⟨cf, hcf, hTr⟩ := bind_plain32_inv_c _ _ _ _ _ hTr
    cases r0 with
    | Err e =>
      have hcfEq : cf = .Break (.Err e) := Result.ok_injective hcf.symm
      subst cf
      obtain ⟨hBad, _⟩ := plain32_ok_inv_c _ _ _ _ hTr
      unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at hBad
      obtain ⟨_, _, hBad⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hBad
      cases Result.ok_injective hBad
    | Ok u0 =>
      have hcfEq : cf = .Continue u0 := Result.ok_injective hcf.symm
      subst cf
      by_cases hLt : Slice.len ix.data.slice < 4#usize
      · simp only [hLt, ↓reduceIte] at hTr
        obtain ⟨hBad, _⟩ := plain32_ok_inv_c _ _ _ _ hTr
        cases Result.ok_injective hBad
      · simp only [hLt, ↓reduceIte] at hTr
        obtain ⟨r1, log1, hD, hTr⟩ := bind_trace32_inv_c _ _ _ _ _ hTr
        cases r1 with
        | Err e =>
          obtain ⟨hBad, _⟩ := plain32_ok_inv_c _ _ _ _ hTr
          cases Result.ok_injective hBad
        | Ok res =>
          cases res with
          | Ok u2 =>
            cases u2
            obtain ⟨_, hLogEq⟩ := plain32_ok_inv_c _ _ _ _ hTr
            subst hLogEq; exact hD
          | Err e =>
            obtain ⟨_, _, hTr⟩ := bind_plain32_inv_c _ _ _ _ _ hTr
            obtain ⟨_, _, hTr⟩ := bind_plain32_inv_c _ _ _ _ _ hTr
            obtain ⟨hBad, _⟩ := plain32_ok_inv_c _ _ _ _ hTr
            cases Result.ok_injective hBad
  unfold dispatchTraceAt7 at hDisp
  dsimp only [StateT.instMonad, Bind.bind, MonadLift.monadLift, liftM, MonadLiftT.monadLift] at hDisp
  obtain ⟨magic, hMagicSlice, hDisp⟩ := bind_plain32_inv_c _ _ _ _ _ hDisp
  obtain ⟨s0, hs0Slice, hDisp⟩ := bind_plain32_inv_c _ _ _ _ _ hDisp
  obtain ⟨b, hbEq, hDisp⟩ := bind_plain32_inv_c _ _ _ _ _ hDisp
  have hMagVal : magic.val = ix.data.slice.val.take 4 := by
    simp only [core.slice.index.Slice.index] at hMagicSlice
    unfold core.slice.index.SliceIndexRangeToUsizeSlice.index at hMagicSlice
    dsimp only at hMagicSlice
    split at hMagicSlice
    · have he := Result.ok_injective hMagicSlice
      rw [← he]
      simp [Slice.val, Slice.from, List.slice, Data.ListN.ListN.from_to_inverse]
    · exact False.elim (fail_not_ok hMagicSlice)
  have hs0Val : s0.val = [65#u8, 83#u8, 56#u8, 73#u8] := by
    simp only [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
      core.slice.index.SliceIndexRangeFullSlice] at hs0Slice
    have he := Result.ok_injective hs0Slice
    rw [← he]
    simp [Array.to_slice, Slice.val, Slice.from, Data.ListN.ListN.from_to_inverse, Array.make_val]
  have hMagEqS0 : magic = s0 := by
    apply Slice.ext
    exact hMagVal.trans (hMagic.trans hs0Val.symm)
  have hbTrue : b = true := by
    rw [byte_slice_eq3, hMagEqS0] at hbEq
    simpa using (Result.ok_injective hbEq).symm
  subst hbTrue
  simp only [↓reduceIte] at hDisp
  obtain ⟨r, hr, hDisp⟩ := bind_plain32_inv_c _ _ _ _ _ hDisp
  obtain ⟨cf, hcf, hDisp⟩ := bind_plain32_inv_c _ _ _ _ _ hDisp
  cases r with
  | Err e =>
    have hcfEq : cf = .Break (.Err e) := Result.ok_injective hcf.symm
    subst cf
    obtain ⟨hBad, _⟩ := plain32_ok_inv_c _ _ _ _ hDisp
    unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at hBad
    obtain ⟨_, _, hBad⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hBad
    cases Result.ok_injective hBad
  | Ok rent =>
    have hcfEq : cf = .Continue rent := Result.ok_injective hcf.symm
    subst cf
    obtain ⟨⟨r1, rtOut⟩, log1, hInit32, hDisp⟩ := bind_trace32_inv_c _ _ _ _ _ hDisp
    obtain ⟨hOk, hLogEq⟩ := plain32_ok_inv_c _ _ _ _ hDisp
    have hr1 : r1 = .Ok () := core.result.Result.Ok.inj (Result.ok_injective hOk)
    subst hr1; subst hLogEq
    cases rtOut
    obtain ⟨log30, hInit30, hMap⟩ := liftTrace30_inv _ [] log _ hInit32
    simp only [List.nil_append] at hMap
    refine ⟨rent, log30, hr, hInit30, ?_,
      (writeLogInBounds32_map_liftEntry30 u s v w lamportPost root.pre log30).mp
        (hMap ▸ hBounds log hTr)⟩
    intro hSucc log30' ⟨outR, hInit'⟩ k
    have hSame : log30' = log30 := congrArg Prod.snd (Result.ok_injective (hInit'.symm.trans hInit30))
    rw [hSame]
    have hEnd := hFaith hSucc log hTr
    unfold Endpoint32 at hEnd
    rw [hEnd, hMap, fold32_map_liftEntry30]
    exact ⟨rfl, rfl⟩

/-- Per-root classification inside a committed transaction, parameterized by an optional
per-Pool-root predicate `poolExtra : InvocationSyscalls7 → Execution21 → Prop` bound to the
exact same `env` as `PoolRootEntrypointF16`:
every Pool root goes through per-invocation `processAt7 env` with ADOPTED
`AspisContracts.RuntimeFaithfulPool33 env` (`PoolRootEntrypointF16 env`), discharging
`PoolRootSourceF16 env` via `poolRootSourceF16_of_entrypoint`;
non-Pool roots are bounded by adopted `AtomPoolOwnerWrite` + per-invocation `NestedPoolGate`
(`RuntimePoolNestedOutcome15At7`) + `ForeignZeroAssignAtom`. -/
inductive RootClassF16P
    (poolExtra : InvocationSyscalls7 → Execution21 → Prop)
    (pool : solana_pubkey.Pubkey)
    (cellBytes : PoolCellBytes)
    (cellLamports : PoolCellLamports)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (lamportPost : AspisRefine.NativeSol.TransferLamportsPostState) :
    Execution21 → Prop where
  | poolRoot (env : InvocationSyscalls7) (root : Execution21)
      (hSucc : root.RootSuccess)
      (hEp : PoolRootEntrypointF16 env pool cellBytes cellLamports u s v w lamportPost root)
      (hExtra : poolExtra env root) :
      RootClassF16P poolExtra pool cellBytes cellLamports u s v w lamportPost root
  | nonPoolRoot
      (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
      (sg : List solana_pubkey.Pubkey) (b a : PhysicalAccountState) (ok : Bool) (body : Execution21)
      (hNe : ix.program_id ≠ pool)
      (hAll : AllCallsSucceeded (.call ix infos sg b a ok body))
      (hEp : TreeEndpoints (.call ix infos sg b a ok body))
      (hAtom : AtomPoolOwnerWrite pool ix.program_id body)
      (hZero : ForeignZeroAssignAtom pool ix.program_id body)
      (hGate : NestedPoolGate pool body) :
      RootClassF16P poolExtra pool cellBytes cellLamports u s v w lamportPost (.call ix infos sg b a ok body)

/-- Unconstrained per-root classification (`poolExtra := fun _ _ => True`), used by Headlines 1a and 1b. -/
abbrev RootClassF16 := RootClassF16P (fun _ _ => True)

/-- Multi-root transaction classification over `ObservedTransaction13` (extending `TxClassDS4` to
include `AS8I`, `AS8C`, `AS8D`, `ASQ8` for BOTH SPL and native SOL via per-invocation
`PoolRootEntrypointF16 env`, plus non-Pool and failed txs), parameterized by `poolExtra`. -/
inductive TxClassF16P
    (poolExtra : InvocationSyscalls7 → Execution21 → Prop)
    (pool sys : solana_pubkey.Pubkey)
    (cellBytes : PoolCellBytes)
    (cellLamports : PoolCellLamports)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (lamportPost : AspisRefine.NativeSol.TransferLamportsPostState)
    (t : ObservedTransaction13) : Prop where
  | committed
      (hCommitted : t.1.committed = true)
      (hPreprocess : AspisContracts.RUNTIME_CUSTODY21.preprocess13 sys t.1)
      (hThread : Thread21 t.1.instructions t.1.entry t.1.after)
      (hRoots : ∀ r ∈ t.1.instructions,
        RootClassF16P poolExtra pool cellBytes cellLamports u s v w lamportPost r)
  | failed
      (hFailed : t.1.committed = false)
      (hRow : FailedTransactionRow43 sys t.1)

/-- Unconstrained multi-root transaction classification (`poolExtra := fun _ _ => True`),
used by Headlines 1a and 1b. -/
abbrev TxClassF16 := TxClassF16P (fun _ _ => True)

/-! ## 3. Real On-Chain State Predicates & Checkpoint History -/

/-- A Pool-owned `ASC8` checkpoint account at `k` in state `s` decoding to `ck` with
`ck.master = masterBytes`. -/
def CheckpointAccountDecodes (pool : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (s : PhysicalAccountState) (k : solana_pubkey.Pubkey)
    (ck : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestCheckpointV1) : Prop :=
  (s k).copied_owner = pool ∧
  aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_checkpoint_v1
    (s k).copied_data.deref = .ok (.Ok ck) ∧
  ck.master = masterBytes

/-- A Pool-owned `ASL8` lane account at `k` in state `s` decoding to `lane` for `(master, laneId)`. -/
def LaneAccountDecodes (pool master : solana_pubkey.Pubkey) (laneId : U8)
    (s : PhysicalAccountState) (k : solana_pubkey.Pubkey)
    (lane : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1) : Prop :=
  (s k).copied_owner = pool ∧
  ∃ bump, pair_forest.decode_lane_bytes_from_program_invariant_v1
    (s k).copied_data.deref master laneId bump = .ok (.Ok lane)

/-- An actual checkpoint snapshot produced by a committed `AS8C` execution in the sequence:
records the exact `globalRoot`, `checkpointSeq`, the 8 `laneKeys` and `laneStates` held on-chain
in `preState`, and the exact `pool_v1_pair_forest_global_root_v1` equation. -/
structure RecordedCheckpoint (pool master : solana_pubkey.Pubkey) where
  globalRoot : Digest12
  checkpointSeq : U64
  preState : PhysicalAccountState
  laneKeys : Fin 8 → solana_pubkey.Pubkey
  laneStates : Fin 8 → aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1
  lanesHeld : ∀ i : Fin 8,
    LaneAccountDecodes pool master (UScalar.ofNatCore i.val (by have := i.isLt; scalar_tac)) preState (laneKeys i) (laneStates i)
  globalRootEq :
    pair_forest.pool_v1_pair_forest_global_root_v1
      (arrayOfFin8 (fun i => (laneStates i).tree.root)) = .ok globalRoot

/-- Sequence invariant for Part (1) ROOTS: every Pool-owned `ASC8` checkpoint account for `master`
present in `s` has its `(global_root, checkpoint_sequence)` recorded in `history`. -/
def CheckpointHistoryInv (pool master : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (history : List (RecordedCheckpoint pool master)) (s : PhysicalAccountState) : Prop :=
  ∀ k ck, CheckpointAccountDecodes pool masterBytes s k ck →
    ∃ rec ∈ history, rec.globalRoot = ck.global_root ∧ rec.checkpointSeq = ck.checkpoint_sequence

/-- Pre-initialization clean condition: before `master` is initialized, no Pool-owned `ASC8`
checkpoint account for `master` exists in `s`. -/
def PreInitNoCheckpoints (pool : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (s : PhysicalAccountState) : Prop :=
  ∀ k ck, ¬ CheckpointAccountDecodes pool masterBytes s k ck

theorem checkpointHistoryInv_nil_of_preInit
    (pool master : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (s : PhysicalAccountState) (h : PreInitNoCheckpoints pool masterBytes s) :
    CheckpointHistoryInv pool master masterBytes [] s :=
  fun k ck hDec => False.elim (h k ck hDec)

theorem checkpointHistoryInv_mono
    (pool master : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    {h1 h2 : List (RecordedCheckpoint pool master)} {s : PhysicalAccountState}
    (hSub : ∀ r ∈ h1, r ∈ h2)
    (hInv : CheckpointHistoryInv pool master masterBytes h1 s) :
    CheckpointHistoryInv pool master masterBytes h2 s := by
  intro k ck hDec
  obtain ⟨rec, hMem, hEq⟩ := hInv k ck hDec
  exact ⟨rec, hSub rec hMem, hEq⟩

theorem checkpointAccountDecodes_nonzero
    {pool : solana_pubkey.Pubkey} {masterBytes : Array U8 32#usize}
    {s : PhysicalAccountState} {k : solana_pubkey.Pubkey}
    {ck : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestCheckpointV1}
    (h : CheckpointAccountDecodes pool masterBytes s k ck) :
    PoolNonzeroAccount pool s k :=
  ⟨h.1, decode_checkpoint_nonzero _ ck h.2.1⟩

/-- If `s1` and `s2` agree on `copied_owner` and `copied_data` at `k`, then
`CheckpointAccountDecodes` transfers cleanly. -/
theorem checkpointAccountDecodes_of_data_owner_eq
    {pool : solana_pubkey.Pubkey} {masterBytes : Array U8 32#usize}
    {s1 s2 : PhysicalAccountState} {k : solana_pubkey.Pubkey}
    {ck : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestCheckpointV1}
    (hOwn : (s2 k).copied_owner = (s1 k).copied_owner)
    (hData : (s2 k).copied_data = (s1 k).copied_data)
    (h : CheckpointAccountDecodes pool masterBytes s2 k ck) :
    CheckpointAccountDecodes pool masterBytes s1 k ck := by
  refine ⟨hOwn.symm.trans h.1, ?_, h.2.2⟩
  rw [← hData]; exact h.2.1

/-! ## 4. Source Extraction Lemmas for `checkpoint` (`AS8C`) and `terminal` (`ASQ8`) -/

theorem require_program_account_owner
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (a : solana_account_info.AccountInfo) (pool : solana_pubkey.Pubkey) (writable : Bool)
    (h : history.require_program_account a pool writable = .ok (.Ok ())) :
    a.owner = pool := by
  unfold history.require_program_account at h
  obtain ⟨b, hb, h⟩ := bind_ok_inv _ _ _ h
  cases b with
  | true => simp at h
  | false =>
    change core.cmp.PartialEq.ne.trait_default solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey a.owner pool = .ok false at hb
    unfold core.cmp.PartialEq.ne.trait_default at hb
    change (do let be ← solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq a.owner pool; Result.ok (!be)) = .ok false at hb
    rw [eqRow a.owner pool, bind_tc_ok] at hb
    have hDec : decide (a.owner = pool) = true := by
      have := Result.ok_injective hb
      cases hd : decide (a.owner = pool) <;> simp_all
    exact of_decide_eq_true hDec

/-- From `decode_lane_account_from_program_invariant_v1`, extract `LaneAccountDecodes` at `before`
using `PoolBorrowCarried` + per-root `EntryOwner8` + per-root `EntryData`. -/
theorem decode_lane_account_extract
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (cellBytes : PoolCellBytes)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (before : PhysicalAccountState)
    (pool master : solana_pubkey.Pubkey) (laneId : U8)
    (a : solana_account_info.AccountInfo) (writable : Bool)
    (hOwnRead : a.owner = (before a.key).copied_owner)
    (hCell : cellBytes a.data = (before a.key).copied_data.deref)
    (lane : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1)
    (h : pair_forest.decode_lane_account_from_program_invariant_v1 pool master laneId a writable =
      .ok (.Ok lane)) :
    LaneAccountDecodes pool master laneId before a.key lane := by
  unfold pair_forest.decode_lane_account_from_program_invariant_v1 at h
  trace_steps h
  all_goals
    have hOwnA := require_program_account_owner eqRow a pool writable (by assumption)
    have hData := borrow_data_carried cellBytes carried before a hCell _ _ _ (by assumption) (by assumption)
    have hDec : ∃ bump, pair_forest.decode_lane_bytes_from_program_invariant_v1 (before a.key).copied_data.deref master laneId bump = .ok (.Ok lane) := by
      rw [← hData]
      exact ⟨_, by assumption⟩
    exact ⟨hOwnRead.symm.trans hOwnA, hDec⟩

/-- From `decode_checkpoint_lanes_box_v1`, extract all 8 `LaneAccountDecodes` and the exact array
of 8 lane states `laneArr` (using `BoxArrayFromVec8`). -/
theorem decode_checkpoint_lanes_extract
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (boxFromVec : BoxArrayFromVec8 aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1)
    (cellBytes : PoolCellBytes)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (before : PhysicalAccountState)
    (pool master : solana_pubkey.Pubkey)
    (lanes : Slice solana_account_info.AccountInfo)
    (hLanesOwn : ∀ i : Fin 8, ∀ a,
      Slice.index_usize lanes (UScalar.ofNatCore i.val (by have := i.isLt; scalar_tac)) = .ok a →
      a.owner = (before a.key).copied_owner)
    (hLanesData : ∀ i : Fin 8, ∀ a,
      Slice.index_usize lanes (UScalar.ofNatCore i.val (by have := i.isLt; scalar_tac)) = .ok a →
      cellBytes a.data = (before a.key).copied_data.deref)
    (laneArr : Array aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1 8#usize)
    (h : pair_forest.decode_checkpoint_lanes_box_v1 pool master lanes = .ok (.Ok laneArr)) :
    ∃ (laneKeys : Fin 8 → solana_pubkey.Pubkey)
      (laneStates : Fin 8 → aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1),
      laneArr = arrayOfFin8 laneStates ∧
      ∀ i : Fin 8,
        LaneAccountDecodes pool master (UScalar.ofNatCore i.val (by have := i.isLt; scalar_tac)) before (laneKeys i) (laneStates i) := by
  unfold pair_forest.decode_checkpoint_lanes_box_v1 at h
  obtain ⟨ai0, hai0, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨r0, hr0, h⟩ := bind_ok_inv _ _ _ h; cases r0 with | Err _ => simp at h | Ok st0 =>
  obtain ⟨v1, hv1, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨ai1, hai1, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨r1, hr1, h⟩ := bind_ok_inv _ _ _ h; cases r1 with | Err _ => simp at h | Ok st1 =>
  obtain ⟨v2, hv2, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨ai2, hai2, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨r2, hr2, h⟩ := bind_ok_inv _ _ _ h; cases r2 with | Err _ => simp at h | Ok st2 =>
  obtain ⟨v3, hv3, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨ai3, hai3, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨r3, hr3, h⟩ := bind_ok_inv _ _ _ h; cases r3 with | Err _ => simp at h | Ok st3 =>
  obtain ⟨v4, hv4, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨ai4, hai4, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨r4, hr4, h⟩ := bind_ok_inv _ _ _ h; cases r4 with | Err _ => simp at h | Ok st4 =>
  obtain ⟨v5, hv5, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨ai5, hai5, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨r5, hr5, h⟩ := bind_ok_inv _ _ _ h; cases r5 with | Err _ => simp at h | Ok st5 =>
  obtain ⟨v6, hv6, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨ai6, hai6, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨r6, hr6, h⟩ := bind_ok_inv _ _ _ h; cases r6 with | Err _ => simp at h | Ok st6 =>
  obtain ⟨v7, hv7, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨ai7, hai7, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨r7, hr7, h⟩ := bind_ok_inv _ _ _ h; cases r7 with | Err _ => simp at h | Ok st7 =>
  obtain ⟨v8, hv8, h⟩ := bind_ok_inv _ _ _ h
  have hPush : ∀ {T : Type} (v out : alloc.vec.Vec T) (x : T),
      alloc.vec.Vec.push v x = .ok out → out.val = v.val ++ [x] := by
    intro T v out x hp
    unfold alloc.vec.Vec.push at hp; dsimp only at hp
    split at hp
    · cases Result.ok_injective hp; simp [alloc.vec.Vec.from, alloc.vec.Vec.val, List.concat_eq_append]
    · exact False.elim (fail_not_ok hp)
  have hv8Val : v8.val = [st0, st1, st2, st3, st4, st5, st6, st7] := by
    rw [hPush _ _ _ hv8, hPush _ _ _ hv7, hPush _ _ _ hv6, hPush _ _ _ hv5,
        hPush _ _ _ hv4, hPush _ _ _ hv3, hPush _ _ _ hv2, hPush _ _ _ hv1]
    simp [alloc.vec.Vec.with_capacity]
  let lKeys : Fin 8 → solana_pubkey.Pubkey := fun i =>
    match i.val with
    | 0 => ai0.key | 1 => ai1.key | 2 => ai2.key | 3 => ai3.key
    | 4 => ai4.key | 5 => ai5.key | 6 => ai6.key | _ => ai7.key
  let lStates : Fin 8 → aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1 := fun i =>
    match i.val with
    | 0 => st0 | 1 => st1 | 2 => st2 | 3 => st3
    | 4 => st4 | 5 => st5 | 6 => st6 | _ => st7
  have hArrEq : laneArr = arrayOfFin8 lStates := by
    obtain ⟨s, hs, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨r8, hr8, h⟩ := bind_ok_inv _ _ _ h
    cases r8 with
    | Err _ =>
      unfold core.result.Result.map_err at h
      obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
      cases Result.ok_injective h
    | Ok arr =>
      simp only [core.result.Result.map_err, Result.ok.injEq, core.result.Result.Ok.injEq] at h
      subst h
      have haVal := boxFromVec v8 s arr hs hr8
      apply Aeneas.Std.Array.ext
      rw [haVal, hv8Val]
      simp [arrayOfFin8, Array.make_val, lStates]
  refine ⟨lKeys, lStates, hArrEq, fun i => ?_⟩
  rcases i with ⟨iv, hiv⟩
  interval_cases iv
  · exact decode_lane_account_extract eqRow cellBytes carried before pool master 0#u8 ai0 false
      (hLanesOwn ⟨0, by decide⟩ ai0 hai0) (hLanesData ⟨0, by decide⟩ ai0 hai0) st0 hr0
  · exact decode_lane_account_extract eqRow cellBytes carried before pool master 1#u8 ai1 false
      (hLanesOwn ⟨1, by decide⟩ ai1 hai1) (hLanesData ⟨1, by decide⟩ ai1 hai1) st1 hr1
  · exact decode_lane_account_extract eqRow cellBytes carried before pool master 2#u8 ai2 false
      (hLanesOwn ⟨2, by decide⟩ ai2 hai2) (hLanesData ⟨2, by decide⟩ ai2 hai2) st2 hr2
  · exact decode_lane_account_extract eqRow cellBytes carried before pool master 3#u8 ai3 false
      (hLanesOwn ⟨3, by decide⟩ ai3 hai3) (hLanesData ⟨3, by decide⟩ ai3 hai3) st3 hr3
  · exact decode_lane_account_extract eqRow cellBytes carried before pool master 4#u8 ai4 false
      (hLanesOwn ⟨4, by decide⟩ ai4 hai4) (hLanesData ⟨4, by decide⟩ ai4 hai4) st4 hr4
  · exact decode_lane_account_extract eqRow cellBytes carried before pool master 5#u8 ai5 false
      (hLanesOwn ⟨5, by decide⟩ ai5 hai5) (hLanesData ⟨5, by decide⟩ ai5 hai5) st5 hr5
  · exact decode_lane_account_extract eqRow cellBytes carried before pool master 6#u8 ai6 false
      (hLanesOwn ⟨6, by decide⟩ ai6 hai6) (hLanesData ⟨6, by decide⟩ ai6 hai6) st6 hr6
  · exact decode_lane_account_extract eqRow cellBytes carried before pool master 7#u8 ai7 false
      (hLanesOwn ⟨7, by decide⟩ ai7 hai7) (hLanesData ⟨7, by decide⟩ ai7 hai7) st7 hr7

private theorem bytes_eq_of_array_ne_false (x y : Array U8 32#usize)
    (hne : core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 x y = .ok false) :
    x = y := by
  simp only [core.array.equality.PartialEqArray.ne, byte_array_eq3, bind_tc_eq, bind_ok,
    Result.ok.injEq, decide_eq_false_iff_not, not_not, decide_eq_true_eq] at hne
  apply Aeneas.Std.Array.ext; exact hne

private theorem digest_eq_of_array_ne_false (x y : Digest12)
    (hne : core.array.equality.PartialEqArray.ne aspis_core.field.M31.Insts.CoreCmpPartialEqM31 x y = .ok false) :
    x = y := by
  simp only [core.array.equality.PartialEqArray.ne, field_array_eq3, bind_tc_eq, bind_ok,
    Result.ok.injEq, decide_eq_false_iff_not, not_not, decide_eq_true_eq] at hne
  apply Aeneas.Std.Array.ext; exact hne

private theorem decode_checkpoint_master_pool_bytes
    (pool : solana_pubkey.Pubkey) (ma : solana_account_info.AccountInfo)
    (m : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1)
    (hDecM : pair_forest.decode_checkpoint_master_box_v1 pool ma = .ok (.Ok m)) :
    solana_pubkey.Pubkey.to_bytes ma.key = .ok m.identity.pool := by
  unfold pair_forest.decode_checkpoint_master_box_v1 at hDecM
  obtain ⟨r, hDM, hDecM⟩ := bind_ok_inv _ _ _ hDecM
  cases r with
  | Err e =>
    unfold core.result.Result.Insts.CoreOpsTry.branch at hDecM
    simp only [bind_ok] at hDecM
    unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at hDecM
    simp only [core.convert.FromSame.from, bind_tc_eq, bind_ok] at hDecM
    cases Result.ok_injective hDecM
  | Ok m' =>
    unfold core.result.Result.Insts.CoreOpsTry.branch at hDecM
    simp only [bind_ok, Result.ok.injEq, core.result.Result.Ok.injEq] at hDecM
    subst hDecM
    unfold pair_forest.decode_master_account at hDM
    obtain ⟨r0, _, hDM⟩ := bind_ok_inv _ _ _ hDM
    obtain ⟨cf0, hcf0, hDM⟩ := bind_ok_inv _ _ _ hDM
    cases cf0 with
    | Break _ =>
      dsimp only at hDM
      unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at hDM
      cases r0 with
      | Ok _ => unfold core.result.Result.Insts.CoreOpsTry.branch at hcf0; cases Result.ok_injective hcf0
      | Err _ =>
        unfold core.result.Result.Insts.CoreOpsTry.branch at hcf0
        have := Result.ok_injective hcf0; cases this
        simp only [core.convert.FromSame.from, bind_tc_eq, bind_ok] at hDM
        cases Result.ok_injective hDM
    | Continue _ =>
      dsimp only at hDM
      by_cases hSig : ma.is_signer = true
      · simp [hSig] at hDM
      · simp only [hSig, ↓reduceIte] at hDM
        obtain ⟨⟨r1, _⟩, _, hDM⟩ := bind_ok_inv _ _ _ hDM
        cases r1 with
        | Err _ => cases Result.ok_injective hDM
        | Ok data =>
          obtain ⟨s, _, hDM⟩ := bind_ok_inv _ _ _ hDM
          obtain ⟨r2, _, hDM⟩ := bind_ok_inv _ _ _ hDM
          obtain ⟨r3, _, hDM⟩ := bind_ok_inv _ _ _ hDM
          obtain ⟨cf1, hcf1, hDM⟩ := bind_ok_inv _ _ _ hDM
          cases cf1 with
          | Break res =>
            dsimp only at hDM
            unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at hDM
            cases res with
            | Ok x => cases x
            | Err e => dsimp only at hDM; obtain ⟨_, _, hDM⟩ := bind_ok_inv _ _ _ hDM; cases Result.ok_injective hDM
          | Continue val =>
            dsimp only at hDM
            obtain ⟨b, _, hDM⟩ := bind_ok_inv _ _ _ hDM
            cases b with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hDM
              obtain ⟨_, _, hDM⟩ := bind_ok_inv _ _ _ hDM; cases Result.ok_injective hDM
            | true =>
              simp only [↓reduceIte] at hDM
              obtain ⟨tb, hToB, hDM⟩ := bind_ok_inv _ _ _ hDM
              obtain ⟨b1, hNeB, hDM⟩ := bind_ok_inv _ _ _ hDM
              cases b1 with
              | true =>
                simp only [↓reduceIte] at hDM
                obtain ⟨_, _, hDM⟩ := bind_ok_inv _ _ _ hDM; cases Result.ok_injective hDM
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, core.result.Result.Ok.injEq] at hDM
                subst hDM
                have hEq := bytes_eq_of_array_ne_false val.identity.pool tb hNeB
                rw [hEq]; exact hToB

private theorem plan_checkpoint_stmt_fields
    (m : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1)
    (lanes : Array aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1 8#usize)
    (gRoot : Digest12) (bump : U8)
    (p : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestCheckpointPlanV1)
    (h : aspis_statement.pool_v1.pair_forest_accounts.plan_pool_v1_pair_forest_checkpoint_v1 m lanes gRoot bump =
      .ok (.Ok p)) :
    p.checkpoint.master = m.identity.pool ∧ p.checkpoint.global_root = gRoot := by
  unfold aspis_statement.pool_v1.pair_forest_accounts.plan_pool_v1_pair_forest_checkpoint_v1 at h
  trace_steps h
  all_goals
    have hO := core.result.Result.Ok.inj (Result.ok_injective h)
    cases hO; exact ⟨rfl, rfl⟩

private theorem map_err_ok_inv {T E1 E2 F : Type} (inst : core.ops.function.FnOnce F E1 E2)
    (r : core.result.Result T E1) (f : F) (v : T)
    (h : core.result.Result.map_err inst r f = .ok (.Ok v)) :
    r = .Ok v := by
  cases r with
  | Ok x =>
    simp only [core.result.Result.map_err, Result.ok.injEq, core.result.Result.Ok.injEq] at h
    subst h; rfl
  | Err e =>
    unfold core.result.Result.map_err at h
    obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
    cases Result.ok_injective h

private theorem checkpoint_from_fn_lane_roots
    (lStates : Fin 8 → aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1) :
    core.array.from_fn 8#usize
      pair_forest.plan_pair_forest_checkpoint_accounts_v1.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM318
      (arrayOfFin8 lStates) = .ok (arrayOfFin8 (fun i => (lStates i).tree.root)) := by
  have hs := core.array.from_fn.spec_stateless 8#usize
    pair_forest.plan_pair_forest_checkpoint_accounts_v1.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM318
    (arrayOfFin8 lStates)
    (post := fun d v => (if h : d < 8 then v.1 = (lStates ⟨d, h⟩).tree.root else True) ∧ v.2 = arrayOfFin8 lStates)
    (by
      intro i hi
      simp only [pair_forest.plan_pair_forest_checkpoint_accounts_v1.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM318.call_mut,
        arrayOfFin8, Array.index_usize, Array.getElem?_Usize_eq, Array.make_val]
      have hiv : i.val < 8 := by simpa using hi
      interval_cases h : i.val <;> simp [h, WP.spec_ok])
    (by intro _ _ hv; exact hv.2)
  obtain ⟨out, hEq, hElem⟩ := spec_result hs
  rw [hEq]
  congr 1
  apply Aeneas.Std.Array.ext
  apply List.ext_getElem
  · simp [arrayOfFin8, Array.make_val]
  · intro i hi1 hi2
    have hi8 : i < 8 := by simpa using hi1
    have h0 := (hElem i hi1).1
    simp only [hi8, ↓reduceDIte] at h0
    interval_cases i <;> simpa [arrayOfFin8, Array.make_val] using h0

private theorem try_branch_continue_inv {T E : Type} (r : core.result.Result T E)
    (v : T) (h : core.result.Result.Insts.CoreOpsTry.branch r = .ok (.Continue v)) :
    r = .Ok v := by
  cases r with
  | Ok x => simp only [core.result.Result.Insts.CoreOpsTry.branch, Result.ok.injEq,
      core.ops.control_flow.ControlFlow.Continue.injEq] at h; subst h; rfl
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch] at h

private theorem from_residual_not_ok {T E1 E2 : Type}
    (inst : core.convert.From E2 E1) (res : core.result.Result Never E1) (v : T)
    (h : core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T inst res = .ok (.Ok v)) :
    False := by
  cases res with
  | Ok x => cases x
  | Err e =>
    unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at h
    dsimp only at h
    obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
    cases Result.ok_injective h

/-- Extract the exact encoded checkpoint `ck` and its `RecordedCheckpoint` witness from
`plan_pair_forest_checkpoint_accounts_v1`. -/
theorem checkpoint_plan_extract
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (boxFromVec : BoxArrayFromVec8 aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1)
    (cellBytes : PoolCellBytes)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (before : PhysicalAccountState)
    (pool : solana_pubkey.Pubkey)
    (ma ca : solana_account_info.AccountInfo)
    (lanes : Slice solana_account_info.AccountInfo)
    (hLanesOwn : ∀ i : Fin 8, ∀ a,
      Slice.index_usize lanes (UScalar.ofNatCore i.val (by have := i.isLt; scalar_tac)) = .ok a →
      a.owner = (before a.key).copied_owner)
    (hLanesData : ∀ i : Fin 8, ∀ a,
      Slice.index_usize lanes (UScalar.ofNatCore i.val (by have := i.isLt; scalar_tac)) = .ok a →
      cellBytes a.data = (before a.key).copied_data.deref)
    (plan : pair_forest.PlannedPairForestCheckpointAccountsV1)
    (hPlan : pair_forest.plan_pair_forest_checkpoint_accounts_v1 pool ma lanes ca = .ok (.Ok plan)) :
    ∃ (ck : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestCheckpointV1)
      (rec : RecordedCheckpoint pool ma.key),
      solana_pubkey.Pubkey.to_bytes ma.key = .ok ck.master ∧
      rec.preState = before ∧
      rec.globalRoot = ck.global_root ∧
      rec.checkpointSeq = ck.checkpoint_sequence ∧
      aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_checkpoint_v1
        (Array.to_slice plan.checkpoint_image) = .ok (.Ok ck) := by
  unfold pair_forest.plan_pair_forest_checkpoint_accounts_v1 at hPlan
  dsimp only at hPlan
  split at hPlan
  · split at hPlan <;> cases Result.ok_injective hPlan
  · obtain ⟨r, _, hPlan⟩ := bind_ok_inv _ _ _ hPlan
    obtain ⟨cf, hcf, hPlan⟩ := bind_ok_inv _ _ _ hPlan
    cases cf with
    | Break res => exact False.elim (from_residual_not_ok _ res plan hPlan)
    | Continue _ =>
      dsimp only at hPlan
      obtain ⟨r1, hr1, hPlan⟩ := bind_ok_inv _ _ _ hPlan
      obtain ⟨cf1, hcf1, hPlan⟩ := bind_ok_inv _ _ _ hPlan
      cases cf1 with
      | Break res => exact False.elim (from_residual_not_ok _ res plan hPlan)
      | Continue m =>
        dsimp only at hPlan
        have hDecM : pair_forest.decode_checkpoint_master_box_v1 pool ma = .ok (.Ok m) := by
          rw [← try_branch_continue_inv r1 m hcf1]; exact hr1
        have hToB := decode_checkpoint_master_pool_bytes pool ma m hDecM
        obtain ⟨r2, hr2, hPlan⟩ := bind_ok_inv _ _ _ hPlan
        obtain ⟨cf2, hcf2, hPlan⟩ := bind_ok_inv _ _ _ hPlan
        cases cf2 with
        | Break res => exact False.elim (from_residual_not_ok _ res plan hPlan)
        | Continue lArr =>
          dsimp only at hPlan
          have hDecL : pair_forest.decode_checkpoint_lanes_box_v1 pool ma.key lanes = .ok (.Ok lArr) := by
            rw [← try_branch_continue_inv r2 lArr hcf2]; exact hr2
          obtain ⟨lKeys, lStates, hArrEq, hLanesHeld⟩ :=
            decode_checkpoint_lanes_extract eqRow boxFromVec cellBytes carried before pool ma.key lanes hLanesOwn hLanesData lArr hDecL
          obtain ⟨lRoots, hff, hPlan⟩ := bind_ok_inv _ _ _ hPlan
          rw [hArrEq] at hff
          have hRootsEq := Result.ok_injective (hff.symm.trans (checkpoint_from_fn_lane_roots lStates))
          obtain ⟨gRoot, hg, hPlan⟩ := bind_ok_inv _ _ _ hPlan
          have hGlobalEq : pair_forest.pool_v1_pair_forest_global_root_v1
              (arrayOfFin8 (fun i => (lStates i).tree.root)) = .ok gRoot := by
            rw [← hRootsEq]; exact hg
          obtain ⟨⟨expCk, ckBump⟩, _, hPlan⟩ := bind_ok_inv _ _ _ hPlan
          obtain ⟨r3, hr3, hPlan⟩ := bind_ok_inv _ _ _ hPlan
          obtain ⟨r4, hr4, hPlan⟩ := bind_ok_inv _ _ _ hPlan
          obtain ⟨cf3, hcf3, hPlan⟩ := bind_ok_inv _ _ _ hPlan
          cases cf3 with
          | Break res => exact False.elim (from_residual_not_ok _ res plan hPlan)
          | Continue pStmt =>
            dsimp only at hPlan
            have hR4Ok := try_branch_continue_inv r4 pStmt hcf3
            rw [hR4Ok] at hr4
            have hR3Ok := map_err_ok_inv _ r3 () pStmt hr4
            rw [hR3Ok] at hr3
            have hCkFields := plan_checkpoint_stmt_fields m lArr gRoot ckBump pStmt hr3
            obtain ⟨r5, _, hPlan⟩ := bind_ok_inv _ _ _ hPlan
            obtain ⟨cf4, _, hPlan⟩ := bind_ok_inv _ _ _ hPlan
            cases cf4 with
            | Break res => exact False.elim (from_residual_not_ok _ res plan hPlan)
            | Continue _ =>
              dsimp only at hPlan
              obtain ⟨r6, _, hPlan⟩ := bind_ok_inv _ _ _ hPlan
              obtain ⟨r7, _, hPlan⟩ := bind_ok_inv _ _ _ hPlan
              obtain ⟨cf5, _, hPlan⟩ := bind_ok_inv _ _ _ hPlan
              cases cf5 with
              | Break res => exact False.elim (from_residual_not_ok _ res plan hPlan)
              | Continue mstImg =>
                dsimp only at hPlan
                obtain ⟨r8, hr8, hPlan⟩ := bind_ok_inv _ _ _ hPlan
                obtain ⟨r9, hr9, hPlan⟩ := bind_ok_inv _ _ _ hPlan
                obtain ⟨cf6, hcf6, hPlan⟩ := bind_ok_inv _ _ _ hPlan
                cases cf6 with
                | Break res => exact False.elim (from_residual_not_ok _ res plan hPlan)
                | Continue ckImg =>
                  dsimp only at hPlan
                  have hRes := core.result.Result.Ok.inj (Result.ok_injective hPlan)
                  cases hRes
                  have hR9Ok := try_branch_continue_inv r9 ckImg hcf6
                  rw [hR9Ok] at hr9
                  have hR8Ok := map_err_ok_inv _ r8 () ckImg hr9
                  rw [hR8Ok] at hr8
                  refine ⟨pStmt.checkpoint,
                    ⟨gRoot, pStmt.checkpoint.checkpoint_sequence, before, lKeys, lStates, hLanesHeld, hGlobalEq⟩,
                    ?_, rfl, hCkFields.2.symm, rfl, encode_checkpoint_decode_roundtrip pStmt.checkpoint ckImg hr8⟩
                  rw [hCkFields.1]; exact hToB

/-- From `validate_pair_forest_request_accounts_v1`, extract that `checkpoint.global_root = terminalAnchorRoot request`,
`checkpoint.checkpoint_sequence = terminalAnchorSeq request`, `checkpoint.master = terminalPoolBytes request`,
and `Pubkey.to_bytes master_account.key = .ok (terminalPoolBytes request)` — for BOTH `PrivateTransfer` AND `Withdrawal`. -/
theorem validate_request_anchor_extract
    (pool : solana_pubkey.Pubkey)
    (ma ca la : solana_account_info.AccountInfo)
    (master : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1)
    (ck : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestCheckpointV1)
    (lane : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1)
    (req : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
    (h : pair_forest.validate_pair_forest_request_accounts_v1 pool ma ca la master ck lane req = .ok (.Ok ())) :
    ck.global_root = terminalAnchorRoot req ∧
    ck.checkpoint_sequence = terminalAnchorSeq req ∧
    ck.master = terminalPoolBytes req ∧
    solana_pubkey.Pubkey.to_bytes ma.key = .ok (terminalPoolBytes req) := by
  have hBytesEq := bytes_eq_of_array_ne_false
  have hDigestEq := digest_eq_of_array_ne_false
  unfold pair_forest.validate_pair_forest_request_accounts_v1 at h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨b0, _, h⟩ := bind_ok_inv _ _ _ h
  cases b0 with
  | true => simp only [↓reduceIte] at h; obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h; cases Result.ok_injective h
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    cases hp : req.public with
    | PrivateTransfer pub =>
      rw [hp] at h
      obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
      obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
      obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
      obtain ⟨cf, _, h⟩ := bind_ok_inv _ _ _ h
      cases cf with
      | Break res =>
        dsimp only at h
        unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at h
        cases res with
        | Ok x => cases x
        | Err e =>
          dsimp only at h
          obtain ⟨pe, _, h⟩ := bind_ok_inv _ _ _ h
          cases Result.ok_injective h
      | Continue _ =>
        obtain ⟨a2, ha2, h⟩ := bind_ok_inv _ _ _ h
        obtain ⟨b1, hb1, h⟩ := bind_ok_inv _ _ _ h
        cases b1 with
        | true => simp only [↓reduceIte] at h; obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h; cases Result.ok_injective h
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨b2, _, h⟩ := bind_ok_inv _ _ _ h
          cases b2 with
          | true => simp only [↓reduceIte] at h; obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h; cases Result.ok_injective h
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at h
            obtain ⟨b3, _, h⟩ := bind_ok_inv _ _ _ h
            cases b3 with
            | true => simp only [↓reduceIte] at h; obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h; cases Result.ok_injective h
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at h
              obtain ⟨b4, _, h⟩ := bind_ok_inv _ _ _ h
              cases b4 with
              | true => simp only [↓reduceIte] at h; obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h; cases Result.ok_injective h
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at h
                obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
                obtain ⟨b5, _, h⟩ := bind_ok_inv _ _ _ h
                cases b5 with
                | true => simp only [↓reduceIte] at h; obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h; cases Result.ok_injective h
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte] at h
                  obtain ⟨b6, hb6, h⟩ := bind_ok_inv _ _ _ h
                  cases b6 with
                  | true => simp only [↓reduceIte] at h; obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h; cases Result.ok_injective h
                  | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte] at h
                    obtain ⟨b7, _, h⟩ := bind_ok_inv _ _ _ h
                    cases b7 with
                    | true => simp only [↓reduceIte] at h; obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h; cases Result.ok_injective h
                    | false =>
                      simp only [Bool.false_eq_true, ↓reduceIte] at h
                      by_cases hSeq : ck.checkpoint_sequence = pub.anchor_sequence
                      · have hBne : (ck.checkpoint_sequence != pub.anchor_sequence) = false := bne_eq_false_iff_eq.mpr hSeq
                        rw [hBne] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
                        obtain ⟨b8, hb8, h⟩ := bind_ok_inv _ _ _ h
                        cases b8 with
                        | true => simp only [↓reduceIte] at h; obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h; cases Result.ok_injective h
                        | false =>
                          refine ⟨?_, ?_, ?_, ?_⟩
                          · simpa [terminalAnchorRoot, hp] using hDigestEq ck.global_root pub.anchor_root hb8
                          · simpa [terminalAnchorSeq, hp] using hSeq
                          · simpa [terminalPoolBytes, hp] using hBytesEq ck.master pub.pool hb6
                          · have heq := hBytesEq pub.pool a2 hb1
                            simpa [terminalPoolBytes, hp, heq] using ha2
                      · have hBne : (ck.checkpoint_sequence != pub.anchor_sequence) = true := bne_iff_ne.mpr hSeq
                        rw [hBne] at h; simp only [↓reduceIte] at h
                        obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h; cases Result.ok_injective h
    | Withdrawal pub =>
      rw [hp] at h
      obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
      obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
      obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
      obtain ⟨cf, _, h⟩ := bind_ok_inv _ _ _ h
      cases cf with
      | Break res =>
        dsimp only at h
        unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at h
        cases res with
        | Ok x => cases x
        | Err e =>
          dsimp only at h
          obtain ⟨pe, _, h⟩ := bind_ok_inv _ _ _ h
          cases Result.ok_injective h
      | Continue _ =>
        obtain ⟨a2, ha2, h⟩ := bind_ok_inv _ _ _ h
        obtain ⟨b1, hb1, h⟩ := bind_ok_inv _ _ _ h
        cases b1 with
        | true => simp only [↓reduceIte] at h; obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h; cases Result.ok_injective h
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨b2, _, h⟩ := bind_ok_inv _ _ _ h
          cases b2 with
          | true => simp only [↓reduceIte] at h; obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h; cases Result.ok_injective h
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at h
            obtain ⟨b3, _, h⟩ := bind_ok_inv _ _ _ h
            cases b3 with
            | true => simp only [↓reduceIte] at h; obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h; cases Result.ok_injective h
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at h
              obtain ⟨b4, _, h⟩ := bind_ok_inv _ _ _ h
              cases b4 with
              | true => simp only [↓reduceIte] at h; obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h; cases Result.ok_injective h
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at h
                obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
                obtain ⟨b5, _, h⟩ := bind_ok_inv _ _ _ h
                cases b5 with
                | true => simp only [↓reduceIte] at h; obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h; cases Result.ok_injective h
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte] at h
                  obtain ⟨b6, hb6, h⟩ := bind_ok_inv _ _ _ h
                  cases b6 with
                  | true => simp only [↓reduceIte] at h; obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h; cases Result.ok_injective h
                  | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte] at h
                    obtain ⟨b7, _, h⟩ := bind_ok_inv _ _ _ h
                    cases b7 with
                    | true => simp only [↓reduceIte] at h; obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h; cases Result.ok_injective h
                    | false =>
                      simp only [Bool.false_eq_true, ↓reduceIte] at h
                      by_cases hSeq : ck.checkpoint_sequence = pub.anchor_sequence
                      · have hBne : (ck.checkpoint_sequence != pub.anchor_sequence) = false := bne_eq_false_iff_eq.mpr hSeq
                        rw [hBne] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
                        obtain ⟨b8, hb8, h⟩ := bind_ok_inv _ _ _ h
                        cases b8 with
                        | true => simp only [↓reduceIte] at h; obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h; cases Result.ok_injective h
                        | false =>
                          refine ⟨?_, ?_, ?_, ?_⟩
                          · simpa [terminalAnchorRoot, hp] using hDigestEq ck.global_root pub.anchor_root hb8
                          · simpa [terminalAnchorSeq, hp] using hSeq
                          · simpa [terminalPoolBytes, hp] using hBytesEq ck.master pub.pool hb6
                          · have heq := hBytesEq pub.pool a2 hb1
                            simpa [terminalPoolBytes, hp, heq] using ha2
                      · have hBne : (ck.checkpoint_sequence != pub.anchor_sequence) = true := bne_iff_ne.mpr hSeq
                        rw [hBne] at h; simp only [↓reduceIte] at h
                        obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h; cases Result.ok_injective h

/-- From `load_terminal_inputs_v1` + `PoolBorrowCarried` + per-root `EntryOwner8` + `EntryData`,
extract that `accounts[1]` is a Pool-owned `ASC8` checkpoint in `before` whose `global_root` equals
`terminalAnchorRoot inputs.request` and `checkpoint_sequence` equals `terminalAnchorSeq inputs.request`! -/
theorem terminal_load_anchor_extract
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (cellBytes : PoolCellBytes)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (root : Execution21)
    (pool : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (hEntryOwner : EntryOwner8 accounts root.pre)
    (hEntryData : AspisContracts.EntryData cellBytes accounts root)
    (inputs : pair_forest.TerminalInputsV1)
    (hLoad : pair_forest.load_terminal_inputs_v1 pool accounts data = .ok (.Ok inputs)) :
    ∃ (ma ca : solana_account_info.AccountInfo),
      Slice.index_usize accounts 0#usize = .ok ma ∧
      Slice.index_usize accounts 1#usize = .ok ca ∧
      solana_pubkey.Pubkey.to_bytes ma.key = .ok (terminalPoolBytes inputs.request) ∧
      CheckpointAccountDecodes pool (terminalPoolBytes inputs.request) root.pre ca.key inputs.checkpoint ∧
      inputs.checkpoint.global_root = terminalAnchorRoot inputs.request ∧
      inputs.checkpoint.checkpoint_sequence = terminalAnchorSeq inputs.request := by
  unfold pair_forest.load_terminal_inputs_v1 at hLoad
  obtain ⟨r, hr, hLoad⟩ := bind_ok_inv _ _ _ hLoad
  obtain ⟨cf, hcf, hLoad⟩ := bind_ok_inv _ _ _ hLoad
  cases cf with
  | Break res => exact False.elim (from_residual_not_ok _ res inputs hLoad)
  | Continue p =>
    rcases p with ⟨reqBytes, hints⟩
    dsimp only at hLoad
    obtain ⟨r1, hr1, hLoad⟩ := bind_ok_inv _ _ _ hLoad
    obtain ⟨cf1, hcf1, hLoad⟩ := bind_ok_inv _ _ _ hLoad
    cases cf1 with
    | Break res => exact False.elim (from_residual_not_ok _ res inputs hLoad)
    | Continue req =>
      dsimp only at hLoad
      obtain ⟨bEmpty, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
      cases bEmpty with
      | true => simp only [↓reduceIte] at hLoad; cases Result.ok_injective hLoad
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hLoad
        obtain ⟨ma, hMa, hLoad⟩ := bind_ok_inv _ _ _ hLoad
        split at hLoad
        · cases Result.ok_injective hLoad
        · obtain ⟨ca, hCa, hLoad⟩ := bind_ok_inv _ _ _ hLoad
          split at hLoad
          · cases Result.ok_injective hLoad
          · obtain ⟨la, hLa, hLoad⟩ := bind_ok_inv _ _ _ hLoad
            obtain ⟨r2, hr2, hLoad⟩ := bind_ok_inv _ _ _ hLoad
            obtain ⟨cf2, hcf2, hLoad⟩ := bind_ok_inv _ _ _ hLoad
            cases cf2 with
            | Break res => exact False.elim (from_residual_not_ok _ res inputs hLoad)
            | Continue mst =>
              dsimp only at hLoad
              obtain ⟨r3, hr3, hLoad⟩ := bind_ok_inv _ _ _ hLoad
              obtain ⟨cf3, hcf3, hLoad⟩ := bind_ok_inv _ _ _ hLoad
              cases cf3 with
              | Break res => exact False.elim (from_residual_not_ok _ res inputs hLoad)
              | Continue ckp =>
                dsimp only at hLoad
                have hDecCk : pair_forest.decode_terminal_checkpoint_box_v1 pool ma.key ca = .ok (.Ok ckp) := by
                  rw [← try_branch_continue_inv r3 ckp hcf3]; exact hr3
                obtain ⟨nul, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
                obtain ⟨r4, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
                obtain ⟨r5, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
                obtain ⟨cf4, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
                cases cf4 with
                | Break res => exact False.elim (from_residual_not_ok _ res inputs hLoad)
                | Continue ol =>
                  dsimp only at hLoad
                  obtain ⟨r6, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
                  obtain ⟨cf5, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
                  cases cf5 with
                  | Break res => exact False.elim (from_residual_not_ok _ res inputs hLoad)
                  | Continue ln =>
                    dsimp only at hLoad
                    obtain ⟨r7, hr7, hLoad⟩ := bind_ok_inv _ _ _ hLoad
                    obtain ⟨cf6, hcf6, hLoad⟩ := bind_ok_inv _ _ _ hLoad
                    cases cf6 with
                    | Break res => exact False.elim (from_residual_not_ok _ res inputs hLoad)
                    | Continue u7 =>
                      dsimp only at hLoad
                      have hVal : pair_forest.validate_pair_forest_request_accounts_v1 pool ma ca la mst ckp ln req = .ok (.Ok ()) := by
                        rw [← try_branch_continue_inv r7 u7 hcf6]; exact hr7
                      obtain ⟨hRootEq, hSeqEq, hMasterEq, hToB⟩ :=
                        validate_request_anchor_extract pool ma ca la mst ckp ln req hVal
                      have hInpEq : inputs.request = req ∧ inputs.checkpoint = ckp := by
                        cases hp : req.public with
                        | PrivateTransfer pt =>
                          rw [hp] at hLoad; dsimp only at hLoad
                          obtain ⟨⟨feeAmt, _⟩, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
                          obtain ⟨vl, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
                          split at hLoad
                          · cases Result.ok_injective hLoad
                          · split at hLoad
                            · have hOk := core.result.Result.Ok.inj (Result.ok_injective hLoad)
                              subst hOk; exact ⟨rfl, rfl⟩
                            · split at hLoad
                              · cases Result.ok_injective hLoad
                              · split at hLoad
                                · cases Result.ok_injective hLoad
                                · have hOk := core.result.Result.Ok.inj (Result.ok_injective hLoad)
                                  subst hOk; exact ⟨rfl, rfl⟩
                        | Withdrawal wdr =>
                          rw [hp] at hLoad; dsimp only at hLoad
                          obtain ⟨⟨feeAmt, _⟩, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
                          obtain ⟨vl, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
                          split at hLoad
                          · cases Result.ok_injective hLoad
                          · have hOk := core.result.Result.Ok.inj (Result.ok_injective hLoad)
                            subst hOk; exact ⟨rfl, rfl⟩
                      have hCkDec : CheckpointAccountDecodes pool (terminalPoolBytes req) root.pre ca.key ckp := by
                        unfold pair_forest.decode_terminal_checkpoint_box_v1 at hDecCk
                        obtain ⟨rc, hrc, hDecCk⟩ := bind_ok_inv _ _ _ hDecCk
                        obtain ⟨cfc, hcfc, hDecCk⟩ := bind_ok_inv _ _ _ hDecCk
                        cases cfc with
                        | Break res => exact False.elim (from_residual_not_ok _ res ckp hDecCk)
                        | Continue ckp' =>
                          dsimp only at hDecCk
                          have hEqC := core.result.Result.Ok.inj (Result.ok_injective hDecCk)
                          subst hEqC
                          have hRet : pair_forest.decode_retained_pair_forest_checkpoint_account_v1 pool ma.key ca = .ok (.Ok ckp') := by
                            rw [← try_branch_continue_inv rc ckp' hcfc]; exact hrc
                          unfold pair_forest.decode_retained_pair_forest_checkpoint_account_v1 at hRet
                          obtain ⟨ra, hra, hRet⟩ := bind_ok_inv _ _ _ hRet
                          obtain ⟨cfa, hcfa, hRet⟩ := bind_ok_inv _ _ _ hRet
                          cases cfa with
                          | Break res => exact False.elim (from_residual_not_ok _ res ckp' hRet)
                          | Continue _ =>
                            dsimp only at hRet
                            have hOwnA := require_program_account_owner eqRow ca pool false
                              (by rw [← try_branch_continue_inv ra () hcfa]; exact hra)
                            split at hRet
                            · cases Result.ok_injective hRet
                            · obtain ⟨⟨rB, _⟩, hBorrow, hRet⟩ := bind_ok_inv _ _ _ hRet
                              cases rB with
                              | Err _ => cases Result.ok_injective hRet
                              | Ok refD =>
                                obtain ⟨slD, hDeref, hRet⟩ := bind_ok_inv _ _ _ hRet
                                obtain ⟨rDec, hDec, hRet⟩ := bind_ok_inv _ _ _ hRet
                                obtain ⟨rMap, hMap, hRet⟩ := bind_ok_inv _ _ _ hRet
                                obtain ⟨cfd, hcfd, hRet⟩ := bind_ok_inv _ _ _ hRet
                                cases cfd with
                                | Break res => exact False.elim (from_residual_not_ok _ res ckp' hRet)
                                | Continue valC =>
                                  dsimp only at hRet
                                  obtain ⟨_, _, hRet⟩ := bind_ok_inv _ _ _ hRet
                                  obtain ⟨bNe, _, hRet⟩ := bind_ok_inv _ _ _ hRet
                                  cases bNe with
                                  | true =>
                                    simp only [↓reduceIte] at hRet
                                    obtain ⟨_, _, hRet⟩ := bind_ok_inv _ _ _ hRet; cases Result.ok_injective hRet
                                  | false =>
                                    simp only [Bool.false_eq_true, ↓reduceIte] at hRet
                                    obtain ⟨_, _, hRet⟩ := bind_ok_inv _ _ _ hRet
                                    obtain ⟨_, _, hRet⟩ := bind_ok_inv _ _ _ hRet
                                    obtain ⟨_, _, hRet⟩ := bind_ok_inv _ _ _ hRet
                                    obtain ⟨_, _, hRet⟩ := bind_ok_inv _ _ _ hRet
                                    obtain ⟨_, _, hRet⟩ := bind_ok_inv _ _ _ hRet
                                    obtain ⟨bM, _, hRet⟩ := bind_ok_inv _ _ _ hRet
                                    cases bM with
                                    | false =>
                                      simp only [Bool.false_eq_true, ↓reduceIte] at hRet
                                      obtain ⟨_, _, hRet⟩ := bind_ok_inv _ _ _ hRet; cases Result.ok_injective hRet
                                    | true =>
                                      simp only [↓reduceIte, Result.ok.injEq, core.result.Result.Ok.injEq] at hRet
                                      subst hRet
                                      have hData := borrow_data_carried cellBytes carried root.pre ca
                                        (hEntryData 1#usize ca hCa) refD _ slD hBorrow hDeref
                                      have hMapOk := try_branch_continue_inv rMap valC hcfd
                                      rw [hMapOk] at hMap
                                      have hDecOk := map_err_ok_inv _ rDec () valC hMap
                                      rw [hDecOk, hData] at hDec
                                      exact ⟨(hEntryOwner 1#usize ca hCa).symm.trans hOwnA, hDec, hMasterEq⟩
                      rw [hInpEq.1, hInpEq.2]
                      exact ⟨ma, ca, hMa, hCa, hToB, hCkDec, hRootEq, hSeqEq⟩

/-! ## 5. Per-Handler `CheckpointHistoryInv` Preservation & Step Theorems -/

/-- Generic step lemma for a single `.WRITE` preserving `CheckpointHistoryInv`:
if `w` satisfies `poolWriteData`, `lo ≤ hi`, `hi - lo = bytes.length`, `hi ≤ (st a.key).data.length`,
`write_account_data_v1 = .ok (.Ok ())`, AND either `192 < hi`, OR `(lo = 0 ∧ bytes[2]? = some 80)`
(`"ASPR"`), OR `(st a.key).data.length ≠ 192`, then `w a lo hi bytes st` preserves `CheckpointHistoryInv`. -/
theorem write_step_preserves_checkpoint_history
    (pool master : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (w : WriteDataPostState)
    (writeData : AspisContracts.AccountWriteBoundary.poolWriteData w)
    (a : solana_account_info.AccountInfo) (lo hi : Usize) (bytes : Slice U8)
    (st : PhysicalAccountState)
    (history : List (RecordedCheckpoint pool master))
    (hInv : CheckpointHistoryInv pool master masterBytes history st)
    (hLoHi : lo.val ≤ hi.val) (hSub : hi.val - lo.val = bytes.val.length)
    (hInB : hi.val ≤ (st a.key).copied_data.deref.val.length)
    (hWrOk : account_write.write_account_data_v1 a lo hi bytes = .ok (.Ok ()))
    (hNot192 : 192 < hi.val ∨ (lo = 0#usize ∧ bytes.val[2]? = some 80#u8) ∨
      (st a.key).copied_data.deref.val.length ≠ 192) :
    CheckpointHistoryInv pool master masterBytes history (w a lo hi bytes st) := by
  intro k ck hDec
  have hwd := writeData a lo hi bytes st hLoHi hSub hInB hWrOk
  by_cases hk : k = a.key
  · subst hk
    have hLen192 := decode_checkpoint_len_192 _ ck hDec.2.1
    have hPostLen : (w a lo hi bytes st a.key).copied_data.deref.val.length =
        (st a.key).copied_data.deref.val.length := by
      rw [hwd.2.2.1, List.length_append, List.length_append, List.length_take, List.length_drop]
      omega
    rcases hNot192 with hBig | ⟨rfl, hByte2⟩ | hNeLen
    · omega
    · have h2 := write_zero_byte2 w writeData a hi bytes st 80#u8 (by simpa using hSub) hInB hWrOk hByte2
      have h67 := decode_checkpoint_byte2_67 _ ck hDec.2.1
      rw [h2] at h67
      exact False.elim ((by decide : (80#u8) ≠ (67#u8)) (Option.some.inj h67))
    · exact False.elim (hNeLen (hPostLen.symm.trans hLen192))
  · have hSame := hwd.2.2.2 k hk
    exact hInv k ck (checkpointAccountDecodes_of_data_owner_eq
      (congrArg account_write.AccountCopyV1.copied_owner hSame)
      (congrArg account_write.AccountCopyV1.copied_data hSame) hDec)

/-- Generic CPI-only log preservation: a log containing ONLY foreign `.pool` calls (`≠ pool`)
preserves `CheckpointHistoryInv` AND preserves data/owner of every Pool-owned key! -/
theorem foreign_pool_calls_preserve_checkpoint_history {R : Type}
    (pool master : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (ownerRow : PoolCpiOwnerWriteRow pool u s v)
    (zeroAssign : ForeignZeroAssignCpi pool u s v)
    (writeFrame : AspisContracts.AccountWriteBoundary.poolFrame12 w)
    (before : PhysicalAccountState) (calls : List (CallRecord R))
    (history : List (RecordedCheckpoint pool master))
    (hF : ∀ c ∈ calls, (instruction c).program_id ≠ pool)
    (hInv : CheckpointHistoryInv pool master masterBytes history before) :
    CheckpointHistoryInv pool master masterBytes history (fold u s v w before (calls.map Entry.pool)) := by
  intro k ck hDec
  have hCpi : ∀ e ∈ calls.map Entry.pool, match e with
      | .pool c => (instruction c).program_id ≠ pool
      | .verifier (.invoke_for_return_data _ _ ix _ _) => ix.program_id ≠ pool
      | .WRITE a _ _ _ _ => a.key ≠ k := by
    intro e he
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp he
    exact hF c hc
  have h1 := fold_preserves_unwritten_pool_key pool u s v w ownerRow zeroAssign writeFrame before
    (calls.map Entry.pool) k hCpi
  have hNz := checkpointAccountDecodes_nonzero hDec
  by_cases hPreOwn : (before k).copied_owner = pool
  · obtain ⟨hO, hD⟩ := h1.1 hPreOwn
    exact hInv k ck (checkpointAccountDecodes_of_data_owner_eq (hO.trans hPreOwn.symm) hD hDec)
  · obtain ⟨x, hxMem, hxNe⟩ := hNz.2
    exact False.elim (hxNe (h1.2 hPreOwn hNz.1 x hxMem))

/-- Generic lemma: if a log `log` has all `.pool` CPIs foreign (`≠ pool`), NO `.verifier` CPIs,
and EVERY `.WRITE a start stop bytes (.Ok ())` in `log` satisfies EITHER `stop.val > 192` OR
`(start = 0#usize ∧ bytes.val[2]? = some 80#u8)` (root-history page prefix `"ASPR"`),
then `fold u s v w before log` preserves `CheckpointHistoryInv` unchanged! -/
theorem fold_preserves_checkpoint_history_no_192_write {R : Type}
    (pool master : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (ownerRow : PoolCpiOwnerWriteRow pool u s v)
    (zeroAssign : ForeignZeroAssignCpi pool u s v)
    (writeData : AspisContracts.AccountWriteBoundary.poolWriteData w)
    (writeFrame : AspisContracts.AccountWriteBoundary.poolFrame12 w)
    (before : PhysicalAccountState) (log : List (Entry R))
    (history : List (RecordedCheckpoint pool master))
    (hInv : CheckpointHistoryInv pool master masterBytes history before)
    (hBounds : WriteLogInBounds u s v w before log)
    (hPoolCpi : ∀ c, .pool c ∈ log → (instruction c).program_id ≠ pool)
    (hNoVer : ∀ c, .verifier c ∉ log)
    (hWriteGood : ∀ a start stop bytes ans, .WRITE a start stop bytes ans ∈ log →
      ans = .Ok () ∧
      account_write.write_account_data_v1 a start stop bytes = .ok (.Ok ()) ∧
      start.val ≤ stop.val ∧ stop.val - start.val = bytes.val.length ∧
      (192 < stop.val ∨ (start = 0#usize ∧ bytes.val[2]? = some 80#u8))) :
    CheckpointHistoryInv pool master masterBytes history (fold u s v w before log) := by
  induction log generalizing before with
  | nil => exact hInv
  | cons e tl ih =>
    have hRestP : ∀ c, .pool c ∈ tl → (instruction c).program_id ≠ pool :=
      fun c hc => hPoolCpi c (List.mem_cons_of_mem _ hc)
    have hRestV : ∀ c, .verifier c ∉ tl := fun c hc => hNoVer c (List.mem_cons_of_mem _ hc)
    have hRestW : ∀ a start stop bytes ans, .WRITE a start stop bytes ans ∈ tl → _ :=
      fun a lo hi b ans hm => hWriteGood a lo hi b ans (List.mem_cons_of_mem _ hm)
    cases e with
    | pool c =>
      have hNe := hPoolCpi c (List.mem_cons_self ..)
      have hStep := foreign_pool_calls_preserve_checkpoint_history pool master masterBytes u s v w
        ownerRow zeroAssign writeFrame before [c] history
        (fun x hx => by obtain rfl := List.mem_singleton.mp hx; exact hNe) hInv
      exact ih (effect u s v w before (.pool c)) hStep hBounds.2 hRestP hRestV hRestW
    | verifier vc =>
      exact False.elim (hNoVer vc (List.mem_cons_self ..))
    | WRITE a lo hi bytes ans =>
      obtain ⟨rfl, hWrOk, hLoHi, hSub, hBigOrMagic⟩ := hWriteGood a lo hi bytes ans (List.mem_cons_self ..)
      obtain ⟨hInB, hRestB⟩ := hBounds
      have hStep := write_step_preserves_checkpoint_history pool master masterBytes w writeData
        a lo hi bytes before history hInv hLoHi hSub hInB hWrOk
        (hBigOrMagic.elim Or.inl (Or.inr ∘ Or.inl))
      exact ih (w a lo hi bytes before) hStep hRestB hRestP hRestV hRestW

private theorem initializeWrites_write_stop_gt_192 {R : Type}
    (accounts : Slice solana_account_info.AccountInfo)
    (created : pair_forest.InitializeCreatedV1) (masterImg : Array U8 384#usize)
    (laneImgs : Slice (Array U8 768#usize)) (initial final : List (Entry R))
    (h : initializeWrites accounts created masterImg laneImgs initial = .ok (.Ok (), final)) :
    ∀ a start stop bytes ans, .WRITE a start stop bytes ans ∈ final →
      .WRITE a start stop bytes ans ∈ initial ∨ 192 < stop.val := by
  unfold initializeWrites write emit at h
  trace_steps h
  all_goals
    have hwe := Result.ok_injective h
    cases hwe
    intro a start stop bytes ans hMem
    simp only [List.append_assoc, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with hInit | h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
    · exact Or.inl hInit
    · cases h0; right
      unfold aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES
      decide
    all_goals
      cases ‹Entry.WRITE a start stop bytes ans = Entry.WRITE _ _ _ _ _›
      right
      have h768 : _ = 768#usize := Result.ok_injective ((by assumption : _ = .ok _).symm.trans lane_bytes_const_768)
      rw [h768]; decide

/-- **Handler 1 (`AS8I` `initialize`, SPL & native)**: preserves `CheckpointHistoryInv` unchanged!
Every write in `initializeTrace` has `stop = 384` (master) or `stop = 768` (lanes 0..7) — strictly `> 192` —
and all CPIs target `system` or `token` (`≠ pool`). -/
theorem initialize_preserves_checkpoint_history
    (pool token system master : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (builders : SystemBuilders12)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
    (hPoolNeTok : pool ≠ token)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (ownerRow : PoolCpiOwnerWriteRow pool u s v)
    (zeroAssign : ForeignZeroAssignCpi pool u s v)
    (writeData : AspisContracts.AccountWriteBoundary.poolWriteData w)
    (writeFrame : AspisContracts.AccountWriteBoundary.poolFrame12 w)
    (root : Execution21) (hSucc : root.RootSuccess)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (rent : solana_rent.Rent) (r0 r1 : Unit) (log : List (Entry Unit))
    (hSrc : initializeTrace solana pool accounts data rent r0 [] = .ok ((.Ok (), r1), log))
    (hFaithful : DataOwnerFaithfulLogs
      (fun l => ∃ st, initializeTrace solana pool accounts data rent r0 [] = .ok ((.Ok (), st), l))
      u s v w root)
    (hBounds : WriteLogInBounds u s v w root.pre log)
    (history : List (RecordedCheckpoint pool master))
    (hInv : CheckpointHistoryInv pool master masterBytes history root.pre) :
    CheckpointHistoryInv pool master masterBytes history root.post := by
  have hEp := hFaithful hSucc log ⟨r1, hSrc⟩
  obtain ⟨hPoolCpi, hNoVer⟩ := initialize_cpis_foreign builders pool token hPoolNeSys hPoolNeTok tokenId
    solana accounts data rent r0 r1 log hSrc
  have hAllStopGt192 : ∀ a start stop bytes ans, .WRITE a start stop bytes ans ∈ log → 192 < stop.val := by
    have hSrc' := hSrc
    unfold initializeTrace nativeInitializeTrace at hSrc'
    trace_steps hSrc'
    all_goals
      try casesm* _ × _
      trace_steps hSrc'
      have he := Result.ok_injective hSrc'
      try casesm* _ × _; cases he; try casesm* Unit
      simp only [Result.ok.injEq] at *
      try unfold create_initialize_accounts_v1Trace at *
      try unfold create_native_initialize_accounts_v1Trace at *
      obtain ⟨calls, _, hLE⟩ := collect_inv _ Entry.pool [] _ _ _ (by assumption)
      simp only [List.nil_append] at hLE
      intro a start stop bytes ans hMem
      have hGt := initializeWrites_write_stop_gt_192 accounts _ _ _ _ _ (by assumption) a start stop bytes ans hMem
      rcases hGt with hOld | hBig
      · rw [hLE] at hOld; obtain ⟨_, _, hbad⟩ := List.mem_map.mp hOld; cases hbad
      · exact hBig
  have hFoldInv : CheckpointHistoryInv pool master masterBytes history (fold u s v w root.pre log) := by
    obtain ⟨_, _, _, _, _, _, _, logEq, facts⟩ :=
      initialize_source_facts eqRow solana pool system accounts data rent r0 r1 log systemId hSrc
    apply fold_preserves_checkpoint_history_no_192_write pool master masterBytes u s v w
      ownerRow zeroAssign writeData writeFrame root.pre log history hInv hBounds hPoolCpi hNoVer
    intro a start stop bytes ans hMem
    have hGt := hAllStopGt192 a start stop bytes ans hMem
    rw [logEq] at hMem
    rcases List.mem_append.mp hMem with hOld | hWr
    · obtain ⟨_, _, hbad⟩ := List.mem_map.mp hOld; cases hbad
    · obtain ⟨_, _, _, _, _, _, _, _, hRange, hAns, hWrOk⟩ := facts a start stop bytes ans hWr
      exact ⟨hAns, hWrOk, hRange.1, hRange.2.1, Or.inl hGt⟩
  intro k ck hDec
  exact hFoldInv k ck (checkpointAccountDecodes_of_data_owner_eq (hEp k).1 (hEp k).2 hDec)

private theorem root_page_header_has_to_bytes
    (key : solana_pubkey.Pubkey) (pn fs : U64) (filled : U16) (hdr : Array U8 64#usize)
    (h : history.root_page_header_bytes_v1 key pn fs filled = .ok hdr) :
    ∃ lb, solana_pubkey.Pubkey.to_bytes key = .ok lb := by
  unfold history.root_page_header_bytes_v1 at h
  trace_steps h
  all_goals exact ⟨_, by assumption⟩

/-- Helper: every `Entry.WRITE` in `rootWrites pa pw` either writes `0..96`/`0..128` with byte 2 = `80#u8`
(`"ASPR"`, from `new_root_page_prefix_one_v1` / `new_root_page_prefix_two_v1`) OR targets an existing
validated 8256-byte page (`AppendOne`, whose `start..stop` preserves length `8256 > 192`). -/
theorem prefix_one_byte2_80
    (key : solana_pubkey.Pubkey) (pn fs : U64) (root : Digest12) (out : Array U8 96#usize)
    (h : history.new_root_page_prefix_one_v1 key pn fs root = .ok out) :
    out.val[2]? = some 80#u8 := by
  have hToB : ∃ lb, solana_pubkey.Pubkey.to_bytes key = .ok lb := by
    unfold history.new_root_page_prefix_one_v1 at h
    obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨a, ha, _⟩ := bind_ok_inv _ _ _ h
    exact root_page_header_has_to_bytes key pn fs 1#u16 a ha
  obtain ⟨lb, hlb⟩ := hToB
  obtain ⟨out', h', hVal⟩ := prefix_one30 key lb hlb pn fs root
  have hEq : out = out' := Result.ok_injective (h.symm.trans h')
  rw [hEq, hVal]
  simp [PagePrefixOne30, Header30]

theorem prefix_two_byte2_80
    (key : solana_pubkey.Pubkey) (first second : Digest12) (out : Array U8 128#usize)
    (h : history.new_root_page_prefix_two_v1 key 0#u64 0#u64 first second = .ok out) :
    out.val[2]? = some 80#u8 := by
  have hToB : ∃ lb, solana_pubkey.Pubkey.to_bytes key = .ok lb := by
    unfold history.new_root_page_prefix_two_v1 at h
    obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨a, ha, _⟩ := bind_ok_inv _ _ _ h
    exact root_page_header_has_to_bytes key 0#u64 0#u64 2#u16 a ha
  obtain ⟨lb, hlb⟩ := hToB
  obtain ⟨out', h', hVal⟩ := spec_result (prefix_probe27 key lb hlb first second)
  have hEq : out = out' := Result.ok_injective (h.symm.trans h')
  rw [hEq, hVal]
  simp [PagePrefix27]

private theorem trace_lift_inv {R A B : Type} (m : Result A) (f : A → Trace R B)
    (l : List (Entry R)) (res : B × List (Entry R))
    (h : (do let a ← liftM m; f a) l = .ok res) :
    ∃ a, m = .ok a ∧ f a l = .ok res := by
  obtain ⟨⟨a, l'⟩, hm, hf⟩ := bind_ok_inv _ _ _ h
  obtain ⟨a0, ha0, heq⟩ := bind_ok_inv _ _ _ hm
  rcases Prod.mk.inj (Result.ok_injective heq) with ⟨rfl, rfl⟩
  exact ⟨a0, ha0, hf⟩

private theorem trace_bind_inv {R A B : Type} (m : Trace R A) (f : A → Trace R B)
    (l : List (Entry R)) (res : B × List (Entry R))
    (h : (do let a ← m; f a) l = .ok res) :
    ∃ a l', m l = .ok (a, l') ∧ f a l' = .ok res := by
  obtain ⟨⟨a, l'⟩, hm, hf⟩ := bind_ok_inv _ _ _ h
  exact ⟨a, l', hm, hf⟩

private theorem trace_emit_inv {R A B : Type} (x : Result A) (record : A → Entry R)
    (f : A → Trace R B) (l : List (Entry R)) (res : B × List (Entry R))
    (h : (do let a ← emit x record; f a) l = .ok res) :
    ∃ a, x = .ok a ∧ f a (l ++ [record a]) = .ok res := by
  obtain ⟨⟨a, l'⟩, hm, hf⟩ := bind_ok_inv _ _ _ h
  unfold emit at hm
  obtain ⟨a0, ha0, heq⟩ := bind_ok_inv _ _ _ hm
  rcases Prod.mk.inj (Result.ok_injective heq) with ⟨rfl, rfl⟩
  exact ⟨a0, ha0, hf⟩

private theorem trace_emit_end {R A : Type} (x : Result A) (record : A → Entry R)
    (l l' : List (Entry R)) (y : A)
    (h : emit x record l = .ok (y, l')) :
    x = .ok y ∧ l' = l ++ [record y] := by
  unfold emit at h
  obtain ⟨a0, ha0, heq⟩ := bind_ok_inv _ _ _ h
  rcases Prod.mk.inj (Result.ok_injective heq) with ⟨rfl, rfl⟩
  exact ⟨ha0, rfl⟩

private theorem trace_pure_ok_inv {R A : Type} (x : A) (l l' : List (Entry R)) (y : A)
    (h : (liftM (Result.ok x) : Trace R A) l = .ok (y, l')) :
    x = y ∧ l = l' := by
  obtain ⟨a, ha, heq⟩ := bind_ok_inv _ _ _ h
  cases Result.ok_injective ha
  exact Prod.mk.inj (Result.ok_injective heq)

private theorem root_page_bytes_const_8256 :
    aspis_statement.pool_v1.root_history.POOL_V1_ROOT_HISTORY_PAGE_ACCOUNT_BYTES = .ok 8256#usize := by
  have hCap : aspis_statement.pool_v1.root_history.POOL_V1_ROOT_HISTORY_CAPACITY = .ok 256#usize := by
    unfold aspis_statement.pool_v1.root_history.POOL_V1_ROOT_HISTORY_CAPACITY
      aspis_statement.pool_v1.root_history.POOL_V1_ROOT_HISTORY_CAPACITY_LOG2
    simp only [HShiftLeft.hShiftLeft, UScalar.shiftLeft_UScalar, UScalar.shiftLeft]
    have hlt : (8#u8).val < UScalarTy.Usize.numBits := by
      cases System.Platform.numBits_eq <;> simp [UScalarTy.numBits, Usize.numBits, *]
    simp only [hlt, ↓reduceIte]
    congr 1
    apply UScalar.val_eq_imp
    change (1#usize.bv <<< (8#u8).val).toNat = (256#usize).val
    rw [BitVec.toNat_shiftLeft]
    have h1 : (1#usize).bv.toNat = 1 := rfl
    have h8 : (8#u8).val = 8 := rfl
    have h256 : (256#usize).val = 256 := rfl
    rw [h1, h8, h256, Nat.mod_eq_of_lt (by
      cases System.Platform.numBits_eq <;> simp [UScalarTy.numBits, *])]
    rfl
  rw [aspis_statement.pool_v1.root_history.POOL_V1_ROOT_HISTORY_PAGE_ACCOUNT_BYTES,
    aspis_statement.pool_v1.root_history.POOL_V1_ROOT_HISTORY_PAGE_HEADER_BYTES,
    hCap, bind_ok]
  rw [AspisRefine.Parser.usize_mul_result 32#usize 256#usize 8192#usize (by decide)]
  simp only [bind_ok]
  exact AspisRefine.Parser.usize_add_result 64#usize 8192#usize 8256#usize (by decide)

private theorem validate_root_page_bytes_len
    (s : Slice U8) (expPool : solana_pubkey.Pubkey) (expPage : U64)
    (hdr : AspisX2.history.RootPageHeaderV1)
    (h : AspisX2.history.validate_root_page_bytes s expPool expPage = .ok (.Ok hdr)) :
    s.val.length = 8256 := by
  unfold AspisX2.history.validate_root_page_bytes at h
  obtain ⟨i1, hi1, h⟩ := bind_ok_inv _ _ _ h
  have h8256 : i1 = 8256#usize := Result.ok_injective (hi1.symm.trans root_page_bytes_const_8256)
  subst h8256
  by_cases hE : Slice.len s = 8256#usize
  · have hv := congrArg UScalar.val hE
    simpa [Slice.len] using hv
  · have hne : (Slice.len s != 8256#usize) = true := bne_iff_ne.mpr hE
    rw [hne] at h; simp only [↓reduceIte] at h
    obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h; cases Result.ok_injective h

theorem validate_lane_current_page_owner_and_len
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (cellBytes : PoolCellBytes)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (before : PhysicalAccountState)
    (pool : solana_pubkey.Pubkey)
    (la page : solana_account_info.AccountInfo)
    (lane : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1)
    (writable : Bool) (bumpHint : Option U8)
    (hPageOwn : page.owner = (before page.key).copied_owner)
    (hPageData : cellBytes page.data = (before page.key).copied_data.deref)
    (hdr : AspisX2.history.RootPageHeaderV1)
    (h : pair_forest.validate_lane_current_page pool la page lane writable bumpHint = .ok (.Ok hdr)) :
    (before page.key).copied_owner = pool ∧ (before page.key).copied_data.deref.val.length = 8256 := by
  unfold pair_forest.validate_lane_current_page at h
  obtain ⟨loc, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨r, hr, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨cf, hcf, h⟩ := bind_ok_inv _ _ _ h
  cases cf with
  | Break res => exact False.elim (from_residual_not_ok _ res hdr h)
  | Continue _ =>
    dsimp only at h
    have hOwn := require_program_account_owner eqRow page pool writable
      (by rw [← try_branch_continue_inv r () hcf]; exact hr)
    split at h
    · cases Result.ok_injective h
    · cases bumpHint with
      | none =>
        dsimp only at h
        obtain ⟨r1, _, h⟩ := bind_ok_inv _ _ _ h
        obtain ⟨cf1, _, h⟩ := bind_ok_inv _ _ _ h
        cases cf1 with
        | Break res => exact False.elim (from_residual_not_ok _ res hdr h)
        | Continue _ =>
          dsimp only at h
          obtain ⟨⟨r2, _⟩, hBorrow, h⟩ := bind_ok_inv _ _ _ h
          cases r2 with
          | Err _ => cases Result.ok_injective h
          | Ok refD =>
            obtain ⟨slD, hDeref, h⟩ := bind_ok_inv _ _ _ h
            obtain ⟨r3, hValB, h⟩ := bind_ok_inv _ _ _ h
            obtain ⟨cf2, hcf2, h⟩ := bind_ok_inv _ _ _ h
            cases cf2 with
            | Break res => exact False.elim (from_residual_not_ok _ res hdr h)
            | Continue h0 =>
              have hEq := try_branch_continue_inv r3 h0 hcf2
              rw [hEq] at hValB
              have hData := borrow_data_carried cellBytes carried before page hPageData refD _ slD hBorrow hDeref
              rw [hData] at hValB
              exact ⟨hPageOwn.symm.trans hOwn, validate_root_page_bytes_len _ _ _ h0 hValB⟩
      | some bh =>
        dsimp only at h
        obtain ⟨r1, _, h⟩ := bind_ok_inv _ _ _ h
        obtain ⟨cf1, _, h⟩ := bind_ok_inv _ _ _ h
        cases cf1 with
        | Break res => exact False.elim (from_residual_not_ok _ res hdr h)
        | Continue _ =>
          dsimp only at h
          obtain ⟨⟨r2, _⟩, hBorrow, h⟩ := bind_ok_inv _ _ _ h
          cases r2 with
          | Err _ => cases Result.ok_injective h
          | Ok refD =>
            obtain ⟨slD, hDeref, h⟩ := bind_ok_inv _ _ _ h
            obtain ⟨r3, hValB, h⟩ := bind_ok_inv _ _ _ h
            obtain ⟨cf2, hcf2, h⟩ := bind_ok_inv _ _ _ h
            cases cf2 with
            | Break res => exact False.elim (from_residual_not_ok _ res hdr h)
            | Continue h0 =>
              have hEq := try_branch_continue_inv r3 h0 hcf2
              rw [hEq] at hValB
              have hData := borrow_data_carried cellBytes carried before page hPageData refD _ slD hBorrow hDeref
              rw [hData] at hValB
              exact ⟨hPageOwn.symm.trans hOwn, validate_root_page_bytes_len _ _ _ h0 hValB⟩

/-- **Handler 2 (`AS8D` `deposit`, SPL & native)**: preserves `CheckpointHistoryInv` unchanged!
Writes only `la` (`0..768`, `768 > 192`) and `pa` (either `OneRootPrefix`/`TwoRootPrefix` with byte 2
`= 80#u8 ≠ 67#u8`, or `AppendOne` on an existing 8256 B page whose length stays `8256 ≠ 192`). -/
theorem deposit_preserves_checkpoint_history
    (pool token system master : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (cellBytes : PoolCellBytes)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (builders : SystemBuilders12)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
    (hPoolNeTok : pool ≠ token)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (ownerRow : PoolCpiOwnerWriteRow pool u s v)
    (zeroAssign : ForeignZeroAssignCpi pool u s v)
    (writeData : AspisContracts.AccountWriteBoundary.poolWriteData w)
    (writeFrame : AspisContracts.AccountWriteBoundary.poolFrame12 w)
    (root : Execution21) (hSucc : root.RootSuccess)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (rent : solana_rent.Rent) (r0 r1 : Unit) (log : List (Entry Unit))
    (hSrc : depositTrace solana pool accounts data rent r0 [] = .ok ((.Ok (), r1), log))
    (hFaithful : DataOwnerFaithfulLogs
      (fun l => ∃ st, depositTrace solana pool accounts data rent r0 [] = .ok ((.Ok (), st), l))
      u s v w root)
    (hBounds : WriteLogInBounds u s v w root.pre log)
    (hEntryOwner : EntryOwner8 accounts root.pre)
    (hEntryData : AspisContracts.EntryData cellBytes accounts root)
    (history : List (RecordedCheckpoint pool master))
    (hInv : CheckpointHistoryInv pool master masterBytes history root.pre) :
    CheckpointHistoryInv pool master masterBytes history root.post := by
  have hEp := hFaithful hSucc log ⟨r1, hSrc⟩
  obtain ⟨hPoolCpi, hNoVer⟩ := deposit_cpis_foreign builders pool token hPoolNeSys hPoolNeTok tokenId
    solana accounts data rent r0 r1 log hSrc
  have hFoldInv : CheckpointHistoryInv pool master masterBytes history (fold u s v w root.pre log) := by
    unfold depositTrace at hSrc
    obtain ⟨rLoad, hLoad, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
    cases rLoad with
    | Err err =>
      dsimp only at hSrc
      have ⟨he, _⟩ := trace_pure_ok_inv _ _ _ _ hSrc
      cases (Prod.mk.inj he).1
    | Ok inputs =>
      dsimp only at hSrc
      obtain ⟨ai, hAi, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
      obtain ⟨ai1, hAi1, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
      obtain ⟨isNative, hIsNative, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
      obtain ⟨rSel, hSel, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
      cases rSel with
      | Err err =>
        dsimp only at hSrc
        have ⟨he, _⟩ := trace_pure_ok_inv _ _ _ _ hSrc
        cases (Prod.mk.inj he).1
      | Ok selected =>
        rcases selected with ⟨mode, tokenStart, expectedAccounts⟩
        dsimp only at hSrc
        obtain ⟨rPlan, hPlan, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
        cases rPlan with
        | Err err =>
          dsimp only at hSrc
          have ⟨he, _⟩ := trace_pure_ok_inv _ _ _ _ hSrc
          cases (Prod.mk.inj he).1
        | Ok plan =>
          dsimp only at hSrc
          obtain ⟨⟨r3, rt1⟩, log1, hPrepT, hSrc⟩ := trace_bind_inv _ _ _ _ hSrc
          cases r3 with
          | Err err =>
            dsimp only at hSrc
            have ⟨he, _⟩ := trace_pure_ok_inv _ _ _ _ hSrc
            cases (Prod.mk.inj he).1
          | Ok prepared =>
            rcases prepared with ⟨wPageIdx, createdLen, updNative⟩
            dsimp only at hSrc
            obtain ⟨r4, hAdj, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
            cases r4 with
            | Err err =>
              dsimp only at hSrc
              have ⟨he, _⟩ := trace_pure_ok_inv _ _ _ _ hSrc
              cases (Prod.mk.inj he).1
            | Ok plan1 =>
              dsimp only at hSrc
              obtain ⟨⟨r5, rt2⟩, log2, hSettleT, hSrc⟩ := trace_bind_inv _ _ _ _ hSrc
              cases r5 with
              | Err err =>
                dsimp only at hSrc
                have ⟨he, _⟩ := trace_pure_ok_inv _ _ _ _ hSrc
                cases (Prod.mk.inj he).1
              | Ok u5 =>
                dsimp only at hSrc
                obtain ⟨r6, log3, hDW, hSrc⟩ := trace_bind_inv _ _ _ _ hSrc
                have ⟨hEnd, hLogEq⟩ := trace_pure_ok_inv _ _ _ _ hSrc
                have hR6Ok : r6 = .Ok () := (Prod.mk.inj hEnd).1
                subst hR6Ok; subst hLogEq
                unfold prepare_deposit_writable_page_v1Trace at hPrepT
                unfold settle_deposit_transfer_v1Trace at hSettleT
                obtain ⟨pre, hPrep, hPreEq⟩ := collect_inv _ Entry.pool [] _ _ _ hPrepT
                obtain ⟨post, _, hPostEq⟩ := collect_inv _ Entry.pool log1 _ _ _ hSettleT
                simp only [List.nil_append] at hPreEq
                have hMidLog : log2 = (pre ++ post).map Entry.pool := by
                  rw [hPostEq, hPreEq, List.map_append]
                unfold depositWrites at hDW
                obtain ⟨aiLane, hAiLane, hDW⟩ := trace_lift_inv _ _ _ _ hDW
                obtain ⟨⟨pageIdx, pageWrite, pageErr⟩, hMode, hDW⟩ := trace_lift_inv _ _ _ _ hDW
                obtain ⟨aiPage, hAiPage, hDW⟩ := trace_lift_inv _ _ _ _ hDW
                obtain ⟨rLen0, hLen0, hDW⟩ := trace_lift_inv _ _ _ _ hDW
                cases rLen0 with
                | Err err => dsimp only at hDW; have ⟨he, _⟩ := trace_pure_ok_inv _ _ _ _ hDW; cases he
                | Ok len0 =>
                  dsimp only at hDW
                  obtain ⟨rLen1, hLen1, hDW⟩ := trace_lift_inv _ _ _ _ hDW
                  cases rLen1 with
                  | Err err => dsimp only at hDW; have ⟨he, _⟩ := trace_pure_ok_inv _ _ _ _ hDW; cases he
                  | Ok len1 =>
                    dsimp only at hDW
                    obtain ⟨laneSlice0, hLS0, hDW⟩ := trace_lift_inv _ _ _ _ hDW
                    obtain ⟨laneLen, hLaneLen, hDW⟩ := trace_lift_inv _ _ _ _ hDW
                    obtain ⟨bFits0, hFits0, hDW⟩ := trace_lift_inv _ _ _ _ hDW
                    cases bFits0 with
                    | false =>
                      simp only [Bool.false_eq_true, ↓reduceIte] at hDW
                      obtain ⟨_, _, hDW⟩ := trace_lift_inv _ _ _ _ hDW
                      have ⟨he, _⟩ := trace_pure_ok_inv _ _ _ _ hDW; cases he
                    | true =>
                      simp only [↓reduceIte] at hDW
                      obtain ⟨bFits1, hFits1, hDW⟩ := trace_lift_inv _ _ _ _ hDW
                      cases bFits1 with
                      | false =>
                        simp only [Bool.false_eq_true, ↓reduceIte] at hDW
                        obtain ⟨_, _, hDW⟩ := trace_lift_inv _ _ _ _ hDW
                        have ⟨he, _⟩ := trace_pure_ok_inv _ _ _ _ hDW; cases he
                      | true =>
                        simp only [↓reduceIte] at hDW
                        obtain ⟨laneSlice, hLaneSlice, hDW⟩ := trace_lift_inv _ _ _ _ hDW
                        unfold AspisRefine.Pool.Combined30.write at hDW
                        obtain ⟨rLaneWr, hLaneWr, hDW⟩ := trace_emit_inv _ _ _ _ _ hDW
                        cases rLaneWr with
                        | Err err => dsimp only at hDW; have ⟨he, _⟩ := trace_pure_ok_inv _ _ _ _ hDW; cases he
                        | Ok uL =>
                          dsimp only at hDW
                          have hL768 : laneLen = 768#usize := Result.ok_injective (hLaneLen.symm.trans lane_bytes_const_768)
                          have hLSVal : laneSlice = Array.to_slice inputs.next_lane_image := (Result.ok_injective hLaneSlice).symm
                          have hLaneSub : laneLen.val - (0#usize).val = laneSlice.val.length := by
                            rw [hL768, hLSVal]; simp [Array.to_slice, Slice.val, Slice.from, Data.ListN.ListN.from_to_inverse]
                          cases hm : mode with
                          | FreshGenesis _ _ =>
                            rw [hm] at hMode; unfold pair_forest.deposit_page_write_v1 at hMode
                            obtain ⟨pref, hPref, hMode⟩ := bind_ok_inv _ _ _ hMode
                            rcases Prod.mk.inj (Result.ok_injective hMode) with ⟨hPI, hRest⟩
                            rcases Prod.mk.inj hRest with ⟨hPW, _⟩
                            rw [← hPW] at hDW hFits1
                            unfold rootWrites AspisRefine.Pool.Combined30.write at hDW
                            dsimp only at hDW
                            obtain ⟨sP, hSP, hDW⟩ := trace_lift_inv _ _ _ _ hDW
                            obtain ⟨pLen, hPLen, hDW⟩ := trace_lift_inv _ _ _ _ hDW
                            obtain ⟨hRP, hLogForm⟩ := trace_emit_end _ _ _ _ _ hDW
                            rw [hLogForm] at hBounds hPoolCpi hNoVer ⊢
                            have hSPeq : sP = Array.to_slice pref := (Result.ok_injective hSP).symm
                            have hRangePage : (0#usize).val ≤ pLen.val ∧ pLen.val - (0#usize).val = sP.val.length := by
                              unfold pair_forest.root_page_write_fits_v1 at hFits1
                              simp only [lift, bind_ok] at hFits1
                              obtain ⟨pLen', hPLen', hFits1⟩ := bind_ok_inv _ _ _ hFits1
                              have hPEq : pLen' = pLen := Result.ok_injective (hPLen'.symm.trans hPLen)
                              subst hPEq
                              have hrf := range_facts len1 0#usize pLen' (Array.to_slice pref) hFits1
                              rw [hSPeq]; exact ⟨hrf.1, hrf.2.1⟩
                            apply fold_preserves_checkpoint_history_no_192_write pool master masterBytes u s v w
                              ownerRow zeroAssign writeData writeFrame root.pre _ history hInv hBounds hPoolCpi hNoVer
                            intro a start stop bytes ans hMem
                            simp only [List.append_assoc, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hMem
                            rcases hMem with hOld | hL | hP
                            · rw [hMidLog] at hOld; obtain ⟨_, _, hbad⟩ := List.mem_map.mp hOld; cases hbad
                            · cases hL
                              exact ⟨rfl, hLaneWr, Nat.zero_le _, hLaneSub, Or.inl (by simp [hL768])⟩
                            · cases hP
                              refine ⟨rfl, hRP, hRangePage.1, hRangePage.2, Or.inr ⟨rfl, ?_⟩⟩
                              rw [hSPeq]
                              simpa [Array.to_slice, Slice.val, Slice.from, Data.ListN.ListN.from_to_inverse] using
                                prefix_two_byte2_80 _ _ _ pref hPref
                          | FreshRollover _ _ _ =>
                            rw [hm] at hMode; unfold pair_forest.deposit_page_write_v1 at hMode
                            obtain ⟨pref, hPref, hMode⟩ := bind_ok_inv _ _ _ hMode
                            rcases Prod.mk.inj (Result.ok_injective hMode) with ⟨hPI, hRest⟩
                            rcases Prod.mk.inj hRest with ⟨hPW, _⟩
                            rw [← hPW] at hDW hFits1
                            unfold rootWrites AspisRefine.Pool.Combined30.write at hDW
                            dsimp only at hDW
                            obtain ⟨sP, hSP, hDW⟩ := trace_lift_inv _ _ _ _ hDW
                            obtain ⟨pLen, hPLen, hDW⟩ := trace_lift_inv _ _ _ _ hDW
                            obtain ⟨hRP, hLogForm⟩ := trace_emit_end _ _ _ _ _ hDW
                            rw [hLogForm] at hBounds hPoolCpi hNoVer ⊢
                            have hSPeq : sP = Array.to_slice pref := (Result.ok_injective hSP).symm
                            have hRangePage : (0#usize).val ≤ pLen.val ∧ pLen.val - (0#usize).val = sP.val.length := by
                              unfold pair_forest.root_page_write_fits_v1 at hFits1
                              simp only [lift, bind_ok] at hFits1
                              obtain ⟨pLen', hPLen', hFits1⟩ := bind_ok_inv _ _ _ hFits1
                              have hPEq : pLen' = pLen := Result.ok_injective (hPLen'.symm.trans hPLen)
                              subst hPEq
                              have hrf := range_facts len1 0#usize pLen' (Array.to_slice pref) hFits1
                              rw [hSPeq]; exact ⟨hrf.1, hrf.2.1⟩
                            apply fold_preserves_checkpoint_history_no_192_write pool master masterBytes u s v w
                              ownerRow zeroAssign writeData writeFrame root.pre _ history hInv hBounds hPoolCpi hNoVer
                            intro a start stop bytes ans hMem
                            simp only [List.append_assoc, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hMem
                            rcases hMem with hOld | hL | hP
                            · rw [hMidLog] at hOld; obtain ⟨_, _, hbad⟩ := List.mem_map.mp hOld; cases hbad
                            · cases hL
                              exact ⟨rfl, hLaneWr, Nat.zero_le _, hLaneSub, Or.inl (by simp [hL768])⟩
                            · cases hP
                              refine ⟨rfl, hRP, hRangePage.1, hRangePage.2, Or.inr ⟨rfl, ?_⟩⟩
                              rw [hSPeq]
                              simpa [Array.to_slice, Slice.val, Slice.from, Data.ListN.ListN.from_to_inverse] using
                                prefix_one_byte2_80 _ _ _ _ pref hPref
                          | ExistingSamePage hdr =>
                            rw [hm] at hMode; unfold pair_forest.deposit_page_write_v1 at hMode
                            obtain ⟨rpa, hRpa, hMode⟩ := bind_ok_inv _ _ _ hMode
                            rcases Prod.mk.inj (Result.ok_injective hMode) with ⟨hPI, hRest⟩
                            rcases Prod.mk.inj hRest with ⟨hPW, _⟩
                            rw [← hPW] at hDW hFits1
                            rw [← hPI] at hAiPage
                            unfold rootWrites AspisRefine.Pool.Combined30.write at hDW
                            dsimp only at hDW
                            obtain ⟨sR, hSR, hDW⟩ := trace_lift_inv _ _ _ _ hDW
                            obtain ⟨rR, hRR, hDW⟩ := trace_emit_inv _ _ _ _ _ hDW
                            cases rR with
                            | Err err => dsimp only at hDW; have ⟨he, _⟩ := trace_pure_ok_inv _ _ _ _ hDW; cases he
                            | Ok uR =>
                              dsimp only at hDW
                              obtain ⟨sF, hSF, hDW⟩ := trace_lift_inv _ _ _ _ hDW
                              obtain ⟨hRF, hLogForm⟩ := trace_emit_end _ _ _ _ _ hDW
                              rw [hLogForm] at hBounds hPoolCpi hNoVer ⊢
                              have hFitsAppend := hFits1
                              unfold pair_forest.root_page_write_fits_v1 at hFitsAppend
                              simp only [lift, bind_ok] at hFitsAppend
                              obtain ⟨bR, hbR, hFitsAppend⟩ := bind_ok_inv _ _ _ hFitsAppend
                              cases bR with
                              | false => simp at hFitsAppend
                              | true =>
                                simp only [↓reduceIte] at hFitsAppend
                                have hSReq : sR = Array.to_slice rpa.root_bytes := (Result.ok_injective hSR).symm
                                have hSFeq : sF = Array.to_slice rpa.filled_bytes := (Result.ok_injective hSF).symm
                                have hRangeR : rpa.root_start.val ≤ rpa.root_end.val ∧
                                    rpa.root_end.val - rpa.root_start.val = sR.val.length := by
                                  have hrf := range_facts len1 rpa.root_start rpa.root_end (Array.to_slice rpa.root_bytes) hbR
                                  rw [hSReq]; exact ⟨hrf.1, hrf.2.1⟩
                                have hRangeF : rpa.filled_start.val ≤ rpa.filled_end.val ∧
                                    rpa.filled_end.val - rpa.filled_start.val = sF.val.length := by
                                  have hrf := range_facts len1 rpa.filled_start rpa.filled_end (Array.to_slice rpa.filled_bytes) hFitsAppend
                                  rw [hSFeq]; exact ⟨hrf.1, hrf.2.1⟩
                                -- Extract that `aiPage` is `ai1` (validated 8256-byte Pool-owned page at `root.pre`)
                                have hPaIdx : wPageIdx = pair_forest.FOREST_DEPOSIT_CURRENT_PAGE_ACCOUNT_INDEX := by
                                  rw [hm] at hPrep
                                  have hPrepIdx := prepared_deposit_page_index (logged solana) pool accounts ai ai1
                                    (.ExistingSamePage hdr) isNative tokenStart rent (r0, []) (rt1, pre)
                                    wPageIdx createdLen updNative hPrep
                                  simpa [selected_deposit_page] using hPrepIdx
                                have hAiPageEq : aiPage = ai1 := by
                                  rw [hPaIdx] at hAiPage
                                  exact Result.ok_injective (hAiPage.symm.trans hAi1)
                                have hPaPre : (root.pre aiPage.key).copied_owner = pool ∧
                                    (root.pre aiPage.key).copied_data.deref.val.length = 8256 := by
                                  rw [hAiPageEq]
                                  rw [hm] at hSel
                                  unfold pair_forest.select_deposit_page_mode_v1 at hSel
                                  trace_steps hSel
                                  all_goals
                                    have hS := core.result.Result.Ok.inj (Result.ok_injective hSel)
                                    cases hS
                                    have hValP : pair_forest.validate_lane_current_page pool ai ai1 inputs.lane true none = .ok (.Ok hdr) := by assumption
                                    exact validate_lane_current_page_owner_and_len eqRow cellBytes carried root.pre pool ai ai1
                                      inputs.lane true none
                                      (hEntryOwner pair_forest.FOREST_DEPOSIT_CURRENT_PAGE_ACCOUNT_INDEX ai1 hAi1)
                                      (hEntryData pair_forest.FOREST_DEPOSIT_CURRENT_PAGE_ACCOUNT_INDEX ai1 hAi1)
                                      hdr hValP
                                -- Step through `log2`, `laneWrite`, `rootWrite`, `filledWrite`
                                simp only [List.append_assoc] at hBounds ⊢
                                rw [fold_append]
                                rw [writeLogInBounds_append] at hBounds
                                obtain ⟨hBPre, hBSuf⟩ := hBounds
                                have hMidF : ∀ c ∈ pre ++ post, (instruction c).program_id ≠ pool := by
                                  intro c hc
                                  exact hPoolCpi c (by simp only [List.append_assoc, List.mem_append, hMidLog]; exact Or.inl (List.mem_map.mpr ⟨c, hc, rfl⟩))
                                have hInvMid : CheckpointHistoryInv pool master masterBytes history (fold u s v w root.pre log2) := by
                                  rw [hMidLog]
                                  exact foreign_pool_calls_preserve_checkpoint_history pool master masterBytes u s v w
                                    ownerRow zeroAssign writeFrame root.pre (pre ++ post) history hMidF hInv
                                have hPaMidLen : (fold u s v w root.pre log2 aiPage.key).copied_data.deref.val.length = 8256 := by
                                  rw [hMidLog]
                                  have hPres := (fold_preserves_unwritten_pool_key pool u s v w ownerRow zeroAssign writeFrame root.pre
                                    ((pre ++ post).map Entry.pool) aiPage.key (by intro e he; obtain ⟨c, hc, rfl⟩ := List.mem_map.mp he; exact hMidF c hc)).1 hPaPre.1
                                  rw [hPres.2]; exact hPaPre.2
                                let st0 := fold u s v w root.pre log2
                                let st1 := w aiLane 0#usize laneLen laneSlice st0
                                let st2 := w aiPage rpa.root_start rpa.root_end sR st1
                                have hPaMidLen0 : (st0 aiPage.key).copied_data.deref.val.length = 8256 := hPaMidLen
                                have hBL : laneLen.val ≤ (st0 aiLane.key).copied_data.deref.val.length := hBSuf.1
                                have hBR : rpa.root_end.val ≤ (st1 aiPage.key).copied_data.deref.val.length := hBSuf.2.1
                                have hBF : rpa.filled_end.val ≤ (st2 aiPage.key).copied_data.deref.val.length := hBSuf.2.2.1
                                have hInvL : CheckpointHistoryInv pool master masterBytes history st1 :=
                                  write_step_preserves_checkpoint_history pool master masterBytes w writeData
                                    aiLane 0#usize laneLen laneSlice st0 history hInvMid
                                    (Nat.zero_le _) hLaneSub hBL hLaneWr (Or.inl (by simp [hL768]))
                                have hPaLenAfterL : (st1 aiPage.key).copied_data.deref.val.length = 8256 := by
                                  have hwd := writeData aiLane 0#usize laneLen laneSlice st0 (Nat.zero_le _) hLaneSub hBL hLaneWr
                                  by_cases hEqKey : aiPage.key = aiLane.key
                                  · show (w aiLane 0#usize laneLen laneSlice st0 aiPage.key).copied_data.deref.val.length = 8256
                                    have h0 : (0#usize).val = 0 := rfl
                                    rw [hEqKey, hwd.2.2.1, List.length_append, List.length_append, List.length_take, List.length_drop]
                                    rw [hEqKey] at hPaMidLen0
                                    omega
                                  · show (w aiLane 0#usize laneLen laneSlice st0 aiPage.key).copied_data.deref.val.length = 8256
                                    rw [hwd.2.2.2 _ hEqKey]; exact hPaMidLen0
                                have hInvR : CheckpointHistoryInv pool master masterBytes history st2 :=
                                  write_step_preserves_checkpoint_history pool master masterBytes w writeData
                                    aiPage rpa.root_start rpa.root_end sR st1 history hInvL
                                    hRangeR.1 hRangeR.2 hBR hRR (Or.inr (Or.inr (by omega)))
                                have hPaLenAfterR : (st2 aiPage.key).copied_data.deref.val.length = 8256 := by
                                  have hwd := writeData aiPage rpa.root_start rpa.root_end sR st1 hRangeR.1 hRangeR.2 hBR hRR
                                  show (w aiPage rpa.root_start rpa.root_end sR st1 aiPage.key).copied_data.deref.val.length = 8256
                                  rw [hwd.2.2.1, List.length_append, List.length_append, List.length_take, List.length_drop]
                                  omega
                                exact write_step_preserves_checkpoint_history pool master masterBytes w writeData
                                  aiPage rpa.filled_start rpa.filled_end sF st2 history hInvR
                                  hRangeF.1 hRangeF.2 hBF hRF (Or.inr (Or.inr (by omega)))
  intro k ck hDec
  exact hFoldInv k ck (checkpointAccountDecodes_of_data_owner_eq (hEp k).1 (hEp k).2 hDec)

/-- **Handler 3 (`AS8C` `checkpoint`)**:
- When `ma.key = master`, creates a new `ASC8` checkpoint for `master` carrying the exact
  `RecordedCheckpoint` witness (`preState = root.pre`, 8 live Pool `ASL8` lanes, and
  `pool_v1_pair_forest_global_root_v1 = .ok rec.globalRoot`) and appends `[rec]` to `history`.
- When `ma.key ≠ master`, writes an `ASC8` checkpoint whose `master ≠ masterBytes` (by adopted
  `SdkTypeModels.poolPubkeyBytes`) and preserves `history` unchanged.
- In both cases, all CPIs are foreign System CPIs (`checkpoint_cpis_foreign`) and the master
  write is `0..384` (`384 > 192`). -/
theorem checkpoint_step_checkpoint_history
    (pool system master : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (hMasterBytes : solana_pubkey.Pubkey.to_bytes master = .ok masterBytes)
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes)
    (boxFromVec : BoxArrayFromVec8 aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1)
    (cellBytes : PoolCellBytes)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (builders : SystemBuilders12)
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (ownerRow : PoolCpiOwnerWriteRow pool u s v)
    (zeroAssign : ForeignZeroAssignCpi pool u s v)
    (writeData : AspisContracts.AccountWriteBoundary.poolWriteData w)
    (writeFrame : AspisContracts.AccountWriteBoundary.poolFrame12 w)
    (root : Execution21) (hSucc : root.RootSuccess)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (rent : solana_rent.Rent) (r0 r1 : Unit) (log : List (Entry Unit))
    (hSrc : checkpointTrace solana pool accounts data rent r0 [] = .ok ((.Ok (), r1), log))
    (hFaithful : DataOwnerFaithfulLogs
      (fun l => ∃ st, checkpointTrace solana pool accounts data rent r0 [] = .ok ((.Ok (), st), l))
      u s v w root)
    (hBounds : WriteLogInBounds u s v w root.pre log)
    (hEntryOwner : EntryOwner8 accounts root.pre)
    (hEntryData : AspisContracts.EntryData cellBytes accounts root)
    (history : List (RecordedCheckpoint pool master))
    (hInv : CheckpointHistoryInv pool master masterBytes history root.pre) :
    ∃ (extra : List (RecordedCheckpoint pool master)),
      (∀ r ∈ extra, r.preState = root.pre) ∧
      CheckpointHistoryInv pool master masterBytes (extra ++ history) root.post := by
  have hEp := hFaithful hSucc log ⟨r1, hSrc⟩
  obtain ⟨hPoolCpi, hNoVer⟩ := checkpoint_cpis_foreign builders pool hPoolNeSys
    solana accounts data rent r0 r1 log hSrc
  have hFoldRes : ∃ (extra : List (RecordedCheckpoint pool master)),
      (∀ r ∈ extra, r.preState = root.pre) ∧
      CheckpointHistoryInv pool master masterBytes (extra ++ history) (fold u s v w root.pre log) := by
    unfold checkpointTrace at hSrc
    obtain ⟨rDec, _, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
    obtain ⟨cf0, _, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
    cases cf0 with
    | Break res =>
      dsimp only at hSrc
      obtain ⟨rE, hrE, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
      have ⟨he, _⟩ := trace_pure_ok_inv _ _ _ _ hSrc
      have hOk : rE = .Ok () := (Prod.mk.inj he).1
      subst hOk; exact False.elim (from_residual_not_ok _ res () hrE)
    | Continue _ =>
      dsimp only at hSrc
      obtain ⟨r1c, _, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
      obtain ⟨cf1, _, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
      cases cf1 with
      | Break res =>
        dsimp only at hSrc
        obtain ⟨rE, hrE, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
        have ⟨he, _⟩ := trace_pure_ok_inv _ _ _ _ hSrc
        have hOk : rE = .Ok () := (Prod.mk.inj he).1
        subst hOk; exact False.elim (from_residual_not_ok _ res () hrE)
      | Continue _ =>
        dsimp only at hSrc
        obtain ⟨r2c, _, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
        obtain ⟨cf2, _, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
        cases cf2 with
        | Break res =>
          dsimp only at hSrc
          obtain ⟨rE, hrE, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
          have ⟨he, _⟩ := trace_pure_ok_inv _ _ _ _ hSrc
          have hOk : rE = .Ok () := (Prod.mk.inj he).1
          subst hOk; exact False.elim (from_residual_not_ok _ res () hrE)
        | Continue _ =>
          dsimp only at hSrc
          obtain ⟨aiMa, hAiMa, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
          obtain ⟨iEnd, hIEnd, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
          obtain ⟨lanes, hLanes, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
          obtain ⟨aiCa, hAiCa, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
          obtain ⟨aiPayer, _, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
          obtain ⟨aiSys, _, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
          obtain ⟨r3c, _, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
          obtain ⟨cf3, _, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
          cases cf3 with
          | Break res =>
            dsimp only at hSrc
            obtain ⟨rE, hrE, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
            have ⟨he, _⟩ := trace_pure_ok_inv _ _ _ _ hSrc
            have hOk : rE = .Ok () := (Prod.mk.inj he).1
            subst hOk; exact False.elim (from_residual_not_ok _ res () hrE)
          | Continue _ =>
            dsimp only at hSrc
            obtain ⟨r4c, hR4c, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
            obtain ⟨cf4, hcf4, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
            cases cf4 with
            | Break res =>
              dsimp only at hSrc
              obtain ⟨rE, hrE, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
              have ⟨he, _⟩ := trace_pure_ok_inv _ _ _ _ hSrc
              have hOk : rE = .Ok () := (Prod.mk.inj he).1
              subst hOk; exact False.elim (from_residual_not_ok _ res () hrE)
            | Continue plan =>
              dsimp only at hSrc
              have hPlan : pair_forest.plan_pair_forest_checkpoint_accounts_v1 pool aiMa lanes aiCa = .ok (.Ok plan) := by
                rw [← try_branch_continue_inv r4c plan hcf4]; exact hR4c
              obtain ⟨r5c, _, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
              obtain ⟨cf5, _, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
              cases cf5 with
              | Break res =>
                dsimp only at hSrc
                obtain ⟨rE, hrE, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
                have ⟨he, _⟩ := trace_pure_ok_inv _ _ _ _ hSrc
                have hOk : rE = .Ok () := (Prod.mk.inj he).1
                subst hOk; exact False.elim (from_residual_not_ok _ res () hrE)
              | Continue prep =>
                dsimp only at hSrc
                obtain ⟨⟨r6c, rt1⟩, log1, hCreateT, hSrc⟩ := trace_bind_inv _ _ _ _ hSrc
                cases r6c with
                | Err err =>
                  dsimp only at hSrc
                  have ⟨he, _⟩ := trace_pure_ok_inv _ _ _ _ hSrc
                  cases (Prod.mk.inj he).1
                | Ok created =>
                  dsimp only at hSrc
                  obtain ⟨r7c, _, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
                  cases r7c with
                  | Err err =>
                    dsimp only at hSrc
                    have ⟨he, _⟩ := trace_pure_ok_inv _ _ _ _ hSrc
                    cases (Prod.mk.inj he).1
                  | Ok ckLen =>
                    dsimp only at hSrc
                    obtain ⟨r8c, log2, hCW, hSrc⟩ := trace_bind_inv _ _ _ _ hSrc
                    have ⟨hEnd, hLogEq⟩ := trace_pure_ok_inv _ _ _ _ hSrc
                    have hR8Ok : r8c = .Ok () := (Prod.mk.inj hEnd).1
                    subst hR8Ok; subst hLogEq
                    unfold create_checkpoint_account_if_needed_v1Trace at hCreateT
                    obtain ⟨pre, _, hPreEq⟩ := collect_inv _ Entry.pool [] _ _ _ hCreateT
                    simp only [List.nil_append] at hPreEq
                    -- Connect `lanes[i]` back to `accounts[1 + i]` for `EntryOwner8` / `EntryData`
                    have hLaneIdxMap : ∀ (i : Fin 8) (a : solana_account_info.AccountInfo),
                        Slice.index_usize lanes (UScalar.ofNatCore i.val (by have := i.isLt; scalar_tac)) = .ok a →
                        ∃ j : Usize, Slice.index_usize accounts j = .ok a := by
                      intro i a hIdx
                      have h1Eq : pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX = 1#usize := by
                        unfold pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX; rfl
                      have h8Eq : aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_COUNT = 8#usize := by
                        unfold aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_COUNT; rfl
                      have hEnd9 : iEnd = 9#usize := by
                        have hI := Result.ok_injective hIEnd
                        subst hI
                        rw [h1Eq, h8Eq]
                        apply UScalar.val_eq_imp
                        rw [Usize.wrapping_add_val_eq, Nat.mod_eq_of_lt (by
                          have hSz : 9 < UScalar.size .Usize := by
                            cases System.Platform.numBits_eq <;> simp [Usize.size, Usize.numBits, *]
                          have : (1#usize).val = 1 := rfl
                          have : (8#usize).val = 8 := rfl
                          omega)]
                        rfl
                      have hLanesRange := hLanes
                      rw [h1Eq, hEnd9] at hLanesRange
                      simp only [core.slice.index.Slice.index,
                        core.slice.index.SliceIndexRangeUsizeSlice.index] at hLanesRange
                      by_cases hOkR : (1#usize : Usize) ≤ 9#usize ∧ (9#usize).val ≤ accounts.val.length
                      · have h1le9 : (1#usize : Usize) ≤ 9#usize := hOkR.1
                        have h9le : (9#usize).val ≤ accounts.val.length := hOkR.2
                        have hEqS : Slice.from (List.slice (1#usize).val (9#usize).val accounts.val) (by
                          have := accounts.property; simp [List.slice]; omega) = lanes := by
                          rw [if_pos ⟨h1le9, by simpa [Slice.len] using h9le⟩] at hLanesRange
                          exact Result.ok_injective hLanesRange
                        have hiLt : i.val < 8 := i.isLt
                        let j : Usize := UScalar.ofNatCore (1 + i.val) (by have := i.isLt; scalar_tac)
                        refine ⟨j, ?_⟩
                        rw [← hEqS] at hIdx
                        simp only [Slice.index_usize, Slice.getElem?_Usize_eq] at hIdx ⊢
                        simpa [Slice.from, Slice.val, Data.ListN.ListN.from_to_inverse, List.slice,
                          List.getElem?_take, hiLt, List.getElem?_drop, j, UScalar.ofNatCore_val_eq,
                          Nat.add_comm] using hIdx
                      · rw [if_neg (by simpa [Slice.len] using hOkR)] at hLanesRange
                        exact False.elim (fail_not_ok hLanesRange)
                    have hLanesOwn : ∀ (i : Fin 8) (a : solana_account_info.AccountInfo),
                        Slice.index_usize lanes (UScalar.ofNatCore i.val (by have := i.isLt; scalar_tac)) = .ok a →
                        a.owner = (root.pre a.key).copied_owner := by
                      intro i a hIdx
                      obtain ⟨j, hj⟩ := hLaneIdxMap i a hIdx
                      exact hEntryOwner j a hj
                    have hLanesData : ∀ (i : Fin 8) (a : solana_account_info.AccountInfo),
                        Slice.index_usize lanes (UScalar.ofNatCore i.val (by have := i.isLt; scalar_tac)) = .ok a →
                        cellBytes a.data = (root.pre a.key).copied_data.deref := by
                      intro i a hIdx
                      obtain ⟨j, hj⟩ := hLaneIdxMap i a hIdx
                      exact hEntryData j a hj
                    obtain ⟨ck, rec, hToB, hRecPre, hRecRoot, hRecSeq, hDecImg⟩ :=
                      checkpoint_plan_extract eqRow boxFromVec cellBytes carried root.pre pool aiMa aiCa lanes
                        hLanesOwn hLanesData plan hPlan
                    -- Peel `checkpointWrites aiCa aiMa ckLen plan.checkpoint_image plan.next_master_image`
                    unfold checkpointWrites at hCW
                    obtain ⟨rMLen, _, hCW⟩ := trace_lift_inv _ _ _ _ hCW
                    obtain ⟨cfM, _, hCW⟩ := trace_lift_inv _ _ _ _ hCW
                    cases cfM with
                    | Break res =>
                      dsimp only at hCW
                      obtain ⟨rE, hrE, heq⟩ := bind_ok_inv _ _ _ hCW
                      have hOkE : rE = .Ok () := (Prod.mk.inj (Result.ok_injective heq)).1
                      subst hOkE
                      exact False.elim (from_residual_not_ok _ res () hrE)
                    | Continue mLen =>
                      dsimp only at hCW
                      obtain ⟨sCk0, _, hCW⟩ := trace_lift_inv _ _ _ _ hCW
                      obtain ⟨bCk, hBCk, hCW⟩ := trace_lift_inv _ _ _ _ hCW
                      cases bCk with
                      | false =>
                        simp only [Bool.false_eq_true, ↓reduceIte] at hCW
                        obtain ⟨_, _, hCW⟩ := trace_lift_inv _ _ _ _ hCW
                        have ⟨he, _⟩ := trace_pure_ok_inv _ _ _ _ hCW; cases he
                      | true =>
                        simp only [↓reduceIte] at hCW
                        obtain ⟨sMs0, _, hCW⟩ := trace_lift_inv _ _ _ _ hCW
                        obtain ⟨bMs, hBMs, hCW⟩ := trace_lift_inv _ _ _ _ hCW
                        cases bMs with
                        | false =>
                          simp only [Bool.false_eq_true, ↓reduceIte] at hCW
                          obtain ⟨_, _, hCW⟩ := trace_lift_inv _ _ _ _ hCW
                          have ⟨he, _⟩ := trace_pure_ok_inv _ _ _ _ hCW; cases he
                        | true =>
                          simp only [↓reduceIte] at hCW
                          obtain ⟨sCk, hSCk, hCW⟩ := trace_lift_inv _ _ _ _ hCW
                          unfold AspisRefine.Pool.Combined30.write at hCW
                          obtain ⟨rCkWr, hCkWr, hCW⟩ := trace_emit_inv _ _ _ _ _ hCW
                          cases rCkWr with
                          | Err err => dsimp only at hCW; have ⟨he, _⟩ := trace_pure_ok_inv _ _ _ _ hCW; cases he
                          | Ok uCk =>
                            dsimp only at hCW
                            obtain ⟨sMs, hSMs, hCW⟩ := trace_lift_inv _ _ _ _ hCW
                            obtain ⟨hMsWr, hLogForm⟩ := trace_emit_end _ _ _ _ _ hCW
                            rw [hLogForm] at hBounds hPoolCpi hNoVer ⊢
                            have hSCkEq : sCk = Array.to_slice plan.checkpoint_image := (Result.ok_injective hSCk).symm
                            have hSMsEq : sMs = Array.to_slice plan.next_master_image := (Result.ok_injective hSMs).symm
                            have hCkSub : (aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES).val -
                                (0#usize).val = sCk.val.length := by
                              rw [hSCkEq]
                              simp [aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES,
                                Array.to_slice, Slice.val, Slice.from, Data.ListN.ListN.from_to_inverse]
                            have hMsSub : (aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES).val -
                                (0#usize).val = sMs.val.length := by
                              rw [hSMsEq]
                              simp [aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES,
                                Array.to_slice, Slice.val, Slice.from, Data.ListN.ListN.from_to_inverse]
                            -- Step 1: foreign CPIs (`log1 = pre.map Entry.pool`) preserve `CheckpointHistoryInv`
                            simp only [List.append_assoc] at hBounds ⊢
                            rw [fold_append]
                            rw [writeLogInBounds_append] at hBounds
                            obtain ⟨hBPre, hBSuf⟩ := hBounds
                            have hPreF : ∀ c ∈ pre, (instruction c).program_id ≠ pool := by
                              intro c hc
                              exact hPoolCpi c (by simp only [List.append_assoc, List.mem_append, hPreEq]; exact Or.inl (List.mem_map.mpr ⟨c, hc, rfl⟩))
                            have hInvMid : CheckpointHistoryInv pool master masterBytes history (fold u s v w root.pre log1) := by
                              rw [hPreEq]
                              exact foreign_pool_calls_preserve_checkpoint_history pool master masterBytes u s v w
                                ownerRow zeroAssign writeFrame root.pre pre history hPreF hInv
                            let st0 := fold u s v w root.pre log1
                            let st1 := w aiCa 0#usize
                              aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES sCk st0
                            have hBCkInB : (aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES).val ≤
                                (st0 aiCa.key).copied_data.deref.val.length := hBSuf.1
                            have hBMsInB : (aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES).val ≤
                                (st1 aiMa.key).copied_data.deref.val.length := hBSuf.2.1
                            -- Step 2: checkpoint write `aiCa` (0..192, `plan.checkpoint_image`)
                            have hWdCk := writeData aiCa 0#usize
                              aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES
                              sCk st0 (Nat.zero_le _) hCkSub hBCkInB hCkWr
                            -- Case split on whether this checkpoint targets `master` or another pool!
                            have hSCkLen192 : sCk.val.length = 192 := by
                              rw [hSCkEq]; simp [Array.to_slice, Slice.val, Slice.from, Data.ListN.ListN.from_to_inverse]
                            by_cases hMasterEq : aiMa.key = master
                            · subst hMasterEq
                              have hInvAfterCk : CheckpointHistoryInv pool aiMa.key masterBytes (rec :: history) st1 := by
                                intro k ck' hDec'
                                by_cases hk : k = aiCa.key
                                · subst hk
                                  have hLen192 := decode_checkpoint_len_192 _ ck' hDec'.2.1
                                  have hExact := write_zero_exact_slice_of_len w writeData aiCa
                                    aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES
                                    sCk st0 (by simpa using hCkSub) hBCkInB hCkWr (hLen192.trans hSCkLen192.symm)
                                  have hDecEq := hDec'.2.1
                                  change aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_checkpoint_v1
                                    (w aiCa 0#usize aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES
                                      sCk st0 aiCa.key).copied_data.deref = .ok (.Ok ck') at hDecEq
                                  rw [hExact, hSCkEq] at hDecEq
                                  have hCkEq : ck' = ck := core.result.Result.Ok.inj (Result.ok_injective (hDecEq.symm.trans hDecImg))
                                  subst hCkEq
                                  exact ⟨rec, List.mem_cons_self, hRecRoot, hRecSeq⟩
                                · have hSame : st1 k = fold u s v w root.pre log1 k := hWdCk.2.2.2 k hk
                                  obtain ⟨r', hr'Mem, hr'Root, hr'Seq⟩ := hInvMid k ck'
                                    ⟨by rw [← hSame]; exact hDec'.1, by rw [← hSame]; exact hDec'.2.1, hDec'.2.2⟩
                                  exact ⟨r', List.mem_cons_of_mem rec hr'Mem, hr'Root, hr'Seq⟩
                              -- Step 3: master write `aiMa` (0..384, `384 > 192`) preserves `rec :: history`!
                              refine ⟨[rec], fun r hr => by
                                simp only [List.mem_singleton] at hr; rw [hr]; exact hRecPre, ?_⟩
                              have hAfterMs := write_step_preserves_checkpoint_history pool aiMa.key masterBytes w writeData
                                aiMa 0#usize
                                aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES
                                sMs st1 (rec :: history) hInvAfterCk
                                (Nat.zero_le _) hMsSub hBMsInB hMsWr
                                (Or.inl (by simp [aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES]))
                              exact hAfterMs
                            · -- Different pool (`aiMa.key ≠ master`): `ck.master ≠ masterBytes`!
                              have hCkMasterNe : ck.master ≠ masterBytes := by
                                intro hEqB
                                have hNew1 := bytesRow.1 aiMa.key ck.master hToB
                                have hNew2 := bytesRow.1 master masterBytes hMasterBytes
                                rw [hEqB] at hNew1
                                exact hMasterEq (Result.ok_injective (hNew1.symm.trans hNew2))
                              have hInvAfterCk : CheckpointHistoryInv pool master masterBytes history st1 := by
                                intro k ck' hDec'
                                by_cases hk : k = aiCa.key
                                · subst hk
                                  have hLen192 := decode_checkpoint_len_192 _ ck' hDec'.2.1
                                  have hExact := write_zero_exact_slice_of_len w writeData aiCa
                                    aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES
                                    sCk st0 (by simpa using hCkSub) hBCkInB hCkWr (hLen192.trans hSCkLen192.symm)
                                  have hDecEq := hDec'.2.1
                                  change aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_checkpoint_v1
                                    (w aiCa 0#usize aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES
                                      sCk st0 aiCa.key).copied_data.deref = .ok (.Ok ck') at hDecEq
                                  rw [hExact, hSCkEq] at hDecEq
                                  have hCkEq : ck' = ck := core.result.Result.Ok.inj (Result.ok_injective (hDecEq.symm.trans hDecImg))
                                  subst hCkEq
                                  exact False.elim (hCkMasterNe hDec'.2.2)
                                · have hSame : st1 k = fold u s v w root.pre log1 k := hWdCk.2.2.2 k hk
                                  exact hInvMid k ck'
                                    ⟨by rw [← hSame]; exact hDec'.1, by rw [← hSame]; exact hDec'.2.1, hDec'.2.2⟩
                              refine ⟨[], fun _ h => False.elim (List.not_mem_nil h), ?_⟩
                              exact write_step_preserves_checkpoint_history pool master masterBytes w writeData
                                aiMa 0#usize
                                aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES
                                sMs st1 history hInvAfterCk
                                (Nat.zero_le _) hMsSub hBMsInB hMsWr
                                (Or.inl (by simp [aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES]))
  obtain ⟨extra, hExtraPre, hFoldInv⟩ := hFoldRes
  refine ⟨extra, hExtraPre, fun k ck hDec => ?_⟩
  exact hFoldInv k ck (checkpointAccountDecodes_of_data_owner_eq (hEp k).1 (hEp k).2 hDec)

/-! ### Helper: Foreign CPIs in `ASQ8` (`prepare`, `verify`, `settle`, `fee`) -/

private theorem foreign_settle_spl {R : Type}
    (pool token : solana_pubkey.Pubkey)
    (hPoolNeTok : pool ≠ token)
    (inst : processor.PoolCpiRuntimeV1 R)
    (accounts : Slice solana_account_info.AccountInfo) (maSettle : solana_account_info.AccountInfo)
    (start : Usize) (sp : vault.LegacyWithdrawalTransferPlanV1)
    (hTokEq : sp.instruction.program_id = token)
    (r s : R) (post : List (CallRecord R))
    (hSettle : pair_forest.settle_terminal_withdrawal_v1 (logged inst) (r, []) accounts maSettle start (some (.Spl sp)) =
      .ok (.Ok (), (s, post))) :
    ∀ c ∈ post, (instruction c).program_id ≠ pool := by
  unfold pair_forest.settle_terminal_withdrawal_v1 at hSettle
  obtain ⟨_, _, hSettle⟩ := bind_ok_inv _ _ _ hSettle
  obtain ⟨_, _, hSettle⟩ := bind_ok_inv _ _ _ hSettle
  obtain ⟨⟨r0, _⟩, _, hSettle⟩ := bind_ok_inv _ _ _ hSettle
  cases r0 with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective hSettle)).1
  | Ok infos =>
    obtain ⟨_, _, hSettle⟩ := bind_ok_inv _ _ _ hSettle
    obtain ⟨_, _, hSettle⟩ := bind_ok_inv _ _ _ hSettle
    obtain ⟨_, _, hSettle⟩ := bind_ok_inv _ _ _ hSettle
    obtain ⟨_, _, hSettle⟩ := bind_ok_inv _ _ _ hSettle
    obtain ⟨_, _, hSettle⟩ := bind_ok_inv _ _ _ hSettle
    obtain ⟨⟨r1, ⟨s1, l1⟩⟩, hInv, hSettle⟩ := bind_ok_inv _ _ _ hSettle
    simp only [logged] at hInv
    obtain ⟨⟨r1', s1'⟩, _, hInvEq⟩ := bind_ok_inv _ _ _ hInv
    have hInvP := Prod.mk.inj (Result.ok_injective hInvEq)
    have hL1Eq : l1 = [CallRecord.invoke_signed_copy_two_v1 r s1' sp.instruction _ _ 0#usize 2#usize r1'] :=
      (Prod.mk.inj hInvP.2).2.symm
    obtain ⟨cf1, _, hSettle⟩ := bind_ok_inv _ _ _ hSettle
    cases cf1 with
    | Break _ =>
      dsimp only at hSettle
      obtain ⟨_, _, hSettle⟩ := bind_ok_inv _ _ _ hSettle
      have hP := Prod.mk.inj (Result.ok_injective hSettle)
      have hPostEq : post = l1 := (Prod.mk.inj hP.2).2.symm
      rw [hPostEq, hL1Eq]
      intro c hc; simp only [List.mem_singleton] at hc; subst hc
      simp only [instruction]; rw [hTokEq]; exact hPoolNeTok.symm
    | Continue _ =>
      dsimp only at hSettle
      obtain ⟨_, _, hSettle⟩ := bind_ok_inv _ _ _ hSettle
      have hP := Prod.mk.inj (Result.ok_injective hSettle)
      have hPostEq : post = l1 := (Prod.mk.inj hP.2).2.symm
      rw [hPostEq, hL1Eq]
      intro c hc; simp only [List.mem_singleton] at hc; subst hc
      simp only [instruction]; rw [hTokEq]; exact hPoolNeTok.symm

private theorem foreign_settle_withdrawal {R : Type}
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (pool token : solana_pubkey.Pubkey)
    (hPoolNeTok : pool ≠ token) (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (inst : processor.PoolCpiRuntimeV1 R)
    (accounts : Slice solana_account_info.AccountInfo) (maPlan maSettle : solana_account_info.AccountInfo)
    (master : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1)
    (req : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
    (start : Usize) (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (isNative : Bool) (rent : solana_rent.Rent)
    (plan : Option pair_forest.TerminalWithdrawalPlanV1)
    (hPlan : pair_forest.plan_terminal_withdrawal_v1 pool accounts maPlan master req start hints isNative rent = .ok (.Ok plan))
    (r s : R) (post : List (CallRecord R))
    (hSettle : pair_forest.settle_terminal_withdrawal_v1 (logged inst) (r, []) accounts maSettle start plan =
      .ok (.Ok (), (s, post))) :
    ∀ c ∈ post, (instruction c).program_id ≠ pool := by
  cases plan with
  | none =>
    unfold pair_forest.settle_terminal_withdrawal_v1 at hSettle
    have hP := Prod.mk.inj (Result.ok_injective hSettle)
    have hEmpty : post = [] := (Prod.mk.inj hP.2).2.symm
    subst hEmpty; intro _ h; cases h
  | some tw =>
    cases tw with
    | Native np =>
      unfold pair_forest.settle_terminal_withdrawal_v1 at hSettle
      obtain ⟨_, _, hSettle⟩ := bind_ok_inv _ _ _ hSettle
      obtain ⟨_, _, hSettle⟩ := bind_ok_inv _ _ _ hSettle
      obtain ⟨_, _, hSettle⟩ := bind_ok_inv _ _ _ hSettle
      obtain ⟨_, _, hSettle⟩ := bind_ok_inv _ _ _ hSettle
      have hP := Prod.mk.inj (Result.ok_injective hSettle)
      have hEmpty : post = [] := (Prod.mk.inj hP.2).2.symm
      subst hEmpty; intro _ h; cases h
    | Spl sp =>
      have hNotNative : isNative = false := by
        cases isNative with
        | false => rfl
        | true =>
          unfold pair_forest.plan_terminal_withdrawal_v1 at hPlan
          cases hp : req.public with
          | PrivateTransfer _ => rw [hp] at hPlan; simp at hPlan
          | Withdrawal _ =>
            rw [hp] at hPlan; simp only [↓reduceIte] at hPlan
            obtain ⟨_, _, hPlan⟩ := bind_ok_inv _ _ _ hPlan
            obtain ⟨_, _, hPlan⟩ := bind_ok_inv _ _ _ hPlan
            obtain ⟨_, _, hPlan⟩ := bind_ok_inv _ _ _ hPlan
            obtain ⟨_, _, hPlan⟩ := bind_ok_inv _ _ _ hPlan
            obtain ⟨_, _, hPlan⟩ := bind_ok_inv _ _ _ hPlan
            obtain ⟨rN, _, hPlan⟩ := bind_ok_inv _ _ _ hPlan
            obtain ⟨cfN, _, hPlan⟩ := bind_ok_inv _ _ _ hPlan
            cases cfN with
            | Break res => exact False.elim (from_residual_not_ok _ res _ hPlan)
            | Continue _ => dsimp only at hPlan; cases Result.ok_injective hPlan
      subst hNotNative
      obtain ⟨_, _, _, _, _, hTC, _⟩ :=
        AspisRefine.Pool.VaultConfig.Prefix8.terminal_domain8 eqRow metas pool accounts maPlan master req start hints rent sp hPlan
      have hTokEq : sp.instruction.program_id = token := Result.ok_injective (hTC.1.symm.trans tokenId)
      exact foreign_settle_spl pool token hPoolNeTok inst accounts maSettle start sp hTokEq r s post hSettle

private theorem plan_terminal_fee_spl_program_id
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (token : solana_pubkey.Pubkey)
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (pool : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (ma : solana_account_info.AccountInfo)
    (master : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1)
    (req : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
    (start : Usize) (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (withdrawal : Bool) (rent : solana_rent.Rent)
    (raw : vault.LegacyWithdrawalTransferPlanV1)
    (h : pair_forest.plan_terminal_fee_v1 pool accounts ma master req start hints withdrawal false rent =
      .ok (.Ok (.Spl raw))) :
    raw.instruction.program_id = token := by
  unfold pair_forest.plan_terminal_fee_v1 at h
  obtain ⟨⟨feeAmt, payout⟩, _, h⟩ := bind_ok_inv _ _ _ h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨cf0, _, h⟩ := bind_ok_inv _ _ _ h
  cases cf0 with
  | Break res => exact False.elim (from_residual_not_ok _ res _ h)
  | Continue _ =>
    dsimp only at h
    obtain ⟨s5, _, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨p, _, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨vbhv, _, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨r1, hr1, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨cf1, hcf1, h⟩ := bind_ok_inv _ _ _ h
    cases cf1 with
    | Break res => exact False.elim (from_residual_not_ok _ res _ h)
    | Continue val =>
      dsimp only at h
      have hOk := core.result.Result.Ok.inj (Result.ok_injective h)
      cases hOk
      have hPlan : vault.plan_legacy_withdrawal_transfer_from_identity_v1 pool ma.key master.identity s5 p feeAmt (some vbhv) =
          .ok (.Ok raw) := by
        rw [← try_branch_continue_inv r1 raw hcf1]; exact hr1
      obtain ⟨_, _, _, _, _, _, _, hTC⟩ :=
        AspisRefine.Pool.VaultConfig.Prefix8.identity_domain8 eqRow metas pool ma.key p master.identity s5 feeAmt (some vbhv) raw hPlan
      exact Result.ok_injective (hTC.1.symm.trans tokenId)

private theorem foreign_settle_fee {R : Type}
    (pool token : solana_pubkey.Pubkey)
    (hPoolNeTok : pool ≠ token)
    (inst : processor.PoolCpiRuntimeV1 R)
    (accounts : Slice solana_account_info.AccountInfo) (ma : solana_account_info.AccountInfo)
    (start : Usize) (withdrawal : Bool)
    (fp : vault.LegacyWithdrawalTransferPlanV1)
    (hTokProg : fp.instruction.program_id = token)
    (r s : R) (post : List (CallRecord R))
    (hFee : pair_forest.settle_terminal_fee_v1 (logged inst) (r, []) accounts ma start withdrawal (.Spl fp) =
      .ok (.Ok (), (s, post))) :
    ∀ c ∈ post, (instruction c).program_id ≠ pool := by
  unfold pair_forest.settle_terminal_fee_v1 at hFee
  obtain ⟨_, _, hFee⟩ := bind_ok_inv _ _ _ hFee
  obtain ⟨_, _, hFee⟩ := bind_ok_inv _ _ _ hFee
  obtain ⟨_, _, hFee⟩ := bind_ok_inv _ _ _ hFee
  obtain ⟨⟨_, _⟩, _, hFee⟩ := bind_ok_inv _ _ _ hFee
  obtain ⟨_, _, hFee⟩ := bind_ok_inv _ _ _ hFee
  obtain ⟨_, _, hFee⟩ := bind_ok_inv _ _ _ hFee
  obtain ⟨⟨_, _⟩, _, hFee⟩ := bind_ok_inv _ _ _ hFee
  obtain ⟨_, _, hFee⟩ := bind_ok_inv _ _ _ hFee
  obtain ⟨_, _, hFee⟩ := bind_ok_inv _ _ _ hFee
  obtain ⟨⟨_, _⟩, _, hFee⟩ := bind_ok_inv _ _ _ hFee
  obtain ⟨_, _, hFee⟩ := bind_ok_inv _ _ _ hFee
  obtain ⟨_, _, hFee⟩ := bind_ok_inv _ _ _ hFee
  obtain ⟨⟨_, _⟩, _, hFee⟩ := bind_ok_inv _ _ _ hFee
  obtain ⟨_, _, hFee⟩ := bind_ok_inv _ _ _ hFee
  obtain ⟨_, _, hFee⟩ := bind_ok_inv _ _ _ hFee
  obtain ⟨⟨_, _⟩, _, hFee⟩ := bind_ok_inv _ _ _ hFee
  obtain ⟨s5, _, hFee⟩ := bind_ok_inv _ _ _ hFee
  exact foreign_settle_spl pool token hPoolNeTok inst s5 ma 0#usize fp hTokProg r s post hFee

private theorem logged_seed_calls_foreign {R : Type} (builders : SystemBuilders12)
    (pool : solana_pubkey.Pubkey)
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
    (inst : processor.PoolCpiRuntimeV1 R)
    (payer account base system : solana_account_info.AccountInfo)
    (seed : Str) (size : Usize) (owner : solana_pubkey.Pubkey)
    (seeds : Slice (Slice U8)) (r s : R) (copy : account_write.AccountCopyV1)
    (calls : List (CallRecord R))
    (h : LoggedSeedCalls inst payer account base system seed size owner seeds r copy s calls) :
    ∀ c ∈ calls, (instruction c).program_id ≠ pool := by
  cases h with
  | create _ _ _ ix hB _ =>
    intro c hc; simp only [List.mem_singleton] at hc; subst hc
    exact system_built_ne_pool builders pool hPoolNeSys ix (SystemBuilt.createSeed _ _ _ _ _ _ _ hB)
  | allocate _ _ _ ixAl ixAs hAl hAs _ _ =>
    intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact system_built_ne_pool builders pool hPoolNeSys ixAl (SystemBuilt.allocateSeed _ _ _ _ _ hAl)
    · exact system_built_ne_pool builders pool hPoolNeSys ixAs (SystemBuilt.assignSeed _ _ _ _ hAs)
  | fundAllocate _ _ _ _ _ ixTr ixAl ixAs hTr hAl hAs _ _ _ =>
    intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact system_built_ne_pool builders pool hPoolNeSys ixTr (SystemBuilt.transfer _ _ _ hTr)
    · exact system_built_ne_pool builders pool hPoolNeSys ixAl (SystemBuilt.allocateSeed _ _ _ _ _ hAl)
    · exact system_built_ne_pool builders pool hPoolNeSys ixAs (SystemBuilt.assignSeed _ _ _ _ hAs)

private theorem spend_layout_same_page_validates
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (cellBytes : PoolCellBytes)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (before : PhysicalAccountState)
    (pool : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (lane : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1)
    (withdrawal hasFee isNative : Bool)
    (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (layout : pair_forest.PairForestSpendLayoutV1)
    (hdr : AspisX2.history.RootPageHeaderV1)
    (hEntryOwner : EntryOwner8 accounts before)
    (hEntryData : ∀ i a, Slice.index_usize accounts i = .ok a → cellBytes a.data = (before a.key).copied_data.deref)
    (hLayout : pair_forest.plan_pair_forest_spend_layout_v1 pool accounts lane withdrawal hasFee isNative hints = .ok (.Ok layout))
    (hSame : layout.page = .SamePage hdr) :
    ∃ page, Slice.index_usize accounts 3#usize = .ok page ∧
      (before page.key).copied_owner = pool ∧ (before page.key).copied_data.deref.val.length = 8256 := by
  unfold pair_forest.plan_pair_forest_spend_layout_v1 at hLayout
  simp only [lift, bind_ok] at hLayout
  layout_steps hLayout
  all_goals
    repeat' restore_continue6
    have he := core.result.Result.Ok.inj (Result.ok_injective hLayout)
    cases he
    first
    | (simp at hSame; done)
    | (obtain ⟨pg, la, bh, hdr', hCurIdx, hValP⟩ : ∃ pg la bh hdr',
           Slice.index_usize accounts 3#usize = .ok pg ∧
           pair_forest.validate_lane_current_page pool la pg lane true bh = .ok (.Ok hdr') :=
         ⟨_, _, _, _, by assumption, by assumption⟩
       exact ⟨pg, hCurIdx, validate_lane_current_page_owner_and_len eqRow cellBytes carried before pool la pg
         lane true bh (hEntryOwner 3#usize pg hCurIdx) (hEntryData 3#usize pg hCurIdx) hdr' hValP⟩)

/-- **Handler 4 (`ASQ8` `terminal`, PrivateTransfer & Withdrawal, SPL & native)**:
1. **Anchor-root extraction**: if the terminal request targets `masterBytes`, then its accepted
   `(anchor_root, anchor_sequence)` equals `(rec.globalRoot, rec.checkpointSeq)` for some
   `rec ∈ history`!
2. **History preservation**: preserves `CheckpointHistoryInv pool master masterBytes history` from
   `root.pre` to `root.post` (all CPIs in `prepare`/`settle`/`fee` are System/Token foreign CPIs,
   `verify` is read-only via adopted `verifierFrame`, lane write has `stop = 768 > 192`, page write
   is `OneRootPrefix`/`TwoRootPrefix` byte 2 = `80` or `AppendOne` on an existing 8256 B page, and
   marker write has `stop = 208 > 192`). -/
theorem terminal_step_checkpoint_history
    (pool token system master : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (invoke : InvocationSemantics)
    (verifierBoundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData invoke)
    (cellBytes : PoolCellBytes)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (builders : SystemBuilders12)
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
    (hPoolNeTok : pool ≠ token)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (ownerRow : PoolCpiOwnerWriteRow pool u s v)
    (zeroAssign : ForeignZeroAssignCpi pool u s v)
    (verifierFrame : AspisContracts.RuntimeCpi.poolInvokeFrame invoke v)
    (writeData : AspisContracts.AccountWriteBoundary.poolWriteData w)
    (writeFrame : AspisContracts.AccountWriteBoundary.poolFrame12 w)
    (root : Execution21) (hSucc : root.RootSuccess)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (slot : U64) (rent : solana_rent.Rent) (r0 r1 : Unit) (log : List (Entry Unit))
    (hSrc : run solana pool accounts data slot rent r0 [] = .ok ((.Ok (), r1), log))
    (hFaithful : DataOwnerFaithfulTerminal solana pool accounts data slot rent r0 u s v w root)
    (hBounds : WriteLogInBounds u s v w root.pre log)
    (hEntryOwner : EntryOwner8 accounts root.pre)
    (hEntryData : AspisContracts.EntryData cellBytes accounts root)
    (history : List (RecordedCheckpoint pool master))
    (hInv : CheckpointHistoryInv pool master masterBytes history root.pre) :
    (∀ inputs,
      pair_forest.load_terminal_inputs_v1 pool accounts data = .ok (.Ok inputs) →
      terminalPoolBytes inputs.request = masterBytes →
      ∃ rec ∈ history,
        rec.globalRoot = terminalAnchorRoot inputs.request ∧
        rec.checkpointSeq = terminalAnchorSeq inputs.request) ∧
    CheckpointHistoryInv pool master masterBytes history root.post := by
  -- Part A: Anchor extraction directly from `load_terminal_inputs_v1` + `hInv`!
  have hAnchor : ∀ inputs,
      pair_forest.load_terminal_inputs_v1 pool accounts data = .ok (.Ok inputs) →
      terminalPoolBytes inputs.request = masterBytes →
      ∃ rec ∈ history,
        rec.globalRoot = terminalAnchorRoot inputs.request ∧
        rec.checkpointSeq = terminalAnchorSeq inputs.request := by
    intro inputs hLoad hTarget
    obtain ⟨ma, ca, _, _, _, hCkDec, hRootEq, hSeqEq⟩ :=
      terminal_load_anchor_extract eqRow cellBytes carried root pool accounts data hEntryOwner hEntryData inputs hLoad
    rw [hTarget] at hCkDec
    obtain ⟨rec, hMem, hR, hS⟩ := hInv ca.key inputs.checkpoint hCkDec
    exact ⟨rec, hMem, hR.trans hRootEq, hS.trans hSeqEq⟩
  refine ⟨hAnchor, ?_⟩
  -- Part B: Preservation across `prepare`, `verify`, `settle`, `fee`, and `terminalWrites`
  have hEp := hFaithful hSucc log ⟨r1, hSrc⟩
  have hFoldInv : CheckpointHistoryInv pool master masterBytes history (fold u s v w root.pre log) := by
    unfold run at hSrc
    obtain ⟨⟨⟨ans, sOut, hostOut⟩, lOut⟩, hTerm, hSrc⟩ := bind_ok_inv _ _ _ hSrc
    have hP := Prod.mk.inj (Result.ok_injective hSrc)
    have hAnsOk : ans = .Ok () := (Prod.mk.inj hP.1).1
    have hLogEq : lOut = log := hP.2
    subst hAnsOk; subst hLogEq
    obtain ⟨inputs, layout, marker, plan, feePlan, created, rt1, rt2, verified, host1, settleMaster, markerImg,
      l1, l2, l3, l4, hload, hp, hv, hs, hf, hw⟩ :=
      AspisRefine.Pool.VaultConfig.Write6.terminal_source_stages solana pool accounts data slot rent r0 sOut hostOut lOut hTerm
    -- Stage 1: `prepare` CPIs (`l1 = pre.map Entry.pool`) are all `SystemBuilt` (hence foreign ≠ pool)
    unfold prepareTrace at hp
    obtain ⟨pre, hprep, hl1⟩ := collect_inv _ Entry.pool [] l1 _ rt1 hp
    simp only [List.nil_append] at hl1
    obtain ⟨mstAcc, isNative, mkAcc, payerAcc, sysAcc, plannedMk, _, _, _, _, _, hPlanW, hMakeMk⟩ :=
      prepare_terminal_creation_exact (logged solana) pool accounts inputs rent (r0, []) (rt1, pre)
        layout marker plan feePlan created hprep
    have hPreF : ∀ c ∈ pre, (instruction c).program_id ≠ pool := by
      obtain ⟨_, hNoCreate | ⟨seed, copy, hSeedCall, _⟩⟩ :=
        marker_creation_result (logged solana) (r0, []) (rt1, pre) pool mstAcc mkAcc payerAcc sysAcc
          (terminalMarkerSeeds inputs) plannedMk marker rent created hMakeMk
      · have hEmpty : pre = [] := (Prod.mk.inj hNoCreate.2).2
        subst hEmpty; intro _ h; cases h
      · obtain ⟨calls, hPreEqCalls, hLogged⟩ :=
          seed_creation_log solana clone payerAcc mkAcc mstAcc sysAcc seed
            aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
            pool (terminalMarkerSeeds inputs) rent (r0, []) (rt1, pre) copy hSeedCall
        simp only [List.nil_append] at hPreEqCalls
        rw [hPreEqCalls]
        exact logged_seed_calls_foreign builders pool hPoolNeSys solana payerAcc mkAcc mstAcc sysAcc
          seed aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
          pool (terminalMarkerSeeds inputs) r0 rt1 copy calls hLogged
    have hInv1 : CheckpointHistoryInv pool master masterBytes history (fold u s v w root.pre l1) := by
      rw [hl1]
      exact foreign_pool_calls_preserve_checkpoint_history pool master masterBytes u s v w
        ownerRow zeroAssign writeFrame root.pre pre history hPreF hInv
    -- Stage 2: `verify` (`l2`) preserves EVERY account via adopted `verifier_fold`!
    have hVerEq : fold u s v w root.pre l2 = fold u s v w root.pre l1 :=
      AspisRefine.State.MarkerFold33.verifier_fold metas invoke verifierBoundary u s v w verifierFrame
        root.pre pool accounts inputs layout slot () host1 verified l1 l2 hv
    have hInv2 : CheckpointHistoryInv pool master masterBytes history (fold u s v w root.pre l2) := by
      rw [hVerEq]; exact hInv1
    -- Stage 3: `settle` (`l3 = l2 ++ post.map Entry.pool`) CPIs are foreign (SPL Token or empty on Native/PrivateTransfer)
    unfold settleTrace at hs
    obtain ⟨post, hSettle, hl3⟩ := collect_inv _ Entry.pool l2 l3 _ _ hs
    have hPostF : ∀ c ∈ post, (instruction c).program_id ≠ pool :=
      foreign_settle_withdrawal eqRow metas pool token hPoolNeTok tokenId solana accounts mstAcc settleMaster inputs.master
        inputs.request layout.token_start inputs.hints isNative rent plan hPlanW rt1 rt2 post hSettle
    have hInv3 : CheckpointHistoryInv pool master masterBytes history (fold u s v w root.pre l3) := by
      rw [hl3, fold_append]
      exact foreign_pool_calls_preserve_checkpoint_history pool master masterBytes u s v w
        ownerRow zeroAssign writeFrame _ post history hPostF hInv2
    -- Stage 4: `fee` (`l4 = l3 ++ post2.map Entry.pool`) CPIs are foreign (SPL Token or empty on none/Native)
    obtain ⟨post2, hl4, hPost2F⟩ : ∃ post2 : List (CallRecord Unit),
        l4 = l3 ++ post2.map Entry.pool ∧ ∀ c ∈ post2, (instruction c).program_id ≠ pool := by
      cases hfp : feePlan with
      | none =>
        rw [hfp] at hf
        exact ⟨[], by simp [hf.2], fun _ h => False.elim (List.not_mem_nil h)⟩
      | some ftp =>
        cases ftp with
        | Native nfp =>
          rw [hfp] at hf
          unfold feeTrace at hf
          obtain ⟨post2, hfs, h4⟩ := collect_inv _ Entry.pool l3 l4 _ _ hf
          have he := fee_settlement_native_log solana _ _ [] post2 accounts settleMaster
            layout.token_start inputs.withdrawal nfp hfs
          have hp2 : post2 = [] := congrArg Prod.snd he
          subst hp2
          exact ⟨[], h4, fun _ h => False.elim (List.not_mem_nil h)⟩
        | Spl fp =>
          rw [hfp] at hf hprep
          have hn : inputs.has_fee = true := by
            by_contra hne
            have hz : inputs.has_fee = false := by simpa using hne
            have := AspisRefine.Pool.FeeV2.zero_fee_preparation (logged solana) pool accounts inputs rent
              (r0, []) (rt1, pre) layout marker plan (some (.Spl fp)) created hz hprep
            cases this
          obtain ⟨_, raw, _, hraw, hins, _, _⟩ :=
            AspisRefine.State.MarkerFold33.FeeV3.prepared_fee_plan_source eqRow (logged solana) pool
              accounts inputs rent (r0, []) (rt1, pre) layout marker plan fp created hn hprep
          have hRawTok : raw.instruction.program_id = token :=
            plan_terminal_fee_spl_program_id eqRow metas token tokenId pool accounts _ inputs.master
              inputs.request layout.token_start inputs.hints inputs.withdrawal rent raw hraw
          have hTokProg : fp.instruction.program_id = token := by
            rw [hins]; exact hRawTok
          unfold feeTrace at hf
          obtain ⟨post2, hfs, h4⟩ := collect_inv _ Entry.pool l3 l4 _ _ hf
          exact ⟨post2, h4, foreign_settle_fee pool token hPoolNeTok solana accounts
            settleMaster layout.token_start inputs.withdrawal fp hTokProg rt2 sOut post2 hfs⟩
    have hInv4 : CheckpointHistoryInv pool master masterBytes history (fold u s v w root.pre l4) := by
      rw [hl4, fold_append]
      exact foreign_pool_calls_preserve_checkpoint_history pool master masterBytes u s v w
        ownerRow zeroAssign writeFrame _ post2 history hPost2F hInv3
    -- Helper: any Pool-owned key `k` at `root.pre` keeps its exact `(owner, data)` across `l4`!
    have hPoolKeyStable4 : ∀ k, (root.pre k).copied_owner = pool →
        (fold u s v w root.pre l4 k).copied_owner = pool ∧
        (fold u s v w root.pre l4 k).copied_data = (root.pre k).copied_data := by
      intro k hkOwn
      have h1 : (fold u s v w root.pre l1 k).copied_owner = pool ∧
          (fold u s v w root.pre l1 k).copied_data = (root.pre k).copied_data := by
        rw [hl1]
        exact (fold_preserves_unwritten_pool_key pool u s v w ownerRow zeroAssign writeFrame root.pre
          (pre.map Entry.pool) k (by intro e he; obtain ⟨c, hc, rfl⟩ := List.mem_map.mp he; exact hPreF c hc)).1 hkOwn
      have h2 : (fold u s v w root.pre l2 k).copied_owner = pool ∧
          (fold u s v w root.pre l2 k).copied_data = (root.pre k).copied_data := by
        rw [hVerEq]; exact h1
      have h3 : (fold u s v w root.pre l3 k).copied_owner = pool ∧
          (fold u s v w root.pre l3 k).copied_data = (root.pre k).copied_data := by
        rw [hl3, fold_append]
        have hp3 := (fold_preserves_unwritten_pool_key pool u s v w ownerRow zeroAssign writeFrame
          (fold u s v w root.pre l2) (post.map Entry.pool) k
          (by intro e he; obtain ⟨c, hc, rfl⟩ := List.mem_map.mp he; exact hPostF c hc)).1 h2.1
        exact ⟨hp3.1, hp3.2.trans h2.2⟩
      rw [hl4, fold_append]
      have hp4 := (fold_preserves_unwritten_pool_key pool u s v w ownerRow zeroAssign writeFrame
        (fold u s v w root.pre l3) (post2.map Entry.pool) k
        (by intro e he; obtain ⟨c, hc, rfl⟩ := List.mem_map.mp he; exact hPost2F c hc)).1 h3.1
      exact ⟨hp4.1, hp4.2.trans h3.2⟩
    -- Stage 5: `terminalWrites` (lane `0..768`, page `TwoRootPrefix`/`OneRootPrefix`/`AppendOne`, marker `0..208`)
    unfold terminalWrites at hw
    obtain ⟨aiLane, hAiLane, hw⟩ := trace_lift_inv _ _ _ _ hw
    obtain ⟨authVal, hAuthVal, hw⟩ := trace_lift_inv _ _ _ _ hw
    obtain ⟨⟨pageIdx, pageWrite, pageErr⟩, hPageWrite, hw⟩ := trace_lift_inv _ _ _ _ hw
    obtain ⟨aiPage, hAiPage, hw⟩ := trace_lift_inv _ _ _ _ hw
    obtain ⟨aiMk, hAiMk, hw⟩ := trace_lift_inv _ _ _ _ hw
    obtain ⟨rL0, _, hw⟩ := trace_lift_inv _ _ _ _ hw
    cases rL0 with
    | Err _ => dsimp only at hw; have ⟨he, _⟩ := trace_pure_ok_inv _ _ _ _ hw; cases he
    | Ok len0 =>
      dsimp only at hw
      obtain ⟨rL1, _, hw⟩ := trace_lift_inv _ _ _ _ hw
      cases rL1 with
      | Err _ => dsimp only at hw; have ⟨he, _⟩ := trace_pure_ok_inv _ _ _ _ hw; cases he
      | Ok len1 =>
        dsimp only at hw
        obtain ⟨rL2, _, hw⟩ := trace_lift_inv _ _ _ _ hw
        cases rL2 with
        | Err _ => dsimp only at hw; have ⟨he, _⟩ := trace_pure_ok_inv _ _ _ _ hw; cases he
        | Ok len2 =>
          dsimp only at hw
          obtain ⟨sL0, _, hw⟩ := trace_lift_inv _ _ _ _ hw
          obtain ⟨laneLen, hLaneLen, hw⟩ := trace_lift_inv _ _ _ _ hw
          obtain ⟨b0, _, hw⟩ := trace_lift_inv _ _ _ _ hw
          cases b0 with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hw
            obtain ⟨_, _, hw⟩ := trace_lift_inv _ _ _ _ hw
            have ⟨he, _⟩ := trace_pure_ok_inv _ _ _ _ hw; cases he
          | true =>
            simp only [↓reduceIte] at hw
            obtain ⟨b1, hFits1, hw⟩ := trace_lift_inv _ _ _ _ hw
            cases b1 with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hw
              obtain ⟨_, _, hw⟩ := trace_lift_inv _ _ _ _ hw
              have ⟨he, _⟩ := trace_pure_ok_inv _ _ _ _ hw; cases he
            | true =>
              simp only [↓reduceIte] at hw
              obtain ⟨sM0, _, hw⟩ := trace_lift_inv _ _ _ _ hw
              obtain ⟨b2, _, hw⟩ := trace_lift_inv _ _ _ _ hw
              cases b2 with
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at hw
                obtain ⟨_, _, hw⟩ := trace_lift_inv _ _ _ _ hw
                have ⟨he, _⟩ := trace_pure_ok_inv _ _ _ _ hw; cases he
              | true =>
                simp only [↓reduceIte] at hw
                obtain ⟨sLane, hSLane, hw⟩ := trace_lift_inv _ _ _ _ hw
                unfold AspisRefine.Pool.Combined30.write at hw
                obtain ⟨rLaneWr, hLaneWr, hw⟩ := trace_emit_inv _ _ _ _ _ hw
                cases rLaneWr with
                | Err _ => dsimp only at hw; have ⟨he, _⟩ := trace_pure_ok_inv _ _ _ _ hw; cases he
                | Ok uL =>
                  dsimp only at hw
                  obtain ⟨rPageWr, lAfterPage, hRW, hw⟩ := trace_bind_inv _ _ _ _ hw
                  cases rPageWr with
                  | Err _ => dsimp only at hw; have ⟨he, _⟩ := trace_pure_ok_inv _ _ _ _ hw; cases he
                  | Ok uP =>
                    dsimp only at hw
                    obtain ⟨sMk, hSMk, hw⟩ := trace_lift_inv _ _ _ _ hw
                    obtain ⟨hMkWr, hLogForm⟩ := trace_emit_end _ _ _ _ _ hw
                    have hL768 : laneLen = 768#usize := Result.ok_injective (hLaneLen.symm.trans lane_bytes_const_768)
                    have hSLaneEq : sLane = Array.to_slice verified.next_lane_image := (Result.ok_injective hSLane).symm
                    have hSMkEq : sMk = Array.to_slice markerImg := (Result.ok_injective hSMk).symm
                    have hLaneSub : laneLen.val - (0#usize).val = sLane.val.length := by
                      rw [hL768, hSLaneEq]; simp [Array.to_slice, Slice.val, Slice.from, Data.ListN.ListN.from_to_inverse]
                    have hMkSub : (aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES).val -
                        (0#usize).val = sMk.val.length := by
                      rw [hSMkEq]
                      simp [aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES,
                        Array.to_slice, Slice.val, Slice.from, Data.ListN.ListN.from_to_inverse]
                    -- Step through the 3 page-write cases of `layout.page`
                    cases hLP : layout.page with
                    | Genesis =>
                      rw [hLP] at hPageWrite
                      unfold pair_forest.terminal_page_write_v1 at hPageWrite
                      obtain ⟨pref, hPref, hPageWrite⟩ := bind_ok_inv _ _ _ hPageWrite
                      rcases Prod.mk.inj (Result.ok_injective hPageWrite) with ⟨_, hRest⟩
                      rcases Prod.mk.inj hRest with ⟨hPW, _⟩
                      rw [← hPW] at hRW hFits1
                      unfold rootWrites AspisRefine.Pool.Combined30.write at hRW
                      dsimp only at hRW
                      obtain ⟨sP, hSP, hRW⟩ := trace_lift_inv _ _ _ _ hRW
                      obtain ⟨pLen, hPLen, hRW⟩ := trace_lift_inv _ _ _ _ hRW
                      obtain ⟨hRP, hLPageEq⟩ := trace_emit_end _ _ _ _ _ hRW
                      rw [hLogForm, hLPageEq] at hBounds ⊢
                      have hSPeq : sP = Array.to_slice pref := (Result.ok_injective hSP).symm
                      have hRangePage : (0#usize).val ≤ pLen.val ∧ pLen.val - (0#usize).val = sP.val.length := by
                        unfold pair_forest.root_page_write_fits_v1 at hFits1
                        simp only [lift, bind_ok] at hFits1
                        obtain ⟨pLen', hPLen', hFits1⟩ := bind_ok_inv _ _ _ hFits1
                        have hPEq : pLen' = pLen := Result.ok_injective (hPLen'.symm.trans hPLen)
                        subst hPEq
                        have hrf := range_facts len1 0#usize pLen' (Array.to_slice pref) hFits1
                        rw [hSPeq]; exact ⟨hrf.1, hrf.2.1⟩
                      simp only [List.append_assoc] at hBounds ⊢
                      rw [fold_append]
                      rw [writeLogInBounds_append] at hBounds
                      obtain ⟨_, hBSuf⟩ := hBounds
                      let st4 := fold u s v w root.pre l4
                      let stL := w aiLane 0#usize laneLen sLane st4
                      let stP := w aiPage 0#usize pLen sP stL
                      have hInvL := write_step_preserves_checkpoint_history pool master masterBytes w writeData
                        aiLane 0#usize laneLen sLane st4 history hInv4 (Nat.zero_le _) hLaneSub hBSuf.1 hLaneWr (Or.inl (by simp [hL768]))
                      have hInvP := write_step_preserves_checkpoint_history pool master masterBytes w writeData
                        aiPage 0#usize pLen sP stL history hInvL hRangePage.1 hRangePage.2 hBSuf.2.1 hRP
                        (Or.inr (Or.inl ⟨rfl, by
                          rw [hSPeq]
                          simpa [Array.to_slice, Slice.val, Slice.from, Data.ListN.ListN.from_to_inverse] using
                            prefix_two_byte2_80 _ _ _ pref hPref⟩))
                      exact write_step_preserves_checkpoint_history pool master masterBytes w writeData
                        aiMk 0#usize aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
                        sMk stP history hInvP (Nat.zero_le _) hMkSub hBSuf.2.2.1 hMkWr
                        (Or.inl (by simp [aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES]))
                    | Rollover nextIdx pageNum =>
                      rw [hLP] at hPageWrite
                      unfold pair_forest.terminal_page_write_v1 at hPageWrite
                      obtain ⟨pref, hPref, hPageWrite⟩ := bind_ok_inv _ _ _ hPageWrite
                      rcases Prod.mk.inj (Result.ok_injective hPageWrite) with ⟨_, hRest⟩
                      rcases Prod.mk.inj hRest with ⟨hPW, _⟩
                      rw [← hPW] at hRW hFits1
                      unfold rootWrites AspisRefine.Pool.Combined30.write at hRW
                      dsimp only at hRW
                      obtain ⟨sP, hSP, hRW⟩ := trace_lift_inv _ _ _ _ hRW
                      obtain ⟨pLen, hPLen, hRW⟩ := trace_lift_inv _ _ _ _ hRW
                      obtain ⟨hRP, hLPageEq⟩ := trace_emit_end _ _ _ _ _ hRW
                      rw [hLogForm, hLPageEq] at hBounds ⊢
                      have hSPeq : sP = Array.to_slice pref := (Result.ok_injective hSP).symm
                      have hRangePage : (0#usize).val ≤ pLen.val ∧ pLen.val - (0#usize).val = sP.val.length := by
                        unfold pair_forest.root_page_write_fits_v1 at hFits1
                        simp only [lift, bind_ok] at hFits1
                        obtain ⟨pLen', hPLen', hFits1⟩ := bind_ok_inv _ _ _ hFits1
                        have hPEq : pLen' = pLen := Result.ok_injective (hPLen'.symm.trans hPLen)
                        subst hPEq
                        have hrf := range_facts len1 0#usize pLen' (Array.to_slice pref) hFits1
                        rw [hSPeq]; exact ⟨hrf.1, hrf.2.1⟩
                      simp only [List.append_assoc] at hBounds ⊢
                      rw [fold_append]
                      rw [writeLogInBounds_append] at hBounds
                      obtain ⟨_, hBSuf⟩ := hBounds
                      let st4 := fold u s v w root.pre l4
                      let stL := w aiLane 0#usize laneLen sLane st4
                      let stP := w aiPage 0#usize pLen sP stL
                      have hInvL := write_step_preserves_checkpoint_history pool master masterBytes w writeData
                        aiLane 0#usize laneLen sLane st4 history hInv4 (Nat.zero_le _) hLaneSub hBSuf.1 hLaneWr (Or.inl (by simp [hL768]))
                      have hInvP := write_step_preserves_checkpoint_history pool master masterBytes w writeData
                        aiPage 0#usize pLen sP stL history hInvL hRangePage.1 hRangePage.2 hBSuf.2.1 hRP
                        (Or.inr (Or.inl ⟨rfl, by
                          rw [hSPeq]
                          simpa [Array.to_slice, Slice.val, Slice.from, Data.ListN.ListN.from_to_inverse] using
                            prefix_one_byte2_80 _ _ _ _ pref hPref⟩))
                      exact write_step_preserves_checkpoint_history pool master masterBytes w writeData
                        aiMk 0#usize aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
                        sMk stP history hInvP (Nat.zero_le _) hMkSub hBSuf.2.2.1 hMkWr
                        (Or.inl (by simp [aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES]))
                    | SamePage hdr =>
                      rw [hLP] at hPageWrite
                      unfold pair_forest.terminal_page_write_v1 at hPageWrite
                      obtain ⟨rpa, _, hPageWrite⟩ := bind_ok_inv _ _ _ hPageWrite
                      rcases Prod.mk.inj (Result.ok_injective hPageWrite) with ⟨hPI, hRest⟩
                      rcases Prod.mk.inj hRest with ⟨hPW, _⟩
                      rw [← hPW] at hRW hFits1
                      rw [← hPI] at hAiPage
                      unfold rootWrites AspisRefine.Pool.Combined30.write at hRW
                      dsimp only at hRW
                      obtain ⟨sR, hSR, hRW⟩ := trace_lift_inv _ _ _ _ hRW
                      obtain ⟨rR, hRR, hRW⟩ := trace_emit_inv _ _ _ _ _ hRW
                      cases rR with
                      | Err _ => dsimp only at hRW; have ⟨he, _⟩ := trace_pure_ok_inv _ _ _ _ hRW; cases he
                      | Ok uR =>
                        dsimp only at hRW
                        obtain ⟨sF, hSF, hRW⟩ := trace_lift_inv _ _ _ _ hRW
                        obtain ⟨hRF, hLPageEq⟩ := trace_emit_end _ _ _ _ _ hRW
                        rw [hLogForm, hLPageEq] at hBounds ⊢
                        have hFitsAppend := hFits1
                        unfold pair_forest.root_page_write_fits_v1 at hFitsAppend
                        simp only [lift, bind_ok] at hFitsAppend
                        obtain ⟨bR, hbR, hFitsAppend⟩ := bind_ok_inv _ _ _ hFitsAppend
                        cases bR with
                        | false => simp at hFitsAppend
                        | true =>
                          simp only [↓reduceIte] at hFitsAppend
                          have hSReq : sR = Array.to_slice rpa.root_bytes := (Result.ok_injective hSR).symm
                          have hSFeq : sF = Array.to_slice rpa.filled_bytes := (Result.ok_injective hSF).symm
                          have hRangeR : rpa.root_start.val ≤ rpa.root_end.val ∧
                              rpa.root_end.val - rpa.root_start.val = sR.val.length := by
                            have hrf := range_facts len1 rpa.root_start rpa.root_end (Array.to_slice rpa.root_bytes) hbR
                            rw [hSReq]; exact ⟨hrf.1, hrf.2.1⟩
                          have hRangeF : rpa.filled_start.val ≤ rpa.filled_end.val ∧
                              rpa.filled_end.val - rpa.filled_start.val = sF.val.length := by
                            have hrf := range_facts len1 rpa.filled_start rpa.filled_end (Array.to_slice rpa.filled_bytes) hFitsAppend
                            rw [hSFeq]; exact ⟨hrf.1, hrf.2.1⟩
                          -- Extract that `aiPage` (`accounts[3]`) is a Pool-owned 8256-byte page at `root.pre`!
                          obtain ⟨isNat', _, hLayout⟩ :=
                            prepare_layout_call (logged solana) pool accounts inputs rent (r0, []) (rt1, pre)
                              layout marker plan feePlan created hprep
                          have hPaPre : (root.pre aiPage.key).copied_owner = pool ∧
                              (root.pre aiPage.key).copied_data.deref.val.length = 8256 := by
                            obtain ⟨pg, hCurIdx, hPgOwn, hPgLen⟩ :=
                              spend_layout_same_page_validates eqRow cellBytes carried root.pre pool accounts
                                inputs.lane inputs.withdrawal inputs.has_fee isNat' inputs.hints layout hdr
                                hEntryOwner hEntryData hLayout hLP
                            have hEqP : aiPage = pg := Result.ok_injective (hAiPage.symm.trans hCurIdx)
                            rw [hEqP]; exact ⟨hPgOwn, hPgLen⟩
                          have hPa4 := hPoolKeyStable4 aiPage.key hPaPre.1
                          simp only [List.append_assoc] at hBounds ⊢
                          rw [fold_append]
                          rw [writeLogInBounds_append] at hBounds
                          obtain ⟨_, hBSuf⟩ := hBounds
                          let st4 := fold u s v w root.pre l4
                          let stL := w aiLane 0#usize laneLen sLane st4
                          let stR := w aiPage rpa.root_start rpa.root_end sR stL
                          let stF := w aiPage rpa.filled_start rpa.filled_end sF stR
                          have hPa4Len : (st4 aiPage.key).copied_data.deref.val.length = 8256 := by
                            show (fold u s v w root.pre l4 aiPage.key).copied_data.deref.val.length = 8256
                            rw [hPa4.2]; exact hPaPre.2
                          have hBL : laneLen.val ≤ (st4 aiLane.key).copied_data.deref.val.length := hBSuf.1
                          have hBR : rpa.root_end.val ≤ (stL aiPage.key).copied_data.deref.val.length := hBSuf.2.1
                          have hBF : rpa.filled_end.val ≤ (stR aiPage.key).copied_data.deref.val.length := hBSuf.2.2.1
                          have hBMk : (aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES).val ≤
                              (stF aiMk.key).copied_data.deref.val.length := hBSuf.2.2.2.1
                          have hInvL := write_step_preserves_checkpoint_history pool master masterBytes w writeData
                            aiLane 0#usize laneLen sLane st4 history hInv4 (Nat.zero_le _) hLaneSub hBL hLaneWr (Or.inl (by simp [hL768]))
                          have hPaLenAfterL : (stL aiPage.key).copied_data.deref.val.length = 8256 := by
                            have hwd := writeData aiLane 0#usize laneLen sLane st4 (Nat.zero_le _) hLaneSub hBL hLaneWr
                            by_cases hEqKey : aiPage.key = aiLane.key
                            · show (w aiLane 0#usize laneLen sLane st4 aiPage.key).copied_data.deref.val.length = 8256
                              have h0 : (0#usize).val = 0 := rfl
                              rw [hEqKey, hwd.2.2.1, List.length_append, List.length_append, List.length_take, List.length_drop]
                              rw [hEqKey] at hPa4Len; omega
                            · show (w aiLane 0#usize laneLen sLane st4 aiPage.key).copied_data.deref.val.length = 8256
                              rw [hwd.2.2.2 _ hEqKey]; exact hPa4Len
                          have hInvR := write_step_preserves_checkpoint_history pool master masterBytes w writeData
                            aiPage rpa.root_start rpa.root_end sR stL history hInvL hRangeR.1 hRangeR.2 hBR hRR (Or.inr (Or.inr (by omega)))
                          have hPaLenAfterR : (stR aiPage.key).copied_data.deref.val.length = 8256 := by
                            have hwd := writeData aiPage rpa.root_start rpa.root_end sR stL hRangeR.1 hRangeR.2 hBR hRR
                            show (w aiPage rpa.root_start rpa.root_end sR stL aiPage.key).copied_data.deref.val.length = 8256
                            rw [hwd.2.2.1, List.length_append, List.length_append, List.length_take, List.length_drop]
                            omega
                          have hInvF := write_step_preserves_checkpoint_history pool master masterBytes w writeData
                            aiPage rpa.filled_start rpa.filled_end sF stR history hInvR hRangeF.1 hRangeF.2 hBF hRF (Or.inr (Or.inr (by omega)))
                          exact write_step_preserves_checkpoint_history pool master masterBytes w writeData
                            aiMk 0#usize aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
                            sMk stF history hInvF (Nat.zero_le _) hMkSub hBMk hMkWr
                            (Or.inl (by simp [aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES]))
  intro k ck hDec
  exact hFoldInv k ck (checkpointAccountDecodes_of_data_owner_eq (hEp k).1 (hEp k).2 hDec)

/-! ## 6. Non-Pool, Preprocessing, and Failed Transaction Preservation -/

/-- Any non-Pool root instruction (with nested Pool CPIs rejected via adopted per-invocation `RuntimePoolNestedOutcome15At7`)
preserves `CheckpointHistoryInv` unchanged. -/
theorem nonPool_preserves_checkpoint_history
    (pool master : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
    (sg : List solana_pubkey.Pubkey) (b a : PhysicalAccountState) (ok : Bool) (body : Execution21)
    (hNe : ix.program_id ≠ pool)
    (hAll : AllCallsSucceeded (.call ix infos sg b a ok body))
    (hEp : TreeEndpoints (.call ix infos sg b a ok body))
    (hAtom : AtomPoolOwnerWrite pool ix.program_id body)
    (hZero : ForeignZeroAssignAtom pool ix.program_id body)
    (hGate : NestedPoolGate pool body)
    (history : List (RecordedCheckpoint pool master))
    (hInv : CheckpointHistoryInv pool master masterBytes history b) :
    CheckpointHistoryInv pool master masterBytes history a := by
  intro k ck hDec
  have hNzPost : PoolNonzeroAccount pool a k :=
    ⟨hDec.1, decode_checkpoint_nonzero _ ck hDec.2.1⟩
  have hIff := nonPool_root_pool_nonzero_iff pool ix infos sg b a ok body hNe hAll hEp hAtom hZero hGate k
  have ⟨hPreOwn, hSameData⟩ := hIff.2 hNzPost
  exact hInv k ck ⟨hPreOwn, by rw [← hSameData]; exact hDec.2.1, hDec.2.2⟩

/-- Transaction preprocessing (`preprocess13`) preserves `CheckpointHistoryInv` (`t.before → t.entry`). -/
theorem preprocess_preserves_checkpoint_history
    (pool system master : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (hPoolNeSys : pool ≠ system)
    (t : Transaction21)
    (hPre : AspisContracts.RUNTIME_CUSTODY21.preprocess13 system t)
    (history : List (RecordedCheckpoint pool master))
    (hInv : CheckpointHistoryInv pool master masterBytes history t.before) :
    CheckpointHistoryInv pool master masterBytes history t.entry := by
  intro k ck hDec
  obtain ⟨hOwn, hBytes | hSys⟩ := hPre.2 k
  · exact hInv k ck ⟨hOwn.symm.trans hDec.1, by rw [← hBytes]; exact hDec.2.1, hDec.2.2⟩
  · exact False.elim (hPoolNeSys ((hOwn.symm.trans hDec.1).symm.trans hSys))

/-- Failed / rolled-back transactions (`FailedTransactionRow43`) preserve `CheckpointHistoryInv`
(`t.before → t.rolledBack`). -/
theorem failed_preserves_checkpoint_history
    (pool system master : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (hPoolNeSys : pool ≠ system)
    (t : Transaction21)
    (hRow : FailedTransactionRow43 system t)
    (history : List (RecordedCheckpoint pool master))
    (hInv : CheckpointHistoryInv pool master masterBytes history t.before) :
    CheckpointHistoryInv pool master masterBytes history t.rolledBack := by
  intro k ck hDec
  have ⟨_, _, _, _, hOwners, _, _, _⟩ := hRow
  have hBeforeOwn : (t.before k).copied_owner = pool := (hOwners k).symm.trans hDec.1
  have hNotSys : (t.before k).copied_owner ≠ system := by rw [hBeforeOwn]; exact hPoolNeSys
  have hData := failed_vault_data43 system k t hRow hNotSys
  exact hInv k ck ⟨hBeforeOwn, by rw [← hData]; exact hDec.2.1, hDec.2.2⟩

/-! ## 7. HEADLINE 1 (`checkpoint_root_sequence_invariant`) — Multi-Transaction Sequence Theorem -/

/-- A recorded checkpoint produced at an exact `(txIdx, rootIdx)` inside `ts`:
carries the full `RecordedCheckpoint` witness AND its provenance in `ts`. -/
structure CheckpointProvenance (pool master : solana_pubkey.Pubkey) (ts : List ObservedTransaction13) where
  txIdx : Nat
  rootIdx : Nat
  txLt : txIdx < ts.length
  txCommitted : (ts[txIdx]'txLt).1.committed = true
  rootLt : rootIdx < (ts[txIdx]'txLt).1.instructions.length
  ckpt : RecordedCheckpoint pool master
  preEq : ckpt.preState = ((ts[txIdx]'txLt).1.instructions[rootIdx]'rootLt).pre

/-- A checkpoint provenance witness lifts cleanly when appending a transaction to the end of `ts`. -/
private def CheckpointProvenance.weakenPrefix {pool master : solana_pubkey.Pubkey}
    {ts1 ts2 : List ObservedTransaction13}
    (p : CheckpointProvenance pool master ts1) :
    CheckpointProvenance pool master (ts1 ++ ts2) where
  txIdx := p.txIdx
  rootIdx := p.rootIdx
  txLt := Nat.lt_of_lt_of_le p.txLt (by simp)
  txCommitted := by simpa [List.getElem_append_left p.txLt] using p.txCommitted
  rootLt := by simpa [List.getElem_append_left p.txLt] using p.rootLt
  ckpt := p.ckpt
  preEq := by simpa [List.getElem_append_left p.txLt] using p.preEq

/-- Single-transaction multi-root induction over `Thread21`:
steps `CheckpointHistoryInv` across all root instructions in a committed transaction `t`,
collecting every newly recorded `AS8C` checkpoint (tagged with its `rootIdx`) and proving
that every `ASQ8` terminal targeting `masterBytes` accepts an anchor `(root, seq)` from
an **earlier** checkpoint (either from prior transactions `hist0`, or from a strictly earlier
root `j₀ < j` in the same transaction!). -/
theorem thread21_checkpoint_root_invariant
    (pool token system master : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (hMasterBytes : solana_pubkey.Pubkey.to_bytes master = .ok masterBytes)
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (createExecute : SignedCopyOneSemantics)
    (createBoundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne createExecute)
    (createMeta : AspisContracts.SdkInstructionBuilders.createWithSeedWritable)
    (allocateMeta : AspisContracts.SdkInstructionBuilders.allocateWithSeedWritable)
    (assignMeta : AspisContracts.SdkInstructionBuilders.assignWithSeedWritable)
    (transferMeta : AspisContracts.SdkInstructionBuilders.transferWritable)
    (invoke : InvocationSemantics)
    (verifierBoundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData invoke)
    (boxFromVec : BoxArrayFromVec8 aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1)
    (cellBytes : PoolCellBytes)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (cellLamports : PoolCellLamports)
    (lamportsCarried : PoolLamportsCarried cellLamports)
    (builders : SystemBuilders12)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
    (hPoolNeTok : pool ≠ token)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (lamportPost : AspisRefine.NativeSol.TransferLamportsPostState)
    (ownerRow : PoolCpiOwnerWriteRow pool u s v)
    (zeroAssign : ForeignZeroAssignCpi pool u s v)
    (unsignedFrame : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame u)
    (signedFrame : AspisContracts.RuntimeCpi.poolInvokeSignedFrame s)
    (createFrame : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneFrame createExecute s)
    (verifierFrame : AspisContracts.RuntimeCpi.poolInvokeFrame invoke v)
    (writeData : AspisContracts.AccountWriteBoundary.poolWriteData w)
    (writeFrame : AspisContracts.AccountWriteBoundary.poolFrame12 w)
    (lamportBoundary : AspisContracts.AccountWriteBoundary.transferLamportsPoolFnV2 lamportPost)
    (rs : List Execution21) (entrySt afterSt : PhysicalAccountState)
    (hThread : Thread21 rs entrySt afterSt)
    (hRoots : ∀ r ∈ rs, RootClassF16 pool cellBytes cellLamports u s v w lamportPost r)
    (hist0 : List (RecordedCheckpoint pool master))
    (hInv0 : CheckpointHistoryInv pool master masterBytes hist0 entrySt) :
    ∃ (added : List (Nat × RecordedCheckpoint pool master)),
      (∀ p ∈ added, ∃ hlt : p.1 < rs.length, p.2.preState = (rs[p.1]'hlt).pre) ∧
      CheckpointHistoryInv pool master masterBytes (added.map Prod.snd ++ hist0) afterSt ∧
      (∀ (j : Nat) (hj : j < rs.length)
        (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
        (slot : U64) (rent : solana_rent.Rent) (r0 r1 : Unit) (log : List (Entry Unit))
        (inputs : pair_forest.TerminalInputsV1),
        (rs[j]'hj).RootSuccess →
        run solana pool accounts data slot rent r0 [] = .ok ((.Ok (), r1), log) →
        EntryOwner8 accounts (rs[j]'hj).pre →
        AspisContracts.EntryData cellBytes accounts (rs[j]'hj) →
        pair_forest.load_terminal_inputs_v1 pool accounts data = .ok (.Ok inputs) →
        terminalPoolBytes inputs.request = masterBytes →
        (∃ rec ∈ hist0, rec.globalRoot = terminalAnchorRoot inputs.request ∧
            rec.checkpointSeq = terminalAnchorSeq inputs.request) ∨
        (∃ p ∈ added, p.1 < j ∧ p.2.globalRoot = terminalAnchorRoot inputs.request ∧
            p.2.checkpointSeq = terminalAnchorSeq inputs.request)) := by
  induction hThread generalizing hist0 with
  | nil st =>
    refine ⟨[], fun _ h => False.elim (List.not_mem_nil h), hInv0, ?_⟩
    intro j hj; simp at hj
  | cons r rest b a link hTail ih =>
    have hInvR : CheckpointHistoryInv pool master masterBytes hist0 r.pre := by
      rw [link]; exact hInv0
    have hClassR := hRoots r List.mem_cons_self
    -- Step across single root `r`
    have hStepR : ∃ (extra : List (RecordedCheckpoint pool master)),
        (∀ rec ∈ extra, rec.preState = r.pre) ∧
        CheckpointHistoryInv pool master masterBytes (extra ++ hist0) r.post := by
      cases hClassR with
      | nonPoolRoot ix infos sg b' a' ok body hNe hAll hEp hAtom hZero hGate =>
        exact ⟨[], fun _ h => False.elim (List.not_mem_nil h),
          by simpa only [Execution21.post, List.nil_append, hAll.1, ↓reduceIte] using
            nonPool_preserves_checkpoint_history pool master masterBytes ix infos sg b' a' ok body
              hNe hAll hEp hAtom hZero hGate hist0 hInvR⟩
      | poolRoot env _ hSucc hEp _ =>
        have hSrc := poolRootSourceF16_of_entrypoint env pool eqRow clone metas createExecute createBoundary
          createMeta allocateMeta assignMeta transferMeta invoke verifierBoundary
          u s v w lamportPost unsignedFrame signedFrame createFrame verifierFrame
          writeData lamportBoundary cellBytes cellLamports lamportsCarried r hEp
        cases hSrc with
        | «initialize» ix infos _ _ _ _ _ _ _ rent _ r0 r1 log hT hF hB hEO hED =>
          exact ⟨[], fun _ h => False.elim (List.not_mem_nil h),
            initialize_preserves_checkpoint_history pool token system master masterBytes eqRow
              builders systemId tokenId hPoolNeSys hPoolNeTok u s v w ownerRow zeroAssign writeData writeFrame r hSucc
              infos ix.data.slice rent r0 r1 log hT hF hB hist0 hInvR⟩
        | checkpoint ix infos _ _ _ _ _ _ _ rent _ r0 r1 log hT hF hB hEO hED =>
          exact checkpoint_step_checkpoint_history pool system master masterBytes hMasterBytes eqRow bytesRow
            boxFromVec cellBytes carried builders hPoolNeSys u s v w ownerRow zeroAssign writeData writeFrame
            r hSucc infos ix.data.slice rent r0 r1 log hT hF hB hEO hED hist0 hInvR
        | deposit ix infos _ _ _ _ _ _ _ rent _ r0 r1 log hT hF hB hEO hED =>
          exact ⟨[], fun _ h => False.elim (List.not_mem_nil h),
            deposit_preserves_checkpoint_history pool token system master masterBytes eqRow cellBytes carried
              builders systemId tokenId hPoolNeSys hPoolNeTok u s v w ownerRow zeroAssign writeData writeFrame
              r hSucc infos ix.data.slice rent r0 r1 log hT hF hB hEO hED hist0 hInvR⟩
        | terminal ix infos _ _ _ _ _ _ _ clock rent _ _ r0 r1 log hT hF hB hEO hED =>
          exact ⟨[], fun _ h => False.elim (List.not_mem_nil h),
            (terminal_step_checkpoint_history pool token system master masterBytes eqRow clone metas invoke
              verifierBoundary cellBytes carried builders tokenId hPoolNeSys hPoolNeTok u s v w ownerRow
              zeroAssign verifierFrame writeData writeFrame r hSucc infos ix.data.slice clock.slot rent r0 r1 log hT hF
              hB hEO hED hist0 hInvR).2⟩
    obtain ⟨extra, hExtraPre, hInvAfterR⟩ := hStepR
    obtain ⟨addedTail, hAddedTailPre, hInvAfterAll, hTailTerm⟩ :=
      ih (fun x hx => hRoots x (List.mem_cons_of_mem r hx)) (extra ++ hist0) hInvAfterR
    let added : List (Nat × RecordedCheckpoint pool master) :=
      addedTail.map (fun p => (p.1 + 1, p.2)) ++ extra.map (fun rec => (0, rec))
    refine ⟨added, ?_, ?_, ?_⟩
    · intro p hp
      simp only [added, List.mem_append, List.mem_map] at hp
      rcases hp with ⟨q, hq, rfl⟩ | ⟨rec, hrec, rfl⟩
      · obtain ⟨hlt, hpre⟩ := hAddedTailPre q hq
        exact ⟨Nat.succ_lt_succ hlt, by simpa using hpre⟩
      · exact ⟨Nat.zero_lt_succ _, by simpa using hExtraPre rec hrec⟩
    · have hMapEq : added.map Prod.snd ++ hist0 = addedTail.map Prod.snd ++ (extra ++ hist0) := by
        simp [added, List.map_append, List.map_map, Function.comp_def, List.append_assoc]
      rw [hMapEq]; exact hInvAfterAll
    · intro j hj accounts data slot rent r0 r1 log inputs hSuccR hRunR hEO hED hLoad hTarget
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero] at hEO hED
        obtain ⟨ma, ca, _, _, _, hCkDec, hRootEq, hSeqEq⟩ :=
          terminal_load_anchor_extract eqRow cellBytes carried r pool accounts data hEO hED inputs hLoad
        rw [hTarget] at hCkDec
        obtain ⟨rec, hMem, hR, hS⟩ := hInvR ca.key inputs.checkpoint hCkDec
        exact Or.inl ⟨rec, hMem, hR.trans hRootEq, hS.trans hSeqEq⟩
      | succ j' =>
        have hj' : j' < rest.length := Nat.lt_of_succ_lt_succ hj
        simp only [List.getElem_cons_succ] at hSuccR hEO hED
        rcases hTailTerm j' hj' accounts data slot rent r0 r1 log inputs hSuccR hRunR hEO hED hLoad hTarget with
          ⟨rec, hMem, hR, hS⟩ | ⟨q, hq, hqLt, hR, hS⟩
        · rw [List.mem_append] at hMem
          rcases hMem with hEx | hOld
          · exact Or.inr ⟨(0, rec), List.mem_append_right _ (List.mem_map.mpr ⟨rec, hEx, rfl⟩),
              Nat.zero_lt_succ j', hR, hS⟩
          · exact Or.inl ⟨rec, hOld, hR, hS⟩
        · exact Or.inr ⟨(q.1 + 1, q.2), List.mem_append_left _ (List.mem_map.mpr ⟨q, hq, rfl⟩),
            Nat.succ_lt_succ hqLt, hR, hS⟩

/-- **HEADLINE 1 (`checkpoint_root_sequence_invariant`) — M-F1-6 Part (1) (ROOTS)**:
Over any committed transaction sequence `Transactions13 ts before after` starting from a pre-init
state `PreInitNoCheckpoints pool masterBytes before` where every transaction satisfies `TxClassF16`
(with Pool roots going through per-invocation `processAt7 env` and ADOPTED `RuntimeFaithfulPool33 env`
via `PoolRootEntrypointF16 env`, discharging `PoolRootSourceF16 env` via
`processAt7_dispatch_faithful_f16` and `run32_to_run30_data_owner`, covering `AS8I` `initialize`,
`AS8C` `checkpoint`, `AS8D` `deposit`, `ASQ8` `terminal` for BOTH `PrivateTransfer` and `Withdrawal`
and BOTH SPL and native SOL, arbitrary non-Pool roots with adopted per-invocation
`RuntimePoolNestedOutcome15At7`, and failed/rolled-back transactions):

For EVERY committed transaction `ts[i]` and EVERY successful terminal instruction `ts[i].instructions[j]`
targeting `masterBytes`, the accepted `(anchor_root, anchor_sequence)` equals `(rec.globalRoot, rec.checkpointSeq)`
of an **earlier** committed `AS8C` checkpoint execution at `(i₀, j₀)` strictly before `(i, j)` in the
sequence (`i₀ < i ∨ (i₀ = i ∧ j₀ < j)`), where `rec.preState = ts[i₀].instructions[j₀].pre`,
all 8 lanes `rec.laneKeys k` decoded on-chain as Pool-owned `ASL8` accounts `(rec.laneStates k)` in
`rec.preState`, and `pool_v1_pair_forest_global_root_v1 (arrayOfFin8 (fun k => (rec.laneStates k).tree.root)) = .ok rec.globalRoot`. -/
theorem checkpoint_root_sequence_invariant
    (pool token system master : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (hMasterBytes : solana_pubkey.Pubkey.to_bytes master = .ok masterBytes)
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (createExecute : SignedCopyOneSemantics)
    (createBoundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne createExecute)
    (createMeta : AspisContracts.SdkInstructionBuilders.createWithSeedWritable)
    (allocateMeta : AspisContracts.SdkInstructionBuilders.allocateWithSeedWritable)
    (assignMeta : AspisContracts.SdkInstructionBuilders.assignWithSeedWritable)
    (transferMeta : AspisContracts.SdkInstructionBuilders.transferWritable)
    (invoke : InvocationSemantics)
    (verifierBoundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData invoke)
    (boxFromVec : BoxArrayFromVec8 aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1)
    (cellBytes : PoolCellBytes)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (cellLamports : PoolCellLamports)
    (lamportsCarried : PoolLamportsCarried cellLamports)
    (builders : SystemBuilders12)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
    (hPoolNeTok : pool ≠ token)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (lamportPost : AspisRefine.NativeSol.TransferLamportsPostState)
    (ownerRow : PoolCpiOwnerWriteRow pool u s v)
    (zeroAssign : ForeignZeroAssignCpi pool u s v)
    (unsignedFrame : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame u)
    (signedFrame : AspisContracts.RuntimeCpi.poolInvokeSignedFrame s)
    (createFrame : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneFrame createExecute s)
    (verifierFrame : AspisContracts.RuntimeCpi.poolInvokeFrame invoke v)
    (writeData : AspisContracts.AccountWriteBoundary.poolWriteData w)
    (writeFrame : AspisContracts.AccountWriteBoundary.poolFrame12 w)
    (lamportBoundary : AspisContracts.AccountWriteBoundary.transferLamportsPoolFnV2 lamportPost)
    (ts : List ObservedTransaction13) (before after : PhysicalAccountState)
    (hSeq : Transactions13 ts before after)
    (hNoPre : PreInitNoCheckpoints pool masterBytes before)
    (hClass : ∀ t ∈ ts, TxClassF16 pool system cellBytes cellLamports u s v w lamportPost t) :
    ∀ (i : Nat) (hi : i < ts.length),
      (ts[i]'hi).1.committed = true →
      ∀ (j : Nat) (hj : j < (ts[i]'hi).1.instructions.length)
        (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
        (slot : U64) (rent : solana_rent.Rent) (r0 r1 : Unit) (log : List (Entry Unit))
        (inputs : pair_forest.TerminalInputsV1),
        ((ts[i]'hi).1.instructions[j]'hj).RootSuccess →
        run solana pool accounts data slot rent r0 [] = .ok ((.Ok (), r1), log) →
        EntryOwner8 accounts ((ts[i]'hi).1.instructions[j]'hj).pre →
        AspisContracts.EntryData cellBytes accounts ((ts[i]'hi).1.instructions[j]'hj) →
        pair_forest.load_terminal_inputs_v1 pool accounts data = .ok (.Ok inputs) →
        terminalPoolBytes inputs.request = masterBytes →
        ∃ (prov : CheckpointProvenance pool master ts),
          (prov.txIdx < i ∨ (prov.txIdx = i ∧ prov.rootIdx < j)) ∧
          prov.ckpt.globalRoot = terminalAnchorRoot inputs.request ∧
          prov.ckpt.checkpointSeq = terminalAnchorSeq inputs.request := by
  -- Prove the stronger inductive statement carrying `hist : List (CheckpointProvenance pool master ts)`
  have hAux : ∀ (ts' : List ObservedTransaction13) (b a : PhysicalAccountState),
      Transactions13 ts' b a →
      PreInitNoCheckpoints pool masterBytes b →
      (∀ t ∈ ts', TxClassF16 pool system cellBytes cellLamports u s v w lamportPost t) →
      ∃ (hist : List (CheckpointProvenance pool master ts')),
        CheckpointHistoryInv pool master masterBytes (hist.map CheckpointProvenance.ckpt) a ∧
        ∀ (i : Nat) (hi : i < ts'.length),
          (ts'[i]'hi).1.committed = true →
          ∀ (j : Nat) (hj : j < (ts'[i]'hi).1.instructions.length)
            (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
            (slot : U64) (rent : solana_rent.Rent) (r0 r1 : Unit) (log : List (Entry Unit))
            (inputs : pair_forest.TerminalInputsV1),
            ((ts'[i]'hi).1.instructions[j]'hj).RootSuccess →
            run solana pool accounts data slot rent r0 [] = .ok ((.Ok (), r1), log) →
            EntryOwner8 accounts ((ts'[i]'hi).1.instructions[j]'hj).pre →
            AspisContracts.EntryData cellBytes accounts ((ts'[i]'hi).1.instructions[j]'hj) →
            pair_forest.load_terminal_inputs_v1 pool accounts data = .ok (.Ok inputs) →
            terminalPoolBytes inputs.request = masterBytes →
            ∃ (prov : CheckpointProvenance pool master ts'),
              (prov.txIdx < i ∨ (prov.txIdx = i ∧ prov.rootIdx < j)) ∧
              prov.ckpt.globalRoot = terminalAnchorRoot inputs.request ∧
              prov.ckpt.checkpointSeq = terminalAnchorSeq inputs.request := by
    intro ts' b a hS hNP hC
    -- Induct on `ts'` from the back (`List.reverseRecOn`) so prefix indices stay invariant!
    induction ts' using List.reverseRecOn generalizing a with
    | nil =>
      have hEq : b = a := hS
      subst hEq
      refine ⟨[], fun k ck hDec => False.elim (hNP k ck hDec), fun i hi => by simp at hi⟩
    | append_singleton pref tx ih =>
      -- Split `Transactions13 (pref ++ [tx]) b a` into `Transactions13 pref b mid` and `tx`
      have hSplit : ∃ mid, Transactions13 pref b mid ∧ tx.1.before = mid ∧ tx.1.after = a := by
        clear ih hC hNP
        induction pref generalizing b with
        | nil =>
          simp only [List.nil_append, Transactions13] at hS ⊢
          exact ⟨b, rfl, hS.1, hS.2⟩
        | cons x xs ihP =>
          simp only [List.cons_append, Transactions13] at hS ⊢
          obtain ⟨mid, hRest, hTxPre, hTxOut⟩ := ihP x.1.after hS.2
          exact ⟨mid, ⟨hS.1, hRest⟩, hTxPre, hTxOut⟩
      obtain ⟨mid, hPrefSeq, hTxBefore, hTxAfter⟩ := hSplit
      obtain ⟨histPref, hInvMid, hPrefTerm⟩ := ih mid hPrefSeq
        (fun t ht => hC t (List.mem_append_left _ ht))
      have hPoolNeSys0 : pool ≠ system := hPoolNeSys system systemId
      have hTxClass := hC tx (List.mem_append_right _ List.mem_cons_self)
      cases hTxClass with
      | failed hFailed hRow =>
        have hOutEq : tx.1.after = tx.1.rolledBack := by
          simp [Transaction21.after, hFailed]
        have hInvA : CheckpointHistoryInv pool master masterBytes (histPref.map CheckpointProvenance.ckpt) a := by
          rw [← hTxAfter, hOutEq]
          exact failed_preserves_checkpoint_history pool system master masterBytes hPoolNeSys0 tx.1 hRow _
            (by rw [hTxBefore]; exact hInvMid)
        refine ⟨histPref.map CheckpointProvenance.weakenPrefix, ?_, ?_⟩
        · simpa [List.map_map, Function.comp_def, CheckpointProvenance.weakenPrefix] using hInvA
        · intro i hi hComm j hj accounts data slot rent r0 r1 log inputs hSucc hRun hEO hED hLoad hTgt
          by_cases hLt : i < pref.length
          · simp only [List.getElem_append_left hLt] at hComm hSucc hEO hED
            obtain ⟨prov, hOrd, hR, hS'⟩ :=
              hPrefTerm i hLt hComm j (by simpa [List.getElem_append_left hLt] using hj)
                accounts data slot rent r0 r1 log inputs hSucc hRun hEO hED hLoad hTgt
            exact ⟨prov.weakenPrefix, hOrd, hR, hS'⟩
          · have hEqI : i = pref.length := by simp at hi; omega
            subst hEqI
            simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero] at hComm
            exact False.elim (Bool.noConfusion (hFailed.symm.trans hComm))
      | committed hCommitted hPreprocess hThread hRoots =>
        have hInvEntry : CheckpointHistoryInv pool master masterBytes (histPref.map CheckpointProvenance.ckpt) tx.1.entry :=
          preprocess_preserves_checkpoint_history pool system master masterBytes hPoolNeSys0 tx.1 hPreprocess _
            (by rw [hTxBefore]; exact hInvMid)
        obtain ⟨added, hAddedPre, hInvAfter, hTxTerm⟩ :=
          thread21_checkpoint_root_invariant pool token system master masterBytes hMasterBytes eqRow bytesRow
            clone metas createExecute createBoundary createMeta allocateMeta assignMeta transferMeta
            invoke verifierBoundary boxFromVec cellBytes carried cellLamports lamportsCarried builders
            systemId tokenId hPoolNeSys hPoolNeTok u s v w lamportPost ownerRow zeroAssign
            unsignedFrame signedFrame createFrame verifierFrame writeData writeFrame lamportBoundary
            tx.1.instructions tx.1.entry tx.1.after hThread hRoots
            (histPref.map CheckpointProvenance.ckpt) hInvEntry
        -- Pack each `(j0, rec) ∈ added` into a `CheckpointProvenance` at `txIdx = pref.length`!
        let newProvs : List (CheckpointProvenance pool master (pref ++ [tx])) :=
          added.attach.map (fun ⟨p, hp⟩ =>
            let hlt := (hAddedPre p hp).1
            { txIdx := pref.length
              rootIdx := p.1
              txLt := by simp
              txCommitted := by simp [hCommitted]
              rootLt := by simpa using hlt
              ckpt := p.2
              preEq := by simpa using (hAddedPre p hp).2 })
        refine ⟨newProvs ++ histPref.map CheckpointProvenance.weakenPrefix, ?_, ?_⟩
        · have hRecMap : (newProvs ++ histPref.map CheckpointProvenance.weakenPrefix).map CheckpointProvenance.ckpt =
              added.map Prod.snd ++ histPref.map CheckpointProvenance.ckpt := by
            simp only [List.map_append, newProvs, List.map_map, Function.comp_def, CheckpointProvenance.weakenPrefix]
            congr 1
            have : ∀ l : List (Nat × RecordedCheckpoint pool master),
                (l.attach.map fun x => x.1.2) = l.map Prod.snd := by
              intro l; induction l with | nil => rfl | cons x xs ihL => simp [List.map_map, Function.comp_def, ihL]
            exact this added
          rw [hRecMap, ← hTxAfter]
          exact hInvAfter
        · intro i hi hComm j hj accounts data slot rent r0 r1 log inputs hSucc hRun hEO hED hLoad hTgt
          by_cases hLt : i < pref.length
          · simp only [List.getElem_append_left hLt] at hComm hSucc hEO hED
            obtain ⟨prov, hOrd, hR, hS'⟩ :=
              hPrefTerm i hLt hComm j (by simpa [List.getElem_append_left hLt] using hj)
                accounts data slot rent r0 r1 log inputs hSucc hRun hEO hED hLoad hTgt
            exact ⟨prov.weakenPrefix, hOrd, hR, hS'⟩
          · have hEqI : i = pref.length := by simp at hi; omega
            subst hEqI
            have hj' : j < tx.1.instructions.length := by simpa using hj
            simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero] at hSucc hEO hED
            rcases hTxTerm j hj' accounts data slot rent r0 r1 log inputs hSucc hRun hEO hED hLoad hTgt with
              ⟨rec, hMem, hR, hS'⟩ | ⟨p, hp, hpLt, hR, hS'⟩
            · obtain ⟨prov, hProvMem, rfl⟩ := List.mem_map.mp hMem
              exact ⟨prov.weakenPrefix, Or.inl prov.txLt, hR, hS'⟩
            · refine ⟨{ txIdx := pref.length
                        rootIdx := p.1
                        txLt := by simp
                        txCommitted := by simp [hCommitted]
                        rootLt := by simpa using (hAddedPre p hp).1
                        ckpt := p.2
                        preEq := by simpa using (hAddedPre p hp).2 },
                Or.inr ⟨rfl, hpLt⟩, hR, hS'⟩
  obtain ⟨_, _, hGoal⟩ := hAux ts before after hSeq hNoPre hClass
  exact hGoal

/-- **Corollary (`checkpoint_root_sequence_invariant_from_initialize`)**:
Explicitly instantiated for a transaction sequence `initTx :: rest` starting from a pre-init
state `PreInitNoCheckpoints pool masterBytes before` whose first transaction `initTx` is a
committed Pool transaction (`PoolRootEntrypointF16`) followed by arbitrary `TxClassF16` transactions `rest`. -/
theorem checkpoint_root_sequence_invariant_from_initialize
    (pool token system master : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (hMasterBytes : solana_pubkey.Pubkey.to_bytes master = .ok masterBytes)
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (createExecute : SignedCopyOneSemantics)
    (createBoundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne createExecute)
    (createMeta : AspisContracts.SdkInstructionBuilders.createWithSeedWritable)
    (allocateMeta : AspisContracts.SdkInstructionBuilders.allocateWithSeedWritable)
    (assignMeta : AspisContracts.SdkInstructionBuilders.assignWithSeedWritable)
    (transferMeta : AspisContracts.SdkInstructionBuilders.transferWritable)
    (invoke : InvocationSemantics)
    (verifierBoundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData invoke)
    (boxFromVec : BoxArrayFromVec8 aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1)
    (cellBytes : PoolCellBytes)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (cellLamports : PoolCellLamports)
    (lamportsCarried : PoolLamportsCarried cellLamports)
    (builders : SystemBuilders12)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
    (hPoolNeTok : pool ≠ token)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (lamportPost : AspisRefine.NativeSol.TransferLamportsPostState)
    (ownerRow : PoolCpiOwnerWriteRow pool u s v)
    (zeroAssign : ForeignZeroAssignCpi pool u s v)
    (unsignedFrame : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame u)
    (signedFrame : AspisContracts.RuntimeCpi.poolInvokeSignedFrame s)
    (createFrame : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneFrame createExecute s)
    (verifierFrame : AspisContracts.RuntimeCpi.poolInvokeFrame invoke v)
    (writeData : AspisContracts.AccountWriteBoundary.poolWriteData w)
    (writeFrame : AspisContracts.AccountWriteBoundary.poolFrame12 w)
    (lamportBoundary : AspisContracts.AccountWriteBoundary.transferLamportsPoolFnV2 lamportPost)
    (initTx : ObservedTransaction13) (rest : List ObservedTransaction13)
    (before after : PhysicalAccountState)
    (hSeq : Transactions13 (initTx :: rest) before after)
    (hNoPre : PreInitNoCheckpoints pool masterBytes before)
    (hInitCommitted : initTx.1.committed = true)
    (hInitPreprocess : AspisContracts.RUNTIME_CUSTODY21.preprocess13 system initTx.1)
    (hInitThread : Thread21 initTx.1.instructions initTx.1.entry initTx.1.after)
    (hInitRoot : ∀ r ∈ initTx.1.instructions,
      r.RootSuccess ∧
      ∃ env, PoolRootEntrypointF16 env pool cellBytes cellLamports u s v w lamportPost r)
    (hRestClass : ∀ t ∈ rest, TxClassF16 pool system cellBytes cellLamports u s v w lamportPost t) :
    ∀ (i : Nat) (hi : i < (initTx :: rest).length),
      ((initTx :: rest)[i]'hi).1.committed = true →
      ∀ (j : Nat) (hj : j < ((initTx :: rest)[i]'hi).1.instructions.length)
        (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
        (slot : U64) (rent : solana_rent.Rent) (r0 r1 : Unit) (log : List (Entry Unit))
        (inputs : pair_forest.TerminalInputsV1),
        (((initTx :: rest)[i]'hi).1.instructions[j]'hj).RootSuccess →
        run solana pool accounts data slot rent r0 [] = .ok ((.Ok (), r1), log) →
        EntryOwner8 accounts (((initTx :: rest)[i]'hi).1.instructions[j]'hj).pre →
        AspisContracts.EntryData cellBytes accounts (((initTx :: rest)[i]'hi).1.instructions[j]'hj) →
        pair_forest.load_terminal_inputs_v1 pool accounts data = .ok (.Ok inputs) →
        terminalPoolBytes inputs.request = masterBytes →
        ∃ (prov : CheckpointProvenance pool master (initTx :: rest)),
          (prov.txIdx < i ∨ (prov.txIdx = i ∧ prov.rootIdx < j)) ∧
          prov.ckpt.globalRoot = terminalAnchorRoot inputs.request ∧
          prov.ckpt.checkpointSeq = terminalAnchorSeq inputs.request := by
  apply checkpoint_root_sequence_invariant pool token system master masterBytes hMasterBytes
    eqRow bytesRow clone metas createExecute createBoundary createMeta allocateMeta assignMeta transferMeta
    invoke verifierBoundary boxFromVec cellBytes carried cellLamports lamportsCarried builders
    systemId tokenId hPoolNeSys hPoolNeTok u s v w lamportPost ownerRow zeroAssign
    unsignedFrame signedFrame createFrame verifierFrame writeData writeFrame lamportBoundary
    (initTx :: rest) before after hSeq hNoPre
  intro t ht
  rcases List.mem_cons.mp ht with rfl | hMem
  · exact TxClassF16P.committed hInitCommitted hInitPreprocess hInitThread (fun r hr => by
      obtain ⟨hSucc, env, hEp⟩ := hInitRoot r hr
      exact RootClassF16P.poolRoot env r hSucc hEp trivial)
  · exact hRestClass t hMem

end AspisE2E.CheckpointRoots
end
