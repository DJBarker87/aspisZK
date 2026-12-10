import PoolDoubleSpendSeq58V2
import AspisVaultEveryWrite6
import AspisStateWriteExclusion8
import AspisVaultPoolFold12
import AspisVaultTerminalConfig8
import AspisVaultTerminalToken8
import AspisPoolHashPageDecode3

/-!
S2 (`gm-dspreserve`): discharge `hPoolPreserve` for the double-spend sequence
induction over `TxClassFee58`.

TARGET LINE: release on main 61abe449c8f
(selection build/proofs/selection/SELECTION-RELEASE-20261208.tsv, 9,881 modules,
one environment); the Pool program's translation AspisX2 as selected there;
custody lane ("fund-v3"); adopted rows on main + `CandidateRuntimePoolOwnerWrite`
(adopted by owner 8 Dec ~21:04 UTC / soundness lead 21:10 UTC); NO other new
runtime row added.

What this module proves, each as its own named subgoal lemma:
- **Subgoal (i) — Marker-sized writes** (`subgoal_i_marker_sized_writes`):
  Across all four Pool handlers in `SourceLog` (`initialize`, `checkpoint`,
  `deposit`, `terminal`), every `Entry.WRITE` targets a key `a.key ≠ k` for
  every previously occupied 208-byte Pool-owned marker `k` (`OccupiedMarker`).
  In particular, any `Entry.WRITE` targeting a 208-byte Pool-owned account at
  `before` targets an unoccupied key (`¬ Occupied program before a.key`); in
  `terminal` (`ASQ8`), this is discharged from `prepare_has_classifier` +
  `classifier_excludes_occupied`. All other writes target master (≥384 B ≠ 208),
  lane (≥768 B ≠ 208), root-history page (8256 B ≠ 208 or fresh `¬ Occupied`),
  or fresh checkpoint / initialize PDAs (`¬ Occupied`).
- **Subgoal (ii) — Lamports** (`subgoal_ii_no_marker_lamport_debit`):
  Using `every_write_source` (`AspisVaultEveryWrite6`) and Subgoal (i), every
  direct `WRITE` frames `k` completely (`poolFrame12`, leaving `copied_lamports`
  unchanged); in SPL `TxClassFee58` (`deposit`, `withdrawal`, `withdrawalFee`,
  `checkpoint`), `transfer_lamports_v1` is never called (`is_native = false`);
  and every CPI (`.pool c`, `.verifier c`) targets `system`, `token`, or is the
  read-only verifier CPI (`verifier_fold`), so by the ADOPTED runtime row
  `CandidateRuntimePoolOwnerWrite` (lamport clause: a non-owner may only
  credit), `(post k).copied_lamports ≥ (pre k).copied_lamports`.
- **Subgoal (iii) — Owner changes** (`subgoal_iii_no_marker_owner_change_atom`,
  `subgoal_iii_no_marker_owner_change_log`):
  At the runtime atom level (all constructors of `TxClassFee58`), nonzero data
  (`page_bytes_are_zero = .ok false`) implies `∃ x ∈ data, x ≠ 0#u8`, so
  `OwnerRow44` (`RuntimeOwnerChange8`) forbids any owner change on an occupied
  marker (`owner_kept_nonzero44`). At the Pool CPI level, all `assign` /
  `assign_with_seed` CPIs target `system ≠ pool` and cannot reassign any
  Pool-owned account.
- **Assembly** (`fold_preserves_occupied_marker`, `hPoolPreserve_discharged`):
  Assembles S2 preservation of `OccupiedMarker` (and lamports non-decrease)
  across `CommittedPoolTx58` (`kind`, `feeKind`, `checkpoint`), reducing
  `hPoolPreserve` to the named faithfulness rows (`RuntimeFaithful31` /
  `FaithfulLogs6` for deposit and checkpoint roots), adopted `SystemBuilders12`,
  adopted `poolFrame12`, and adopted `CandidateRuntimePoolOwnerWrite`.
- **Headline theorem** (`pool_sequence_no_double_spend_fee58_v3`):
  Restates `pool_sequence_no_double_spend_fee58_v2` with `hPoolPreserve`
  discharged.
-/

set_option autoImplicit false
noncomputable section

namespace AspisSequenceInvariants.PoolPreserve58

open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool AspisRefine.Payment
open AspisRefine.State AspisRefine.State.RawMarker8 AspisRefine.State.MarkerSize32 AspisRefine.State.MarkerFold33
open AspisRefine.State.Log5 AspisRefine.State.Runtime6 AspisRefine.State.Fold8
open AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30 AspisRefine.Pool.Faithful31
open AspisRefine.Pool.VaultConfig AspisRefine.Pool.VaultConfig.Write6
open AspisRefine.Pool.VaultConfig.Handlers12 AspisRefine.Pool.VaultConfig.Prefix8
open AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.BorrowFix4 AspisRefine.BorrowFix10 AspisRefine.BorrowFix18 AspisRefine.BorrowFix41 AspisRefine.BorrowFix43 AspisRefine.BorrowFix44
open AspisRefine.BorrowFix45 AspisRefine.BorrowFix49 AspisRefine.BorrowFix51
open AspisRefine.BorrowFix58 AspisRefine.BorrowFix24 AspisRefine.BorrowFix26
open AspisRefine.BorrowFix29 AspisRefine.BorrowFix34 AspisRefine.BorrowFix40G
open AspisRefine.BorrowFix40R
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Trace6 AspisRefine.PoolHash3
open AspisRefine.Fee27 AspisRefine.FeeL1
open AspisSequenceInvariants AspisSequenceInvariants.PoolSeq58 AspisSequenceInvariants.PoolSeq58V2
open AspisSequenceInvariants.CarriedBorrow
open AspisRefine.Pool.Combined32 AspisRefine.Pool.Faithful32 AspisSequenceInvariants.NativeBounds32

attribute [local instance] Classical.propDecidable

local notation "solana" =>
  processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-! ### Part 1: Marker Predicate and Adopted Runtime Ownership Row -/

/-- A 208-byte Pool-owned account with nonzero data (an occupied nullifier marker).
Refines `Occupied` by recording the 208-byte marker size so that non-marker
Pool accounts (master 384 B, lane 768 B, root-history page 8256 B) are disjoint
by size alone. -/
def OccupiedMarker (program : solana_pubkey.Pubkey) (state : PhysicalAccountState)
    (key : solana_pubkey.Pubkey) : Prop :=
  Occupied program state key ∧ (state key).copied_data.deref.val.length = 208

theorem occupiedMarker_occupied {program : solana_pubkey.Pubkey}
    {state : PhysicalAccountState} {key : solana_pubkey.Pubkey}
    (h : OccupiedMarker program state key) : Occupied program state key :=
  h.1

/-- ADOPTED Solana runtime ownership rule (`CandidateRuntimePoolOwnerWrite`,
adopted by owner 8 Dec ~21:04 UTC; full text per soundness lead 21:10 UTC):
*"for any execution atom of a program `cur != pool` and any key `k` with
`(b k).copied_owner = pool`: the data is unchanged, the owner is unchanged,
AND the lamports do not decrease (a non-owner may only credit)."*
Projected onto the three CPI post-state primitives `(u, s, v)` of `fold`. -/
def PoolCpiOwnerWriteRow (pool : solana_pubkey.Pubkey)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) : Prop :=
  ∀ ix before key, (before key).copied_owner = pool → ix.program_id ≠ pool →
    (∀ infos,
      (u ix infos before key).copied_data = (before key).copied_data ∧
      (u ix infos before key).copied_owner = (before key).copied_owner ∧
      (before key).copied_lamports.val ≤ (u ix infos before key).copied_lamports.val) ∧
    (∀ infos seeds,
      (s ix infos seeds before key).copied_data = (before key).copied_data ∧
      (s ix infos seeds before key).copied_owner = (before key).copied_owner ∧
      (before key).copied_lamports.val ≤ (s ix infos seeds before key).copied_lamports.val) ∧
    (∀ infos,
      (v ix infos before key).copied_data = (before key).copied_data ∧
      (v ix infos before key).copied_owner = (before key).copied_owner ∧
      (before key).copied_lamports.val ≤ (v ix infos before key).copied_lamports.val)

theorem occupiedMarker_iff_preprocess
    (pool sys : solana_pubkey.Pubkey) (tx : Transaction21) (k : solana_pubkey.Pubkey)
    (hPre : AspisContracts.RUNTIME_CUSTODY21.preprocess13 sys tx)
    (hNe : pool ≠ sys) :
    OccupiedMarker pool tx.before k ↔ OccupiedMarker pool tx.entry k := by
  obtain ⟨hOwn, hData | hSys⟩ := hPre.2 k
  · constructor
    · rintro ⟨hOcc, hLen⟩
      exact ⟨(occupied_iff_preprocess pool sys tx k hPre hNe).mp hOcc, by rw [hData]; exact hLen⟩
    · rintro ⟨hOcc, hLen⟩
      exact ⟨(occupied_iff_preprocess pool sys tx k hPre hNe).mpr hOcc, by rw [← hData]; exact hLen⟩
  · constructor
    · rintro ⟨hOcc, _⟩
      exact False.elim (hNe (hOcc.1.symm.trans hSys))
    · rintro ⟨hOcc, _⟩
      exact False.elim (hNe (hOcc.1.symm.trans (hOwn.trans hSys)))

theorem failed_preserves_occupiedMarker
    (pool sys : solana_pubkey.Pubkey) (tx : Transaction21)
    (hRow : FailedTransactionRow43 sys tx)
    (hFail : tx.committed = false)
    (hNe : pool ≠ sys) (k : solana_pubkey.Pubkey)
    (hOcc : OccupiedMarker pool tx.before k) :
    OccupiedMarker pool tx.after k := by
  have hAfter : tx.after = tx.rolledBack := by simp [Transaction21.after, hFail]
  have hNe' : (tx.before k).copied_owner ≠ sys := by rw [hOcc.1.1]; exact hNe
  have hDataEq : (tx.rolledBack k).copied_data = (tx.before k).copied_data :=
    failed_vault_data43 sys k tx hRow hNe'
  have hOccAfter : Occupied pool tx.after k :=
    failed_preserves_occupied pool sys tx k hFail hRow hNe hOcc.1
  refine ⟨hOccAfter, ?_⟩
  rw [hAfter, hDataEq]
  exact hOcc.2

/-! ### Part 2: Subgoal (i) — Marker-Sized Writes -/

theorem validate_root_page_bytes_len
    (data : Slice U8) (expected_pool : solana_pubkey.Pubkey) (expected_page : U64)
    (hdr : history.RootPageHeaderV1)
    (h : history.validate_root_page_bytes data expected_pool expected_page = .ok (.Ok hdr)) :
    data.val.length = 8256 := by
  unfold history.validate_root_page_bytes at h
  rw [AspisRefine.PoolHash3.page_size3] at h
  simp only [bind_ok] at h
  by_cases hEq : Slice.len data = 8256#usize
  · have := congrArg UScalar.val hEq
    simpa [Slice.len] using this
  · have hNe : (Slice.len data != 8256#usize) = true := by simp [hEq]
    rw [hNe] at h
    simp only [ite_true] at h
    trace_steps h

theorem validate_lane_current_page_len
    (cellBytes : PoolCellBytes)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (before : PhysicalAccountState)
    (program : solana_pubkey.Pubkey) (laneAccount page : solana_account_info.AccountInfo)
    (hCell : cellBytes page.data = (before page.key).copied_data.deref)
    (lane : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1)
    (writable : Bool) (hint : Option U8) (hdr : history.RootPageHeaderV1)
    (h : pair_forest.validate_lane_current_page program laneAccount page lane writable hint =
      .ok (.Ok hdr)) :
    (before page.key).copied_data.deref.val.length = 8256 := by
  unfold pair_forest.validate_lane_current_page at h
  trace_steps h
  all_goals
    have hBytes := (carried page _ _ _ (by assumption) (by assumption)).trans hCell
    have hLen := validate_root_page_bytes_len _ _ _ _ (by assumption)
    rw [hBytes] at hLen
    exact hLen

theorem account_is_zeroed_program_page_not_occupied
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (cellBytes : PoolCellBytes)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (before : PhysicalAccountState)
    (program : solana_pubkey.Pubkey) (page : solana_account_info.AccountInfo)
    (hCell : cellBytes page.data = (before page.key).copied_data.deref)
    (h : pair_forest.account_is_zeroed_program_page page program = .ok (.Ok true)) :
    ¬ Occupied program before page.key := by
  rintro ⟨_, hNonzero⟩
  unfold pair_forest.account_is_zeroed_program_page at h
  obtain ⟨b, _, h⟩ := bind_ok_inv _ _ _ h
  cases b
  · simp only [Bool.false_eq_true, ite_false] at h
    obtain ⟨i, _, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨i1, _, h⟩ := bind_ok_inv _ _ _ h
    by_cases hEq : i = i1
    · subst hEq
      simp only [bne_self_eq_false, Bool.false_eq_true, ite_false] at h
      obtain ⟨⟨r, back⟩, hBorr, h⟩ := bind_ok_inv _ _ _ h
      cases r with
      | Err e =>
        have hBad := Result.ok_injective h
        cases hBad
      | Ok data =>
        obtain ⟨s, hDeref, h⟩ := bind_ok_inv _ _ _ h
        obtain ⟨b1, hZero, h⟩ := bind_ok_inv _ _ _ h
        have hb1 : b1 = true := core.result.Result.Ok.inj (Result.ok_injective h)
        subst hb1
        have hBytes := (carried page data back s hBorr hDeref).trans hCell
        rw [hBytes] at hZero
        exact Bool.noConfusion (Result.ok_injective (hZero.symm.trans hNonzero))
    · have hNe : (i != i1) = true := bne_iff_ne.mpr hEq
      rw [hNe] at h
      simp only [ite_true] at h
      exact Bool.noConfusion (core.result.Result.Ok.inj (Result.ok_injective h))
  · simp only [ite_true] at h
    exact Bool.noConfusion (core.result.Result.Ok.inj (Result.ok_injective h))

private theorem lane_bytes_const_eq :
    aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_ACCOUNT_BYTES = .ok 768#usize := by
  rw [aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_ACCOUNT_BYTES,
    aspis_statement.pool_v1.incremental_merkle.POOL_V1_TREE_STATE_ACCOUNT_BYTES,
    aspis_statement.pool_v1.incremental_merkle.POOL_V1_TREE_STATE_HEADER_BYTES,
    aspis_statement.pool_v1.format.POOL_V1_TREE_DEPTH,
    aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_HEADER_BYTES]
  rw [AspisRefine.Parser.usize_mul_result 32#usize 20#usize 640#usize (by decide)]
  simp only [bind_ok]
  rw [AspisRefine.Parser.usize_add_result 48#usize 640#usize 688#usize (by decide)]
  simp only [bind_ok]
  exact AspisRefine.Parser.usize_add_result 80#usize 688#usize 768#usize (by decide)

private theorem plain_bind_inv {R α β : Type} {m : Result α} {f : α → Trace R β}
    {s : List (Entry R)} {res : β × List (Entry R)}
    (h : StateT.bind (plain m) f s = .ok res) :
    ∃ a, m = .ok a ∧ f a s = .ok res := by
  unfold StateT.bind plain at h
  obtain ⟨⟨a, s'⟩, hm, hf⟩ := bind_ok_inv _ _ _ h
  obtain ⟨a', hm', heq⟩ := bind_ok_inv _ _ _ hm
  have hp := Result.ok_injective heq
  cases hp
  exact ⟨a, hm', hf⟩

theorem depositWrites_lane_len {R : Type}
    (accounts : Slice solana_account_info.AccountInfo)
    (writable : Usize) (created : Option Usize)
    (mode : pair_forest.PairForestDepositPageModeV1)
    (inputs : pair_forest.DepositInputsV1) (initial out : List (Entry R))
    (h : depositWrites accounts writable created mode inputs initial = .ok (.Ok (), out)) :
    ∃ la ll,
      Slice.index_usize accounts pair_forest.FOREST_DEPOSIT_LANE_ACCOUNT_INDEX = .ok la ∧
      pair_forest.account_data_len_v1 la = .ok (.Ok ll) ∧
      768 ≤ ll.val := by
  unfold depositWrites write emit at h
  trace_steps h
  all_goals
    try casesm* _ × _
    try casesm* Unit
    simp only [Aeneas.Std.lift, Result.ok.injEq, lane_bytes_const_eq] at *
    subst_vars
    have hRange := range_facts _ 0#usize 768#usize _ (by assumption)
    exact ⟨_, _, by assumption, by assumption, hRange.2.2⟩

theorem terminalWrites_lane_len {R : Type}
    (accounts : Slice solana_account_info.AccountInfo)
    (layout : pair_forest.PairForestSpendLayoutV1)
    (lane : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1)
    (verified : pair_forest.TerminalVerifiedV1)
    (image : Array U8 208#usize) (created : Option Usize) (initial out : List (Entry R))
    (h : terminalWrites accounts layout lane verified image created initial = .ok (.Ok (), out)) :
    ∃ la ll,
      Slice.index_usize accounts 2#usize = .ok la ∧
      pair_forest.account_data_len_v1 la = .ok (.Ok ll) ∧
      768 ≤ ll.val := by
  unfold terminalWrites at h
  dsimp only [StateT.instMonad, Bind.bind, MonadLift.monadLift, liftM, MonadLiftT.monadLift] at h
  obtain ⟨la, hla, h⟩ := plain_bind_inv h
  obtain ⟨pv, _, h⟩ := plain_bind_inv h
  obtain ⟨⟨pi, pw, pe⟩, _, h⟩ := plain_bind_inv h
  obtain ⟨pa, _, h⟩ := plain_bind_inv h
  obtain ⟨ma, _, h⟩ := plain_bind_inv h
  obtain ⟨r, hr, h⟩ := plain_bind_inv h
  cases r with
  | Err _ =>
    simp only [plain, bind_ok] at h
    have := congrArg Prod.fst (Result.ok_injective h); cases this
  | Ok ll =>
    obtain ⟨r1, _, h⟩ := plain_bind_inv h
    cases r1 with
    | Err _ =>
      simp only [plain, bind_ok] at h
      have := congrArg Prod.fst (Result.ok_injective h); cases this
    | Ok pl =>
      obtain ⟨r2, _, h⟩ := plain_bind_inv h
      cases r2 with
      | Err _ =>
        simp only [plain, bind_ok] at h
        have := congrArg Prod.fst (Result.ok_injective h); cases this
      | Ok ml =>
        obtain ⟨s, hs, h⟩ := plain_bind_inv h
        have hsEq : s = Array.to_slice verified.next_lane_image := Result.ok_injective hs.symm
        subst hsEq
        obtain ⟨i1, hi1, h⟩ := plain_bind_inv h
        have hi1Eq : i1 = 768#usize := Result.ok_injective (hi1.symm.trans lane_bytes_const_eq)
        subst hi1Eq
        obtain ⟨b, hb, h⟩ := plain_bind_inv h
        cases b with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨_, _, h⟩ := plain_bind_inv h
          simp only [plain, bind_ok] at h
          have := congrArg Prod.fst (Result.ok_injective h); cases this
        | true =>
          have hRange := range_facts ll 0#usize 768#usize
            (Array.to_slice verified.next_lane_image) hb
          exact ⟨la, ll, hla, hr, hRange.2.2⟩

theorem deposit_page_excludes_occupied_marker
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (cellBytes : PoolCellBytes)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (before : PhysicalAccountState)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (entryOwner : EntryOwner8 accounts before)
    (entryData : ∀ i a, Slice.index_usize accounts i = .ok a →
      cellBytes a.data = (before a.key).copied_data.deref)
    (la current : solana_account_info.AccountInfo)
    (lane : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1)
    (sequence : U64) (is_native : Bool) (mode : pair_forest.PairForestDepositPageModeV1)
    (tokenStart count : Usize)
    (currentInput : Slice.index_usize accounts pair_forest.FOREST_DEPOSIT_CURRENT_PAGE_ACCOUNT_INDEX = .ok current)
    (h : pair_forest.select_deposit_page_mode_v1 program accounts la current lane sequence is_native =
      .ok (.Ok (mode, tokenStart, count))) :
    ∃ page, Slice.index_usize accounts (selected_deposit_page mode) = .ok page ∧
      ∀ k, OccupiedMarker program before k → page.key ≠ k := by
  unfold pair_forest.select_deposit_page_mode_v1 at h
  trace_steps h
  all_goals
    have he := Result.ok_injective h
    try casesm* _ × _
    cases he
    simp only [selected_deposit_page]
    first
    | (refine ⟨current, currentInput, fun k hOcc hEq => ?_⟩
       rw [← hEq] at hOcc
       exact fresh_plan_excludes_occupied_carried eqRow cellBytes carried before program current
         (entryOwner _ current currentInput) (entryData _ current currentInput) _ _ _ (by assumption) hOcc.1)
    | (refine ⟨current, currentInput, fun k hOcc hEq => ?_⟩
       have hLen := validate_lane_current_page_len cellBytes carried before program la current
         (entryData _ current currentInput) lane _ _ _ (by assumption)
       have hOccLen := hOcc.2
       rw [hEq] at hLen
       omega)
    | (refine ⟨_, by assumption, fun k hOcc hEq => ?_⟩
       rw [← hEq] at hOcc
       exact fresh_plan_excludes_occupied_carried eqRow cellBytes carried before program _
         (entryOwner 3#usize _ (by assumption)) (entryData 3#usize _ (by assumption)) _ _ _ (by assumption) hOcc.1)

theorem terminal_page_excludes_occupied_marker
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (cellBytes : PoolCellBytes)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (before : PhysicalAccountState)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (entryData : ∀ i a, Slice.index_usize accounts i = .ok a →
      cellBytes a.data = (before a.key).copied_data.deref)
    (lane : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1)
    (withdrawal hasFee is_native : Bool)
    (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (layout : pair_forest.PairForestSpendLayoutV1)
    (h : pair_forest.plan_pair_forest_spend_layout_v1 program accounts lane withdrawal hasFee is_native hints =
      .ok (.Ok layout)) :
    ∃ page, Slice.index_usize accounts (selected_terminal_page layout) = .ok page ∧
      ∀ k, OccupiedMarker program before k → page.key ≠ k := by
  unfold pair_forest.plan_pair_forest_spend_layout_v1 at h
  simp only [Aeneas.Std.lift, bind_ok] at h
  layout_steps h
  all_goals
    repeat' restore_continue6
    have he := core.result.Result.Ok.inj (Result.ok_injective h)
    cases he
    simp only [selected_terminal_page]
    refine ⟨_, by assumption, fun k hOcc hEq => ?_⟩
    first
    | (rw [← hEq] at hOcc
       exact account_is_zeroed_program_page_not_occupied eqRow cellBytes carried before program _
         (entryData _ _ (by assumption)) (by assumption) hOcc.1)
    | (have hLen := validate_lane_current_page_len cellBytes carried before program _ _
         (entryData _ _ (by assumption)) lane _ _ _ (by assumption)
       have hOccLen := hOcc.2
       rw [hEq] at hLen
       omega)

private theorem usize_lt_nine_cases (slot : Usize) (bound : slot.val < 9) :
    slot = 0#usize ∨ slot = 1#usize ∨ slot = 2#usize ∨ slot = 3#usize ∨
    slot = 4#usize ∨ slot = 5#usize ∨ slot = 6#usize ∨ slot = 7#usize ∨ slot = 8#usize := by
  have hv : slot.val = 0 ∨ slot.val = 1 ∨ slot.val = 2 ∨ slot.val = 3 ∨
      slot.val = 4 ∨ slot.val = 5 ∨ slot.val = 6 ∨ slot.val = 7 ∨ slot.val = 8 := by omega
  rcases hv with h | h | h | h | h | h | h | h | h
  · left; exact UScalar.eq_of_val_eq h
  · right; left; exact UScalar.eq_of_val_eq h
  · right; right; left; exact UScalar.eq_of_val_eq h
  · right; right; right; left; exact UScalar.eq_of_val_eq h
  · right; right; right; right; left; exact UScalar.eq_of_val_eq h
  · right; right; right; right; right; left; exact UScalar.eq_of_val_eq h
  · right; right; right; right; right; right; left; exact UScalar.eq_of_val_eq h
  · right; right; right; right; right; right; right; left; exact UScalar.eq_of_val_eq h
  · right; right; right; right; right; right; right; right; exact UScalar.eq_of_val_eq h

theorem initialize_lane_not_occupied
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (cellBytes : PoolCellBytes)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (before : PhysicalAccountState)
    (program master : solana_pubkey.Pubkey) (a : solana_account_info.AccountInfo)
    (ownerRead : a.owner = (before a.key).copied_owner)
    (hCell : cellBytes a.data = (before a.key).copied_data.deref)
    (id : U8) (prep : processor.FreshPdaPreparationV1) (bump : U8)
    (h : pair_forest.plan_initialize_lane_v1 program master a id = .ok (.Ok (prep, bump))) :
    ¬ Occupied program before a.key := by
  unfold pair_forest.plan_initialize_lane_v1 at h
  simp only [core.result.Result.Insts.CoreOpsTry.branch] at h
  trace_steps h
  all_goals
    exact fresh_plan_excludes_occupied_carried eqRow cellBytes carried before program a ownerRead hCell _ _ _ (by assumption)

theorem initialize_plan_not_occupied
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (cellBytes : PoolCellBytes)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (before : PhysicalAccountState)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (entryOwner : EntryOwner8 accounts before)
    (entryData : ∀ i a, Slice.index_usize accounts i = .ok a →
      cellBytes a.data = (before a.key).copied_data.deref)
    (plan : pair_forest.InitializePlanV1)
    (h : pair_forest.plan_initialize_accounts_v1 program accounts = .ok (.Ok plan)) :
    ∀ slot : Usize, slot.val < 9 → ∀ a,
      Slice.index_usize accounts slot = .ok a → ¬ Occupied program before a.key := by
  unfold pair_forest.plan_initialize_accounts_v1 at h
  simp only [core.result.Result.Insts.CoreOpsTry.branch] at h
  trace_steps h
  all_goals
    try casesm* _ × _
    simp only [Aeneas.Std.lift, Result.ok.injEq] at *
    subst_vars
    simp only [pair_forest.FOREST_MASTER_ACCOUNT_INDEX,
      initialize_lane_index 0#usize 1#usize (by decide) (by rfl),
      initialize_lane_index 1#usize 2#usize (by decide) (by rfl),
      initialize_lane_index 2#usize 3#usize (by decide) (by rfl),
      initialize_lane_index 3#usize 4#usize (by decide) (by rfl),
      initialize_lane_index 4#usize 5#usize (by decide) (by rfl),
      initialize_lane_index 5#usize 6#usize (by decide) (by rfl),
      initialize_lane_index 6#usize 7#usize (by decide) (by rfl),
      initialize_lane_index 7#usize 8#usize (by decide) (by rfl)] at *
    intro slot bound a input
    rcases usize_lt_nine_cases slot bound with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hOwn := entryOwner 0#usize a input
      have hCell := entryData 0#usize a input
      simp only [input, Result.ok.injEq] at *
      subst_vars
      exact fresh_plan_excludes_occupied_carried eqRow cellBytes carried before program _ hOwn hCell _ _ _ (by assumption)
    all_goals
      have hOwn := entryOwner _ a input
      have hCell := entryData _ a input
      simp only [input, Result.ok.injEq] at *
      subst_vars
      exact initialize_lane_not_occupied eqRow cellBytes carried before program _ _ hOwn hCell _ _ _ (by assumption)

theorem native_initialize_plan_not_occupied
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (cellBytes : PoolCellBytes)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (before : PhysicalAccountState)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (entryOwner : EntryOwner8 accounts before)
    (entryData : ∀ i a, Slice.index_usize accounts i = .ok a →
      cellBytes a.data = (before a.key).copied_data.deref)
    (rent : solana_rent.Rent) (plan : pair_forest.InitializePlanV1)
    (h : pair_forest.plan_native_initialize_accounts_v1 program accounts rent = .ok (.Ok plan)) :
    ∀ slot : Usize, slot.val < 9 → ∀ a,
      Slice.index_usize accounts slot = .ok a → ¬ Occupied program before a.key := by
  unfold pair_forest.plan_native_initialize_accounts_v1 at h
  simp only [core.result.Result.Insts.CoreOpsTry.branch] at h
  trace_steps h
  all_goals
    try casesm* _ × _
    simp only [Aeneas.Std.lift, Result.ok.injEq] at *
    subst_vars
    simp only [pair_forest.FOREST_MASTER_ACCOUNT_INDEX,
      initialize_lane_index 0#usize 1#usize (by decide) (by rfl),
      initialize_lane_index 1#usize 2#usize (by decide) (by rfl),
      initialize_lane_index 2#usize 3#usize (by decide) (by rfl),
      initialize_lane_index 3#usize 4#usize (by decide) (by rfl),
      initialize_lane_index 4#usize 5#usize (by decide) (by rfl),
      initialize_lane_index 5#usize 6#usize (by decide) (by rfl),
      initialize_lane_index 6#usize 7#usize (by decide) (by rfl),
      initialize_lane_index 7#usize 8#usize (by decide) (by rfl)] at *
    intro slot bound a input
    rcases usize_lt_nine_cases slot bound with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hOwn := entryOwner 0#usize a input
      have hCell := entryData 0#usize a input
      simp only [input, Result.ok.injEq] at *
      subst_vars
      exact fresh_plan_excludes_occupied_carried eqRow cellBytes carried before program _ hOwn hCell _ _ _ (by assumption)
    all_goals
      have hOwn := entryOwner _ a input
      have hCell := entryData _ a input
      simp only [input, Result.ok.injEq] at *
      subst_vars
      exact initialize_lane_not_occupied eqRow cellBytes carried before program _ _ hOwn hCell _ _ _ (by assumption)

theorem checkpoint_plan_ca_not_occupied
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (cellBytes : PoolCellBytes)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (before : PhysicalAccountState)
    (program : solana_pubkey.Pubkey) (ma ca : solana_account_info.AccountInfo)
    (ownerRead : ca.owner = (before ca.key).copied_owner)
    (hCell : cellBytes ca.data = (before ca.key).copied_data.deref)
    (lanes : Slice solana_account_info.AccountInfo)
    (plan : pair_forest.PlannedPairForestCheckpointAccountsV1)
    (h : pair_forest.plan_pair_forest_checkpoint_accounts_v1 program ma lanes ca = .ok (.Ok plan)) :
    ¬ Occupied program before ca.key := by
  unfold pair_forest.plan_pair_forest_checkpoint_accounts_v1 at h
  trace_steps h
  all_goals
    exact fresh_plan_excludes_occupied_carried eqRow cellBytes carried before program ca ownerRead hCell _ _ _ (by assumption)

/-- **Subgoal (i) — MARKER-SIZED WRITES (all 4 Pool handlers)**:
Across EVERY successful Pool handler log in `SourceLog` (`initialize`,
`checkpoint`, `deposit`, `terminal`):
1. Every `Entry.WRITE a start stop bytes answer ∈ log` targets a key `a.key ≠ k`
   for every previously occupied 208-byte Pool-owned marker `k` (`OccupiedMarker`).
2. Every `Entry.WRITE` targeting a 208-byte Pool-owned account at `before`
   targets an unoccupied key (`¬ Occupied program before a.key`) — in `terminal`,
   discharged by `prepare_has_classifier` + `classifier_excludes_occupied_carried`. -/
theorem subgoal_i_marker_sized_writes {R : Type}
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (inst : processor.PoolCpiRuntimeV1 R)
    (program system : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (before : PhysicalAccountState)
    (entryOwner : EntryOwner8 accounts before)
    (cellBytes : PoolCellBytes)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (entryData : ∀ i a, Slice.index_usize accounts i = .ok a →
      cellBytes a.data = (before a.key).copied_data.deref)
    (kind : HandlerKind) (log : List (Entry R))
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (source : SourceLog inst program accounts kind log) :
    (∀ a start stop bytes answer, .WRITE a start stop bytes answer ∈ log →
      ∀ k, OccupiedMarker program before k → a.key ≠ k) ∧
    (∀ a start stop bytes answer, .WRITE a start stop bytes answer ∈ log →
      (before a.key).copied_owner = program →
      (before a.key).copied_data.deref.val.length = 208 →
      ¬ Occupied program before a.key) := by
  have hMain : ∀ a start stop bytes answer, .WRITE a start stop bytes answer ∈ log →
      ∀ k, OccupiedMarker program before k → a.key ≠ k := by
    cases source with
    | «initialize» data rent r s log h =>
      have hFresh : ∀ slot : Usize, slot.val < 9 → ∀ a,
          Slice.index_usize accounts slot = .ok a → ¬ Occupied program before a.key := by
        unfold initializeTrace nativeInitializeTrace at h
        trace_steps h
        all_goals
          try casesm* _ × _
          trace_steps h
          have he := Result.ok_injective h
          try casesm* _ × _
          cases he
          try casesm* Unit
          simp only [Aeneas.Std.lift, Result.ok.injEq] at *
          subst_vars
          first
          | exact initialize_plan_not_occupied eqRow cellBytes carried before program accounts entryOwner entryData _ (by assumption)
          | exact native_initialize_plan_not_occupied eqRow cellBytes carried before program accounts entryOwner entryData _ _ (by assumption)
      obtain ⟨created, master, lanes, pre, writes, _, _, logEq, facts⟩ :=
        initialize_source_facts eqRow inst program system accounts data rent r s log systemId h
      intro a start stop bytes answer member k hOcc hEq
      rw [logEq] at member
      rcases List.mem_append.mp member with old | write
      · obtain ⟨call, _, bad⟩ := List.mem_map.mp old
        cases bad
      · obtain ⟨slot, index, _, bound, hidx, input, _, _, _, _, _⟩ :=
          facts a start stop bytes answer write
        have same : index = slot := Result.ok_injective (hidx.symm.trans (initialize_index slot bound))
        rw [same] at input
        rw [← hEq] at hOcc
        exact hFresh slot bound a input hOcc.1
    | checkpoint data rent r s log h =>
      unfold checkpointTrace at h
      trace_steps h
      all_goals
        try casesm* _ × _
        trace_steps h
        have he := Result.ok_injective h
        try casesm* _ × _
        cases he
        try casesm* Unit
        simp only [Aeneas.Std.lift, Result.ok.injEq] at *
        subst_vars
        obtain ⟨ms, readMaster, _, fitM, _, _, writes⟩ :=
          checkpoint_suffix (R := R) _ _ _ _ _ _ _ (by assumption)
        unfold create_checkpoint_account_if_needed_v1Trace at *
        obtain ⟨pre, _, logEq⟩ := collect_inv _ Entry.pool [] _ _ _ (by assumption)
        simp only [List.nil_append] at logEq
        have hOutEq := writes.trans (congrArg (fun l => l ++ _) logEq)
        have hCaNotOcc : ¬ Occupied program before _ :=
          fresh_plan_excludes_occupied_carried eqRow cellBytes carried before program _
            (entryOwner pair_forest.FOREST_MINT_OR_CHECKPOINT_ACCOUNT_INDEX _ (by assumption))
            (entryData pair_forest.FOREST_MINT_OR_CHECKPOINT_ACCOUNT_INDEX _ (by assumption)) _ _ _ (by assumption)
        intro a start stop bytes answer member k hOcc hEq
        rw [hOutEq] at member
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with old | hCa | hMa
        · obtain ⟨call, _, bad⟩ := List.mem_map.mp old
          cases bad
        · cases hCa
          rw [← hEq] at hOcc
          exact hCaNotOcc hOcc.1
        · cases hMa
          have hLen := account_data_length_carried cellBytes carried before _
            (entryData pair_forest.FOREST_MASTER_ACCOUNT_INDEX _ (by assumption)) ms readMaster
          have hRm := range_facts _ _ _ _ fitM
          have hGe : 384 ≤ ms.val := by
            have := hRm.2.2
            unfold aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES at this
            exact this
          have hOccLen := hOcc.2
          rw [hEq] at hLen
          omega
    | deposit data rent r s log h =>
      unfold depositTrace at h
      repeat' (trace_steps h; casesm _ × _)
      all_goals trace_steps h
      all_goals
        have he := Result.ok_injective h
        try casesm* _ × _
        cases he
        try casesm* Unit
        simp only [Aeneas.Std.lift, Result.ok.injEq] at *
        subst_vars
        unfold prepare_deposit_writable_page_v1Trace settle_deposit_transfer_v1Trace at *
        obtain ⟨pre, hPrep, hPreEq⟩ := collect_inv _ Entry.pool [] _ _ _ (by assumption)
        obtain ⟨post, hSettle, hPostEq⟩ := collect_inv _ Entry.pool _ _ _ _ (by assumption)
        simp only [List.nil_append] at hPreEq
        obtain ⟨la, pi, pw, pe, pa, ll, pl, hla, hpage, hpa, hll, hpl, facts⟩ :=
          deposit_log_ranges _ _ _ _ _ _ _ (by assumption)
        obtain ⟨la', ll', hla', hll', hGe⟩ :=
          depositWrites_lane_len _ _ _ _ _ _ _ (by assumption)
        obtain ⟨page', hPageIdx', hPageExcl⟩ :=
          deposit_page_excludes_occupied_marker eqRow cellBytes carried before program accounts entryOwner entryData
            _ _ _ _ _ _ _ _ (by assumption) (by assumption)
        have hPrepIdx := prepared_deposit_page_index (logged inst) program accounts _ _ _ _ _ _ _ _ _ _ _ hPrep
        have hPiEq := deposit_page_write_index _ _ _ _ _ _ _ hpage
        have hPaEq : pa = page' := by
          rw [hPiEq, hPrepIdx] at hpa
          exact Result.ok_injective (hpa.symm.trans hPageIdx')
        have hLaEq : la = la' := Result.ok_injective (hla.symm.trans hla')
        intro a start stop bytes answer member k hOcc hEq
        rcases facts a start stop bytes answer member with old | ⟨which, _, _⟩
        · rw [hPostEq, hPreEq] at old
          rcases List.mem_append.mp old with old1 | old2
          · obtain ⟨call, _, bad⟩ := List.mem_map.mp old1; cases bad
          · obtain ⟨call, _, bad⟩ := List.mem_map.mp old2; cases bad
        · rcases which with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · subst hLaEq
            have hLen := account_data_length_carried cellBytes carried before a
              (entryData pair_forest.FOREST_DEPOSIT_LANE_ACCOUNT_INDEX a hla') ll' hll'
            have hOccLen := hOcc.2
            rw [hEq] at hLen
            omega
          · subst hPaEq
            exact hPageExcl k hOcc hEq
    | terminal data slot rent r s log h =>
      unfold run at h
      trace_steps h
      all_goals
        have he := Result.ok_injective h
        try casesm* _ × _
        cases he
        obtain ⟨inputs, layout, marker, plan, feePlan, created, r1, r2, verified, host1, master, image,
          l1, l2, l3, l4, hload, hp, hv, hs, hf, hw⟩ :=
          terminal_source_stages inst program accounts data slot rent r _ _ _ (by assumption)
        unfold prepareTrace at hp
        obtain ⟨pre, hprep, hl1⟩ := collect_inv _ Entry.pool [] l1 _ r1 hp
        simp only [List.nil_append] at hl1
        obtain ⟨is_native, _, layoutSource⟩ :=
          prepare_layout_call (logged inst) program accounts inputs rent (r, []) (r1, pre)
            layout marker plan feePlan created hprep
        obtain ⟨markerInput, markerPrep, markerPosition, markerClassified⟩ :=
          AspisRefine.State.prepare_has_classifier (logged inst) program accounts inputs rent (r, []) (r1, pre)
            layout marker plan feePlan created hprep
        obtain ⟨page', hPageIdx', hPageExcl⟩ :=
          terminal_page_excludes_occupied_marker eqRow cellBytes carried before program accounts entryData
            inputs.lane inputs.withdrawal inputs.has_fee is_native inputs.hints layout layoutSource
        obtain ⟨la, pi, pw, pe, pa, ma, ll, pl, ml, hla, hpage, hpa, hma, hll, hpl, hml, facts⟩ :=
          terminal_log_ranges accounts layout inputs.lane verified image created l4 _ hw
        obtain ⟨la', ll', hla', hll', hGe⟩ :=
          terminalWrites_lane_len accounts layout inputs.lane verified image created l4 _ hw
        have hLaEq : la = la' := Result.ok_injective (hla.symm.trans hla')
        have hSelected := terminal_page_selected_index layout la.key inputs.lane.tree.root
          verified.authenticated.value.verified_afterstate pi pw pe hpage
        have hPaEq : pa = page' := by
          rw [hSelected] at hpa
          exact Result.ok_injective (hpa.symm.trans hPageIdx')
        have hMaEq : ma = markerInput := Result.ok_injective (hma.symm.trans markerPosition)
        obtain ⟨ix, infos, p, d, hi, hl2⟩ := verifyTrace_log _ _ _ _ _ _ _ _ _ _ hv
        unfold settleTrace at hs
        obtain ⟨post, hsettle, hl3⟩ := collect_inv _ Entry.pool l2 l3 _ _ hs
        obtain ⟨post2, hl4⟩ : ∃ post2 : List (CallRecord R), l4 = l3 ++ post2.map Entry.pool := by
          cases feePlan with
          | none => exact ⟨[], by simp [hf.2]⟩
          | some fp =>
            unfold feeTrace at hf
            obtain ⟨post2, _, h4⟩ := collect_inv _ Entry.pool l3 l4 _ _ hf
            exact ⟨post2, h4⟩
        intro a start stop bytes answer member k hOcc hEq
        rcases facts a start stop bytes answer member with old | ⟨which, _, _⟩
        · rw [hl4, hl3, hl2, hl1] at old
          simp only [List.mem_append, List.mem_singleton] at old
          rcases old with ((old | bad) | old) | old
          · obtain ⟨call, _, bad⟩ := List.mem_map.mp old; cases bad
          · cases bad
          · obtain ⟨call, _, bad⟩ := List.mem_map.mp old; cases bad
          · obtain ⟨call, _, bad⟩ := List.mem_map.mp old; cases bad
        · rcases which with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
          · subst hLaEq
            have hLen := account_data_length_carried cellBytes carried before a
              (entryData 2#usize a hla') ll' hll'
            have hOccLen := hOcc.2
            rw [hEq] at hLen
            omega
          · subst hPaEq
            exact hPageExcl k hOcc hEq
          · subst hMaEq
            rw [← hEq] at hOcc
            exact classifier_excludes_occupied_carried eqRow cellBytes carried before program a
              (entryOwner layout.marker_index a markerPosition)
              (entryData layout.marker_index a markerPosition) markerPrep markerClassified hOcc.1
  refine ⟨hMain, fun a start stop bytes answer member hOwn hLen hOcc => ?_⟩
  exact hMain a start stop bytes answer member a.key ⟨hOcc, hLen⟩ rfl

/-! ### Part 3: Subgoal (ii) — Lamports & Foreign CPI Provenance -/

theorem system_built_program_id (builders : SystemBuilders12)
    (ix : solana_instruction.Instruction) (h : SystemBuilt ix) :
    ∃ sys, solana_sdk_ids.system_program.id = .ok sys ∧ ix.program_id = sys := by
  obtain ⟨hCr, hTr, hAl, hAs, hCrS, hAlS, hAsS, _⟩ := builders
  cases h with
  | create _ _ _ _ _ h => exact hCr _ _ _ _ _ _ h
  | transfer _ _ _ h => exact hTr _ _ _ _ h
  | allocate _ _ h => exact hAl _ _ _ h
  | assign _ _ h => exact hAs _ _ _ h
  | createSeed _ _ _ _ _ _ _ h => exact hCrS _ _ _ _ _ _ _ _ h
  | allocateSeed _ _ _ _ _ h => exact hAlS _ _ _ _ _ _ h
  | assignSeed _ _ _ _ h => exact hAsS _ _ _ _ _ h

theorem system_built_ne_pool (builders : SystemBuilders12)
    (pool : solana_pubkey.Pubkey)
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
    (ix : solana_instruction.Instruction) (h : SystemBuilt ix) :
    ix.program_id ≠ pool := by
  obtain ⟨sys, hSys, hId⟩ := system_built_program_id builders ix h
  rw [hId]
  exact Ne.symm (hPoolNeSys sys hSys)

/-- Every CPI in a call log whose instructions are foreign to `pool` (`program_id ≠ pool`). -/
def ForeignPoolLog {R : Type} (pool : solana_pubkey.Pubkey) (state : R × List (CallRecord R)) : Prop :=
  ∀ record ∈ state.2, (instruction record).program_id ≠ pool

private theorem append_foreign {R A : Type} (pool : solana_pubkey.Pubkey)
    (initial final : R × List (CallRecord R))
    (call : Result (A × R)) (record : R → R → A → CallRecord R) (answer : A)
    (hx : ∀ before after answer, (instruction (record before after answer)).program_id ≠ pool)
    (hi : ForeignPoolLog pool initial)
    (h : appendCall initial.1 initial.2 call record = .ok (answer, final)) :
    ForeignPoolLog pool final := by
  unfold appendCall at h
  obtain ⟨⟨a, s⟩, _, hEq⟩ := bind_ok_inv _ _ _ h
  have hPair := Result.ok_injective hEq
  cases hPair
  intro rec hrec
  rcases List.mem_append.mp hrec with h1 | h2
  · exact hi rec h1
  · obtain rfl := List.mem_singleton.mp h2
    exact hx initial.1 s answer

private theorem invoke_foreign {R : Type} (pool : solana_pubkey.Pubkey)
    (inst : processor.PoolCpiRuntimeV1 R)
    (initial final : R × List (CallRecord R)) (ix : solana_instruction.Instruction)
    (infos : Slice solana_account_info.AccountInfo)
    (answer : core.result.Result Unit solana_program_error.ProgramError)
    (h : (logged inst).invoke initial ix infos = .ok (answer, final))
    (hi : ForeignPoolLog pool initial) (hx : ix.program_id ≠ pool) : ForeignPoolLog pool final := by
  dsimp only [logged] at h
  refine append_foreign pool initial final _ _ answer ?_ hi h
  intros; exact hx

private theorem invoke_signed_foreign {R : Type} (pool : solana_pubkey.Pubkey)
    (inst : processor.PoolCpiRuntimeV1 R)
    (initial final : R × List (CallRecord R)) (ix : solana_instruction.Instruction)
    (infos : Slice solana_account_info.AccountInfo) (seeds : Slice (Slice (Slice U8)))
    (answer : core.result.Result Unit solana_program_error.ProgramError)
    (h : (logged inst).invoke_signed initial ix infos seeds = .ok (answer, final))
    (hi : ForeignPoolLog pool initial) (hx : ix.program_id ≠ pool) : ForeignPoolLog pool final := by
  dsimp only [logged] at h
  refine append_foreign pool initial final _ _ answer ?_ hi h
  intros; exact hx

private theorem invoke_copy_two_foreign {R : Type} (pool : solana_pubkey.Pubkey)
    (inst : processor.PoolCpiRuntimeV1 R)
    (initial final : R × List (CallRecord R)) (ix : solana_instruction.Instruction)
    (infos : Slice solana_account_info.AccountInfo) (first second : Usize)
    (answer : core.result.Result (account_write.AccountCopyV1 × account_write.AccountCopyV1)
      solana_program_error.ProgramError)
    (h : (logged inst).invoke_copy_two_v1 initial ix infos first second = .ok (answer, final))
    (hi : ForeignPoolLog pool initial) (hx : ix.program_id ≠ pool) : ForeignPoolLog pool final := by
  dsimp only [logged] at h
  refine append_foreign pool initial final _ _ answer ?_ hi h
  intros; exact hx

private theorem invoke_signed_copy_foreign {R : Type} (pool : solana_pubkey.Pubkey)
    (inst : processor.PoolCpiRuntimeV1 R)
    (initial final : R × List (CallRecord R)) (ix : solana_instruction.Instruction)
    (infos : Slice solana_account_info.AccountInfo) (seeds : Slice (Slice (Slice U8))) (index : Usize)
    (answer : core.result.Result account_write.AccountCopyV1 solana_program_error.ProgramError)
    (h : (logged inst).invoke_signed_copy_v1 initial ix infos seeds index = .ok (answer, final))
    (hi : ForeignPoolLog pool initial) (hx : ix.program_id ≠ pool) : ForeignPoolLog pool final := by
  dsimp only [logged] at h
  refine append_foreign pool initial final _ _ answer ?_ hi h
  intros; exact hx

private theorem invoke_signed_copy_owner_foreign {R : Type} (pool : solana_pubkey.Pubkey)
    (inst : processor.PoolCpiRuntimeV1 R)
    (initial final : R × List (CallRecord R)) (ix : solana_instruction.Instruction)
    (infos : Slice solana_account_info.AccountInfo) (seeds : Slice (Slice (Slice U8)))
    (ownerIndex accountIndex : Usize)
    (answer : core.result.Result (solana_pubkey.Pubkey × account_write.AccountCopyV1)
      solana_program_error.ProgramError)
    (h : (logged inst).invoke_signed_copy_owner_and_account_v1 initial ix infos seeds ownerIndex accountIndex = .ok (answer, final))
    (hi : ForeignPoolLog pool initial) (hx : ix.program_id ≠ pool) : ForeignPoolLog pool final := by
  dsimp only [logged] at h
  refine append_foreign pool initial final _ _ answer ?_ hi h
  intros; exact hx

private theorem invoke_signed_copy_two_foreign {R : Type} (pool : solana_pubkey.Pubkey)
    (inst : processor.PoolCpiRuntimeV1 R)
    (initial final : R × List (CallRecord R)) (ix : solana_instruction.Instruction)
    (infos : Slice solana_account_info.AccountInfo) (seeds : Slice (Slice (Slice U8))) (first second : Usize)
    (answer : core.result.Result (account_write.AccountCopyV1 × account_write.AccountCopyV1)
      solana_program_error.ProgramError)
    (h : (logged inst).invoke_signed_copy_two_v1 initial ix infos seeds first second = .ok (answer, final))
    (hi : ForeignPoolLog pool initial) (hx : ix.program_id ≠ pool) : ForeignPoolLog pool final := by
  dsimp only [logged] at h
  refine append_foreign pool initial final _ _ answer ?_ hi h
  intros; exact hx

theorem foreign_create_or_allocate_pda_copy_owner_and_account {R : Type}
    (builders : SystemBuilders12) (pool : solana_pubkey.Pubkey)
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
    (inst : processor.PoolCpiRuntimeV1 R)
    (runtime : R × List (CallRecord R)) (payer : solana_account_info.AccountInfo)
    (payer_owner : solana_pubkey.Pubkey) (account system_program_account : solana_account_info.AccountInfo)
    (exact_bytes : Usize) (owner : solana_pubkey.Pubkey) (signer_seeds : Slice (Slice U8))
    (answer : core.result.Result (solana_pubkey.Pubkey × account_write.AccountCopyV1)
      solana_program_error.ProgramError)
    (final : R × List (CallRecord R))
    (h : processor.create_or_allocate_pda_copy_owner_and_account_v1 (logged inst) runtime
      payer payer_owner account system_program_account exact_bytes owner signer_seeds = .ok (answer, final))
    (hi : ForeignPoolLog pool runtime) : ForeignPoolLog pool final := by
  unfold processor.create_or_allocate_pda_copy_owner_and_account_v1 at h
  accepted_steps h
  all_goals
    try (have he := Result.ok_injective h; cases he)
    repeat' first
      | exact hi
      | (apply invoke_foreign pool inst _ _ _ _ _ (by assumption) _
           (system_built_ne_pool builders pool hPoolNeSys _ (.transfer _ _ _ (by assumption))))
      | (apply invoke_signed_foreign pool inst _ _ _ _ _ _ (by assumption) _
           (system_built_ne_pool builders pool hPoolNeSys _ (.allocate _ _ (by assumption))))
      | (apply invoke_signed_copy_owner_foreign pool inst _ _ _ _ _ _ _ _ (by assumption) _
           (system_built_ne_pool builders pool hPoolNeSys _ (.create _ _ _ _ _ (by assumption))))
      | (apply invoke_signed_copy_owner_foreign pool inst _ _ _ _ _ _ _ _ (by assumption) _
           (system_built_ne_pool builders pool hPoolNeSys _ (.assign _ _ (by assumption))))

theorem foreign_create_or_allocate_pda_copy {R : Type}
    (builders : SystemBuilders12) (pool : solana_pubkey.Pubkey)
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
    (inst : processor.PoolCpiRuntimeV1 R)
    (runtime : R × List (CallRecord R)) (payer account system_program_account : solana_account_info.AccountInfo)
    (exact_bytes : Usize) (owner : solana_pubkey.Pubkey) (signer_seeds : Slice (Slice U8))
    (answer : core.result.Result account_write.AccountCopyV1 solana_program_error.ProgramError)
    (final : R × List (CallRecord R))
    (h : processor.create_or_allocate_pda_copy_v1 (logged inst) runtime
      payer account system_program_account exact_bytes owner signer_seeds = .ok (answer, final))
    (hi : ForeignPoolLog pool runtime) : ForeignPoolLog pool final := by
  unfold processor.create_or_allocate_pda_copy_v1 at h
  accepted_steps h
  all_goals
    try (have he := Result.ok_injective h; cases he)
    repeat' first
      | exact hi
      | (apply invoke_foreign pool inst _ _ _ _ _ (by assumption) _
           (system_built_ne_pool builders pool hPoolNeSys _ (.transfer _ _ _ (by assumption))))
      | (apply invoke_signed_foreign pool inst _ _ _ _ _ _ (by assumption) _
           (system_built_ne_pool builders pool hPoolNeSys _ (.allocate _ _ (by assumption))))
      | (apply invoke_signed_copy_foreign pool inst _ _ _ _ _ _ _ (by assumption) _
           (system_built_ne_pool builders pool hPoolNeSys _ (.create _ _ _ _ _ (by assumption))))
      | (apply invoke_signed_copy_foreign pool inst _ _ _ _ _ _ _ (by assumption) _
           (system_built_ne_pool builders pool hPoolNeSys _ (.assign _ _ (by assumption))))

theorem foreign_create_or_allocate_pda_copy_two {R : Type}
    (builders : SystemBuilders12) (pool : solana_pubkey.Pubkey)
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
    (inst : processor.PoolCpiRuntimeV1 R)
    (runtime : R × List (CallRecord R)) (payer account system_program_account : solana_account_info.AccountInfo)
    (exact_bytes : Usize) (owner : solana_pubkey.Pubkey) (signer_seeds : Slice (Slice U8))
    (answer : core.result.Result (account_write.AccountCopyV1 × account_write.AccountCopyV1)
      solana_program_error.ProgramError)
    (final : R × List (CallRecord R))
    (h : processor.create_or_allocate_pda_copy_two_v1 (logged inst) runtime
      payer account system_program_account exact_bytes owner signer_seeds = .ok (answer, final))
    (hi : ForeignPoolLog pool runtime) : ForeignPoolLog pool final := by
  unfold processor.create_or_allocate_pda_copy_two_v1 at h
  accepted_steps h
  all_goals
    try (have he := Result.ok_injective h; cases he)
    repeat' first
      | exact hi
      | (apply invoke_foreign pool inst _ _ _ _ _ (by assumption) _
           (system_built_ne_pool builders pool hPoolNeSys _ (.transfer _ _ _ (by assumption))))
      | (apply invoke_signed_foreign pool inst _ _ _ _ _ _ (by assumption) _
           (system_built_ne_pool builders pool hPoolNeSys _ (.allocate _ _ (by assumption))))
      | (apply invoke_signed_copy_two_foreign pool inst _ _ _ _ _ _ _ _ (by assumption) _
           (system_built_ne_pool builders pool hPoolNeSys _ (.create _ _ _ _ _ (by assumption))))
      | (apply invoke_signed_copy_two_foreign pool inst _ _ _ _ _ _ _ _ (by assumption) _
           (system_built_ne_pool builders pool hPoolNeSys _ (.assign _ _ (by assumption))))

theorem foreign_prepare_fresh_deposit_page {R : Type}
    (builders : SystemBuilders12) (pool : solana_pubkey.Pubkey)
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
    (inst : processor.PoolCpiRuntimeV1 R)
    (program_id : solana_pubkey.Pubkey) (payer page system_program : solana_account_info.AccountInfo)
    (lane_key : solana_pubkey.Pubkey) (page_number : U64) (bump : U8)
    (preparation : processor.FreshPdaPreparationV1) (is_native : Bool) (rent : solana_rent.Rent)
    (runtime : R × List (CallRecord R))
    (answer : core.result.Result (Option Usize × Option U64) solana_program_error.ProgramError)
    (final : R × List (CallRecord R))
    (h : pair_forest.prepare_fresh_deposit_page_v1 (logged inst) program_id payer page system_program
      lane_key page_number bump preparation is_native rent runtime = .ok (answer, final))
    (hi : ForeignPoolLog pool runtime) : ForeignPoolLog pool final := by
  unfold pair_forest.prepare_fresh_deposit_page_v1 at h
  accepted_steps h
  all_goals
    try (have he := Result.ok_injective h; cases he)
    first
    | exact hi
    | exact foreign_create_or_allocate_pda_copy builders pool hPoolNeSys inst _ _ _ _ _ _ _ _ _ (by assumption) hi
    | exact foreign_create_or_allocate_pda_copy_two builders pool hPoolNeSys inst _ _ _ _ _ _ _ _ _ (by assumption) hi

theorem foreign_prepare_deposit_writable_page {R : Type}
    (builders : SystemBuilders12) (pool : solana_pubkey.Pubkey)
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
    (inst : processor.PoolCpiRuntimeV1 R)
    (program_id : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (lane_account current_page : solana_account_info.AccountInfo)
    (mode : pair_forest.PairForestDepositPageModeV1) (is_native : Bool) (token_start : Usize)
    (rent : solana_rent.Rent) (runtime : R × List (CallRecord R))
    (answer : core.result.Result (Usize × Option Usize × Option U64) solana_program_error.ProgramError)
    (final : R × List (CallRecord R))
    (h : pair_forest.prepare_deposit_writable_page_v1 (logged inst) program_id accounts lane_account
      current_page mode is_native token_start rent runtime = .ok (answer, final))
    (hi : ForeignPoolLog pool runtime) : ForeignPoolLog pool final := by
  unfold pair_forest.prepare_deposit_writable_page_v1 at h
  accepted_steps h
  all_goals
    try (have he := Result.ok_injective h; cases he)
    first
    | exact hi
    | exact foreign_prepare_fresh_deposit_page builders pool hPoolNeSys inst _ _ _ _ _ _ _ _ _ _ _ _ _ (by assumption) hi

theorem deposit_identity_program_id (program pool token : solana_pubkey.Pubkey)
    (identity : aspis_statement.pool_v1.format.PoolIdentityV1)
    (accounts : Slice solana_account_info.AccountInfo) (amount : U32)
    (p : vault.LegacyDepositTransferPlanV1)
    (hTok : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (h : vault.plan_legacy_deposit_transfer_from_identity_v1 program pool identity accounts amount =
      .ok (.Ok p)) : p.instruction.program_id = token := by
  unfold vault.plan_legacy_deposit_transfer_from_identity_v1 at h
  accepted_steps h
  all_goals
    have he := core.result.Result.Ok.inj (Result.ok_injective h)
    cases he
    exact Result.ok_injective ((by assumption : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok _).symm.trans hTok)

theorem native_deposit_identity_system_built (program pool : solana_pubkey.Pubkey)
    (identity : aspis_statement.pool_v1.format.PoolIdentityV1)
    (accounts : Slice solana_account_info.AccountInfo) (amount : U32)
    (rent : solana_rent.Rent) (p : vault.NativeDepositTransferPlanV1)
    (h : vault.plan_native_deposit_transfer_from_identity_v1 program pool identity accounts amount rent =
      .ok (.Ok p)) : SystemBuilt p.instruction := by
  unfold vault.plan_native_deposit_transfer_from_identity_v1 at h
  accepted_steps h
  all_goals
    have he := core.result.Result.Ok.inj (Result.ok_injective h)
    cases he
    exact .transfer _ _ _ (by assumption)

def DepositPlanForeign (pool : solana_pubkey.Pubkey) : pair_forest.DepositTransferPlanV1 → Prop
  | .Spl sp => sp.instruction.program_id ≠ pool
  | .Native np => np.instruction.program_id ≠ pool

theorem deposit_plan_foreign (builders : SystemBuilders12)
    (pool token : solana_pubkey.Pubkey)
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
    (hPoolNeTok : pool ≠ token)
    (hTok : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (accounts : Slice solana_account_info.AccountInfo) (inputs : pair_forest.DepositInputsV1)
    (start count : Usize) (is_native : Bool) (rent : solana_rent.Rent)
    (p : pair_forest.DepositTransferPlanV1)
    (h : pair_forest.plan_deposit_transfer_v1 pool accounts inputs start count is_native rent = .ok (.Ok p)) :
    DepositPlanForeign pool p := by
  unfold pair_forest.plan_deposit_transfer_v1 at h
  cases is_native
  · simp only [Bool.false_eq_true, ite_false] at h
    trace_steps h
    all_goals
      have he := core.result.Result.Ok.inj (Result.ok_injective h)
      cases he
      dsimp only [DepositPlanForeign]
      have hId := deposit_identity_program_id pool _ token inputs.master.identity _ inputs.amount _ hTok (by assumption)
      rw [hId]
      exact Ne.symm hPoolNeTok
  · simp only [ite_true] at h
    trace_steps h
    all_goals
      have he := core.result.Result.Ok.inj (Result.ok_injective h)
      cases he
      dsimp only [DepositPlanForeign]
      exact system_built_ne_pool builders pool hPoolNeSys _
        (native_deposit_identity_system_built pool _ inputs.master.identity _ inputs.amount rent _ (by assumption))

theorem adjust_deposit_plan_foreign (pool : solana_pubkey.Pubkey)
    (p p' : pair_forest.DepositTransferPlanV1) (extra : Option U64)
    (h : pair_forest.adjust_deposit_transfer_plan_v1 p extra = .ok (.Ok p'))
    (hp : DepositPlanForeign pool p) :
    DepositPlanForeign pool p' := by
  cases p <;> unfold pair_forest.adjust_deposit_transfer_plan_v1 at h
  · have he := core.result.Result.Ok.inj (Result.ok_injective h)
    subst he
    exact hp
  · cases extra with
    | none =>
      have he := core.result.Result.Ok.inj (Result.ok_injective h)
      subst he
      exact hp
    | some e =>
      accepted_steps h
      all_goals
        have he := core.result.Result.Ok.inj (Result.ok_injective h)
        cases he
        exact hp

private theorem invoke_copy_foreign {R : Type} (pool : solana_pubkey.Pubkey)
    (inst : processor.PoolCpiRuntimeV1 R)
    (initial final : R × List (CallRecord R)) (ix : solana_instruction.Instruction)
    (infos : Slice solana_account_info.AccountInfo) (index : Usize)
    (answer : core.result.Result account_write.AccountCopyV1 solana_program_error.ProgramError)
    (h : (logged inst).invoke_copy_v1 initial ix infos index = .ok (answer, final))
    (hi : ForeignPoolLog pool initial) (hx : ix.program_id ≠ pool) : ForeignPoolLog pool final := by
  dsimp only [logged] at h
  refine append_foreign pool initial final _ _ answer ?_ hi h
  intros; exact hx

theorem foreign_settle_deposit_transfer {R : Type} (pool : solana_pubkey.Pubkey)
    (inst : processor.PoolCpiRuntimeV1 R)
    (program_id : solana_pubkey.Pubkey) (runtime : R × List (CallRecord R))
    (accounts : Slice solana_account_info.AccountInfo) (token_start : Usize)
    (p : pair_forest.DepositTransferPlanV1)
    (answer : core.result.Result Unit solana_program_error.ProgramError)
    (final : R × List (CallRecord R))
    (h : pair_forest.settle_deposit_transfer_v1 (logged inst) program_id runtime accounts token_start p = .ok (answer, final))
    (hi : ForeignPoolLog pool runtime)
    (hp : DepositPlanForeign pool p) :
    ForeignPoolLog pool final := by
  cases p with
  | Spl sp =>
    unfold pair_forest.settle_deposit_transfer_v1 at h
    trace_steps h
    all_goals
      try (have he := congrArg Prod.snd (Result.ok_injective h); cases he)
      first
      | exact hi
      | exact invoke_copy_two_foreign pool inst _ _ _ _ _ _ _ (by assumption) hi hp
  | Native np =>
    unfold pair_forest.settle_deposit_transfer_v1 at h
    trace_steps h
    all_goals
      try (have he := congrArg Prod.snd (Result.ok_injective h); cases he)
      first
      | exact hi
      | exact invoke_foreign pool inst _ _ _ _ _ (by assumption) hi hp
      | exact invoke_copy_foreign pool inst _ _ _ _ _ _ (by assumption) hi hp
      | exact invoke_copy_two_foreign pool inst _ _ _ _ _ _ _ (by assumption) hi hp

private theorem rootWrites_only_writes {R : Type}
    (pa : solana_account_info.AccountInfo) (pw : pair_forest.RootPageWriteV1)
    (initial out : List (Entry R))
    (h : rootWrites pa pw initial = .ok (.Ok (), out)) :
    ∀ e ∈ out, e ∈ initial ∨ ∃ a lo hi b ans, e = .WRITE a lo hi b ans := by
  cases pw <;> unfold rootWrites write emit at h
  all_goals
    simp only [Aeneas.Std.lift, bind_ok] at h
    trace_steps h
    all_goals
      have he2 := Result.ok_injective h
      cases he2
      intro e heOut
      simp only [List.append_assoc, List.mem_append, List.mem_singleton] at heOut
      first
      | (rcases heOut with h1 | h2
         · exact Or.inl h1
         · exact Or.inr ⟨_, _, _, _, _, h2⟩)
      | (rcases heOut with h1 | h2 | h3
         · exact Or.inl h1
         · exact Or.inr ⟨_, _, _, _, _, h2⟩
         · exact Or.inr ⟨_, _, _, _, _, h3⟩)

private theorem depositWrites_only_writes {R : Type}
    (accounts : Slice solana_account_info.AccountInfo)
    (writable : Usize) (created : Option Usize)
    (mode : pair_forest.PairForestDepositPageModeV1)
    (inputs : pair_forest.DepositInputsV1) (initial out : List (Entry R))
    (h : depositWrites accounts writable created mode inputs initial = .ok (.Ok (), out)) :
    ∀ e ∈ out, e ∈ initial ∨ ∃ a lo hi b ans, e = .WRITE a lo hi b ans := by
  unfold depositWrites write emit at h
  trace_steps h
  all_goals
    try casesm* _ × _
    try casesm* Unit
    simp only [Aeneas.Std.lift, Result.ok.injEq] at *
    subst_vars
    intro e heOut
    have hRW := rootWrites_only_writes (R := R) _ _ _ _ (by assumption) e heOut
    rcases hRW with hOld | hW
    · simp only [List.mem_append, List.mem_singleton] at hOld
      rcases hOld with hInit | hLane
      · exact Or.inl hInit
      · exact Or.inr ⟨_, _, _, _, _, hLane⟩
    · exact Or.inr hW

theorem deposit_cpis_foreign {R : Type} (builders : SystemBuilders12)
    (pool token : solana_pubkey.Pubkey)
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
    (hPoolNeTok : pool ≠ token)
    (hTok : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (inst : processor.PoolCpiRuntimeV1 R)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (rent : solana_rent.Rent) (r s : R) (out : List (Entry R))
    (h : depositTrace inst pool accounts data rent r [] = .ok ((.Ok (), s), out)) :
    (∀ c, .pool c ∈ out → (instruction c).program_id ≠ pool) ∧
    (∀ c, .verifier c ∉ out) := by
  unfold depositTrace at h
  repeat' (trace_steps h; casesm _ × _)
  all_goals trace_steps h
  all_goals
    have he := Result.ok_injective h
    try casesm* _ × _
    cases he
    try casesm* Unit
    simp only [Result.ok.injEq] at *
    subst_vars
    unfold prepare_deposit_writable_page_v1Trace settle_deposit_transfer_v1Trace at *
    obtain ⟨pre, hPrep, hPreEq⟩ := collect_inv _ Entry.pool [] _ _ _ (by assumption)
    obtain ⟨post, hSettle, hPostEq⟩ := collect_inv _ Entry.pool _ _ _ _ (by assumption)
    simp only [List.nil_append] at hPreEq
    have hPreF : ForeignPoolLog pool (_, pre) :=
      foreign_prepare_deposit_writable_page builders pool hPoolNeSys inst _ _ _ _ _ _ _ _ _ _ _ hPrep
        (fun _ hm => nomatch hm)
    have hPlanF := deposit_plan_foreign builders pool token hPoolNeSys hPoolNeTok hTok _ _ _ _ _ _ _ (by assumption)
    have hAdjF := adjust_deposit_plan_foreign pool _ _ _ (by assumption) hPlanF
    have hPostF : ForeignPoolLog pool (_, post) :=
      foreign_settle_deposit_transfer pool inst _ _ _ _ _ _ _ hSettle (fun _ hm => nomatch hm) hAdjF
    have hOnly := depositWrites_only_writes accounts _ _ _ _ _ _ (by assumption)
    constructor
    · intro c hc
      rcases hOnly (.pool c) hc with hOld | ⟨_, _, _, _, _, hbad⟩
      · rw [hPostEq, hPreEq] at hOld
        rcases List.mem_append.mp hOld with h1 | h2
        · obtain ⟨call, hcm, heq⟩ := List.mem_map.mp h1
          injection heq with hEq; subst hEq; exact hPreF call hcm
        · obtain ⟨call, hcm, heq⟩ := List.mem_map.mp h2
          injection heq with hEq; subst hEq; exact hPostF call hcm
      · cases hbad
    · intro c hc
      rcases hOnly (.verifier c) hc with hOld | ⟨_, _, _, _, _, hbad⟩
      · rw [hPostEq, hPreEq] at hOld
        rcases List.mem_append.mp hOld with h1 | h2
        · obtain ⟨_, _, heq⟩ := List.mem_map.mp h1; cases heq
        · obtain ⟨_, _, heq⟩ := List.mem_map.mp h2; cases heq
      · cases hbad

theorem checkpoint_cpis_foreign {R : Type} (builders : SystemBuilders12)
    (pool : solana_pubkey.Pubkey)
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
    (inst : processor.PoolCpiRuntimeV1 R)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (rent : solana_rent.Rent) (r s : R) (out : List (Entry R))
    (h : checkpointTrace inst pool accounts data rent r [] = .ok ((.Ok (), s), out)) :
    (∀ c, .pool c ∈ out → (instruction c).program_id ≠ pool) ∧
    (∀ c, .verifier c ∉ out) := by
  unfold checkpointTrace at h
  trace_steps h
  all_goals
    try casesm* _ × _
    trace_steps h
    have he := Result.ok_injective h
    try casesm* _ × _
    cases he
    try casesm* Unit
    simp only [Aeneas.Std.lift, Result.ok.injEq] at *
    subst_vars
    unfold create_checkpoint_account_if_needed_v1Trace at *
    obtain ⟨calls, hCreate, hLogEq⟩ := collect_inv _ Entry.pool [] _ _ _ (by assumption)
    simp only [List.nil_append] at hLogEq
    have hCallsF : ForeignPoolLog pool (s, calls) := by
      unfold pair_forest.create_checkpoint_account_if_needed_v1 at hCreate
      accepted_steps hCreate
      all_goals
        try casesm* _ × _
        try (have he := Result.ok_injective hCreate; cases he)
        first
        | (intro _ hm; exact False.elim (List.not_mem_nil hm))
        | exact foreign_create_or_allocate_pda_copy builders pool hPoolNeSys inst _ _ _ _ _ _ _ _ _ (by assumption)
            (fun _ hm => False.elim (List.not_mem_nil hm))
    obtain ⟨_, _, _, _, _, _, hOutEq⟩ := checkpoint_suffix (R := R) _ _ _ _ _ _ _ (by assumption)
    rw [hOutEq, hLogEq]
    constructor
    · intro c hc
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with hOld | h1 | h2
      · rcases List.mem_map.mp hOld with ⟨call, hcm, heq⟩
        injection heq with hEq
        subst hEq
        exact hCallsF call hcm
      · exact nomatch h1
      · exact nomatch h2
    · intro c hc
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with hOld | h1 | h2
      · rcases List.mem_map.mp hOld with ⟨_, _, heq⟩; exact nomatch heq
      · exact nomatch h1
      · exact nomatch h2

theorem foreign_create_or_allocate_pda {R : Type}
    (builders : SystemBuilders12) (pool : solana_pubkey.Pubkey)
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
    (inst : processor.PoolCpiRuntimeV1 R)
    {runtime : R × List (CallRecord R)} {payer : solana_account_info.AccountInfo}
    {payer_owner : solana_pubkey.Pubkey} {account system_program_account : solana_account_info.AccountInfo}
    {exact_bytes : Usize} {owner : solana_pubkey.Pubkey} {signer_seeds : Slice (Slice U8)}
    {answer : core.result.Result Unit solana_program_error.ProgramError}
    {final : R × List (CallRecord R)}
    (h : processor.create_or_allocate_pda_v1 (logged inst) runtime
      payer payer_owner account system_program_account exact_bytes owner signer_seeds = .ok (answer, final))
    (hi : ForeignPoolLog pool runtime) : ForeignPoolLog pool final := by
  unfold processor.create_or_allocate_pda_v1 at h
  accepted_steps h
  all_goals
    try (have he := Result.ok_injective h; cases he)
    repeat' first
      | exact hi
      | (apply invoke_foreign pool inst _ _ _ _ _ (by assumption) _
           (system_built_ne_pool builders pool hPoolNeSys _ (.transfer _ _ _ (by assumption))))
      | (apply invoke_signed_foreign pool inst _ _ _ _ _ _ (by assumption) _
           (system_built_ne_pool builders pool hPoolNeSys _ (.create _ _ _ _ _ (by assumption))))
      | (apply invoke_signed_foreign pool inst _ _ _ _ _ _ (by assumption) _
           (system_built_ne_pool builders pool hPoolNeSys _ (.allocate _ _ (by assumption))))
      | (apply invoke_signed_foreign pool inst _ _ _ _ _ _ (by assumption) _
           (system_built_ne_pool builders pool hPoolNeSys _ (.assign _ _ (by assumption))))

theorem foreign_initialize_vault_account {R : Type}
    (builders : SystemBuilders12) (pool token : solana_pubkey.Pubkey)
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
    (hPoolNeTok : pool ≠ token)
    (hTok : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (inst : processor.PoolCpiRuntimeV1 R)
    {runtime : R × List (CallRecord R)} {program_id poolKey : solana_pubkey.Pubkey}
    {mint vault_account token_program payer : solana_account_info.AccountInfo}
    {payer_owner : solana_pubkey.Pubkey} {system_program_account : solana_account_info.AccountInfo}
    {preparation : processor.VaultPreparationV1}
    {answer : core.result.Result Unit solana_program_error.ProgramError}
    {final : R × List (CallRecord R)}
    (h : processor.initialize_vault_account (logged inst) runtime program_id poolKey
      mint vault_account token_program payer payer_owner system_program_account preparation = .ok (answer, final))
    (hi : ForeignPoolLog pool runtime) : ForeignPoolLog pool final := by
  unfold processor.initialize_vault_account at h
  accepted_steps h
  all_goals
    try (have he := Result.ok_injective h; cases he)
    first
    | exact hi
    | exact foreign_create_or_allocate_pda builders pool hPoolNeSys inst (by assumption) hi
    | (apply invoke_copy_foreign pool inst _ _ _ _ _ _ (by assumption)
         (foreign_create_or_allocate_pda builders pool hPoolNeSys inst (by assumption) hi)
       have hEq : _ = token := Result.ok_injective ((by assumption : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok _).symm.trans hTok)
       change _ ≠ pool
       rw [hEq]
       exact Ne.symm hPoolNeTok)

theorem foreign_initialize_native_vault_account {R : Type}
    (builders : SystemBuilders12) (pool : solana_pubkey.Pubkey)
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
    (inst : processor.PoolCpiRuntimeV1 R)
    {runtime : R × List (CallRecord R)} {program_id poolKey : solana_pubkey.Pubkey}
    {vault_account payer : solana_account_info.AccountInfo}
    {payer_owner : solana_pubkey.Pubkey} {system_program_account : solana_account_info.AccountInfo}
    {preparation : processor.VaultPreparationV1} {rent : solana_rent.Rent}
    {answer : core.result.Result Unit solana_program_error.ProgramError}
    {final : R × List (CallRecord R)}
    (h : processor.initialize_native_vault_account (logged inst) runtime program_id poolKey
      vault_account payer payer_owner system_program_account preparation rent = .ok (answer, final))
    (hi : ForeignPoolLog pool runtime) : ForeignPoolLog pool final := by
  unfold processor.initialize_native_vault_account at h
  accepted_steps h
  all_goals
    try (have he := Result.ok_injective h; cases he)
    first
    | exact hi
    | exact foreign_create_or_allocate_pda_copy_owner_and_account builders pool hPoolNeSys inst _ _ _ _ _ _ _ _ _ _ (by assumption) hi

theorem foreign_create_initialize_lane_if_needed {R : Type}
    (builders : SystemBuilders12) (pool : solana_pubkey.Pubkey)
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
    (inst : processor.PoolCpiRuntimeV1 R)
    {program_id : solana_pubkey.Pubkey} {accounts : Slice solana_account_info.AccountInfo}
    {plan : pair_forest.InitializePlanV1} {lane : Usize}
    {payer_owner_after_creation : Option solana_pubkey.Pubkey}
    {runtime : R × List (CallRecord R)}
    {answer : core.result.Result (Option solana_pubkey.Pubkey × Option account_write.AccountCopyV1)
      solana_program_error.ProgramError}
    {final : R × List (CallRecord R)}
    (h : pair_forest.create_initialize_lane_if_needed_v1 (logged inst) program_id accounts plan lane
      payer_owner_after_creation runtime = .ok (answer, final))
    (hi : ForeignPoolLog pool runtime) : ForeignPoolLog pool final := by
  unfold pair_forest.create_initialize_lane_if_needed_v1 at h
  accepted_steps h
  all_goals
    try (have he := Result.ok_injective h; cases he)
    first
    | exact hi
    | exact foreign_create_or_allocate_pda_copy_owner_and_account builders pool hPoolNeSys inst _ _ _ _ _ _ _ _ _ _ (by assumption) hi

theorem foreign_create_native_initialize_lane_if_needed {R : Type}
    (builders : SystemBuilders12) (pool : solana_pubkey.Pubkey)
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
    (inst : processor.PoolCpiRuntimeV1 R)
    {program_id : solana_pubkey.Pubkey} {accounts : Slice solana_account_info.AccountInfo}
    {plan : pair_forest.InitializePlanV1} {lane : Usize}
    {payer_owner_after_creation : Option solana_pubkey.Pubkey}
    {runtime : R × List (CallRecord R)}
    {answer : core.result.Result (Option solana_pubkey.Pubkey × Option account_write.AccountCopyV1)
      solana_program_error.ProgramError}
    {final : R × List (CallRecord R)}
    (h : pair_forest.create_native_initialize_lane_if_needed_v1 (logged inst) program_id accounts plan lane
      payer_owner_after_creation runtime = .ok (answer, final))
    (hi : ForeignPoolLog pool runtime) : ForeignPoolLog pool final := by
  unfold pair_forest.create_native_initialize_lane_if_needed_v1 at h
  accepted_steps h
  all_goals
    try (have he := Result.ok_injective h; cases he)
    first
    | exact hi
    | exact foreign_create_or_allocate_pda_copy_owner_and_account builders pool hPoolNeSys inst _ _ _ _ _ _ _ _ _ _ (by assumption) hi

private theorem foreign_pda_step {R : Type}
    (builders : SystemBuilders12) (pool : solana_pubkey.Pubkey)
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
    (inst : processor.PoolCpiRuntimeV1 R)
    {runtime : R × List (CallRecord R)} {payer : solana_account_info.AccountInfo}
    {payer_owner : solana_pubkey.Pubkey} {account system_program_account : solana_account_info.AccountInfo}
    {exact_bytes : Usize} {owner : solana_pubkey.Pubkey} {signer_seeds : Slice (Slice U8)}
    {ans : core.result.Result (solana_pubkey.Pubkey × account_write.AccountCopyV1)
      solana_program_error.ProgramError}
    {fin : R × List (CallRecord R)}
    (h : processor.create_or_allocate_pda_copy_owner_and_account_v1 (logged inst) runtime
      payer payer_owner account system_program_account exact_bytes owner signer_seeds = .ok (ans, fin))
    (hi : ForeignPoolLog pool runtime) : ForeignPoolLog pool fin :=
  foreign_create_or_allocate_pda_copy_owner_and_account builders pool hPoolNeSys inst
    runtime payer payer_owner account system_program_account exact_bytes owner signer_seeds ans fin h hi

theorem foreign_create_initialize_accounts {R : Type}
    (builders : SystemBuilders12) (pool token : solana_pubkey.Pubkey)
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
    (hPoolNeTok : pool ≠ token)
    (hTok : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (inst : processor.PoolCpiRuntimeV1 R)
    {program_id : solana_pubkey.Pubkey} {accounts : Slice solana_account_info.AccountInfo}
    {plan : pair_forest.InitializePlanV1} {runtime : R × List (CallRecord R)}
    {answer : core.result.Result pair_forest.InitializeCreatedV1 solana_program_error.ProgramError}
    {final : R × List (CallRecord R)}
    (h : pair_forest.create_initialize_accounts_v1 (logged inst) program_id accounts plan runtime = .ok (answer, final))
    (hi : ForeignPoolLog pool runtime) : ForeignPoolLog pool final := by
  unfold pair_forest.create_initialize_accounts_v1 at h
  obtain ⟨ai, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨ai1, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨ai2, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨ai3, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨ai4, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨ai5, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨b, _, h⟩ := bind_ok_inv _ _ _ h
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨⟨r0, rt1⟩, h0, h⟩ := bind_ok_inv _ _ _ h
    have hi := foreign_create_initialize_lane_if_needed builders pool hPoolNeSys inst h0 hi
    cases r0 with
    | Err _ => cases Result.ok_injective h; exact hi
    | Ok _ =>
      obtain ⟨⟨r1, rt2⟩, h1, h⟩ := bind_ok_inv _ _ _ h
      have hi := foreign_create_initialize_lane_if_needed builders pool hPoolNeSys inst h1 hi
      cases r1 with
      | Err _ => cases Result.ok_injective h; exact hi
      | Ok _ =>
        obtain ⟨⟨r2, rt3⟩, h2, h⟩ := bind_ok_inv _ _ _ h
        have hi := foreign_create_initialize_lane_if_needed builders pool hPoolNeSys inst h2 hi
        cases r2 with
        | Err _ => cases Result.ok_injective h; exact hi
        | Ok _ =>
          obtain ⟨⟨r3, rt4⟩, h3, h⟩ := bind_ok_inv _ _ _ h
          have hi := foreign_create_initialize_lane_if_needed builders pool hPoolNeSys inst h3 hi
          cases r3 with
          | Err _ => cases Result.ok_injective h; exact hi
          | Ok _ =>
            obtain ⟨⟨r4, rt5⟩, h4, h⟩ := bind_ok_inv _ _ _ h
            have hi := foreign_create_initialize_lane_if_needed builders pool hPoolNeSys inst h4 hi
            cases r4 with
            | Err _ => cases Result.ok_injective h; exact hi
            | Ok _ =>
              obtain ⟨⟨r5, rt6⟩, h5, h⟩ := bind_ok_inv _ _ _ h
              have hi := foreign_create_initialize_lane_if_needed builders pool hPoolNeSys inst h5 hi
              cases r5 with
              | Err _ => cases Result.ok_injective h; exact hi
              | Ok _ =>
                obtain ⟨⟨r6, rt7⟩, h6, h⟩ := bind_ok_inv _ _ _ h
                have hi := foreign_create_initialize_lane_if_needed builders pool hPoolNeSys inst h6 hi
                cases r6 with
                | Err _ => cases Result.ok_injective h; exact hi
                | Ok _ =>
                  obtain ⟨⟨r7, rt8⟩, h7, h⟩ := bind_ok_inv _ _ _ h
                  have hi := foreign_create_initialize_lane_if_needed builders pool hPoolNeSys inst h7 hi
                  cases r7 with
                  | Err _ => cases Result.ok_injective h; exact hi
                  | Ok _ =>
                    obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
                    obtain ⟨⟨r8, rt9⟩, h8, h⟩ := bind_ok_inv _ _ _ h
                    have hi := foreign_initialize_vault_account builders pool token hPoolNeSys hPoolNeTok hTok inst h8 hi
                    cases r8 with
                    | Err _ => cases Result.ok_injective h; exact hi
                    | Ok _ => cases Result.ok_injective h; exact hi
  | true =>
    simp only [↓reduceIte] at h
    obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨⟨r, rt0⟩, hPda, h⟩ := bind_ok_inv _ _ _ h
    have hi := foreign_pda_step builders pool hPoolNeSys inst hPda hi
    obtain ⟨cf, _, h⟩ := bind_ok_inv _ _ _ h
    cases cf with
    | Break _ =>
      obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
      cases Result.ok_injective h
      exact hi
    | Continue _ =>
      obtain ⟨⟨r0, rt1⟩, h0, h⟩ := bind_ok_inv _ _ _ h
      have hi := foreign_create_initialize_lane_if_needed builders pool hPoolNeSys inst h0 hi
      cases r0 with
      | Err _ => cases Result.ok_injective h; exact hi
      | Ok _ =>
        obtain ⟨⟨r1, rt2⟩, h1, h⟩ := bind_ok_inv _ _ _ h
        have hi := foreign_create_initialize_lane_if_needed builders pool hPoolNeSys inst h1 hi
        cases r1 with
        | Err _ => cases Result.ok_injective h; exact hi
        | Ok _ =>
          obtain ⟨⟨r2, rt3⟩, h2, h⟩ := bind_ok_inv _ _ _ h
          have hi := foreign_create_initialize_lane_if_needed builders pool hPoolNeSys inst h2 hi
          cases r2 with
          | Err _ => cases Result.ok_injective h; exact hi
          | Ok _ =>
            obtain ⟨⟨r3, rt4⟩, h3, h⟩ := bind_ok_inv _ _ _ h
            have hi := foreign_create_initialize_lane_if_needed builders pool hPoolNeSys inst h3 hi
            cases r3 with
            | Err _ => cases Result.ok_injective h; exact hi
            | Ok _ =>
              obtain ⟨⟨r4, rt5⟩, h4, h⟩ := bind_ok_inv _ _ _ h
              have hi := foreign_create_initialize_lane_if_needed builders pool hPoolNeSys inst h4 hi
              cases r4 with
              | Err _ => cases Result.ok_injective h; exact hi
              | Ok _ =>
                obtain ⟨⟨r5, rt6⟩, h5, h⟩ := bind_ok_inv _ _ _ h
                have hi := foreign_create_initialize_lane_if_needed builders pool hPoolNeSys inst h5 hi
                cases r5 with
                | Err _ => cases Result.ok_injective h; exact hi
                | Ok _ =>
                  obtain ⟨⟨r6, rt7⟩, h6, h⟩ := bind_ok_inv _ _ _ h
                  have hi := foreign_create_initialize_lane_if_needed builders pool hPoolNeSys inst h6 hi
                  cases r6 with
                  | Err _ => cases Result.ok_injective h; exact hi
                  | Ok _ =>
                    obtain ⟨⟨r7, rt8⟩, h7, h⟩ := bind_ok_inv _ _ _ h
                    have hi := foreign_create_initialize_lane_if_needed builders pool hPoolNeSys inst h7 hi
                    cases r7 with
                    | Err _ => cases Result.ok_injective h; exact hi
                    | Ok _ =>
                      obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
                      obtain ⟨⟨r8, rt9⟩, h8, h⟩ := bind_ok_inv _ _ _ h
                      have hi := foreign_initialize_vault_account builders pool token hPoolNeSys hPoolNeTok hTok inst h8 hi
                      cases r8 with
                      | Err _ => cases Result.ok_injective h; exact hi
                      | Ok _ => cases Result.ok_injective h; exact hi

theorem foreign_create_native_initialize_accounts {R : Type}
    (builders : SystemBuilders12) (pool : solana_pubkey.Pubkey)
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
    (inst : processor.PoolCpiRuntimeV1 R)
    {program_id : solana_pubkey.Pubkey} {accounts : Slice solana_account_info.AccountInfo}
    {plan : pair_forest.InitializePlanV1} {rent : solana_rent.Rent} {runtime : R × List (CallRecord R)}
    {answer : core.result.Result pair_forest.InitializeCreatedV1 solana_program_error.ProgramError}
    {final : R × List (CallRecord R)}
    (h : pair_forest.create_native_initialize_accounts_v1 (logged inst) program_id accounts plan rent runtime = .ok (answer, final))
    (hi : ForeignPoolLog pool runtime) : ForeignPoolLog pool final := by
  unfold pair_forest.create_native_initialize_accounts_v1 at h
  obtain ⟨ai, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨ai1, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨ai2, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨ai3, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨b, _, h⟩ := bind_ok_inv _ _ _ h
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨⟨r0, rt1⟩, h0, h⟩ := bind_ok_inv _ _ _ h
    have hi := foreign_create_native_initialize_lane_if_needed builders pool hPoolNeSys inst h0 hi
    cases r0 with
    | Err _ => cases Result.ok_injective h; exact hi
    | Ok _ =>
      obtain ⟨⟨r1, rt2⟩, h1, h⟩ := bind_ok_inv _ _ _ h
      have hi := foreign_create_native_initialize_lane_if_needed builders pool hPoolNeSys inst h1 hi
      cases r1 with
      | Err _ => cases Result.ok_injective h; exact hi
      | Ok _ =>
        obtain ⟨⟨r2, rt3⟩, h2, h⟩ := bind_ok_inv _ _ _ h
        have hi := foreign_create_native_initialize_lane_if_needed builders pool hPoolNeSys inst h2 hi
        cases r2 with
        | Err _ => cases Result.ok_injective h; exact hi
        | Ok _ =>
          obtain ⟨⟨r3, rt4⟩, h3, h⟩ := bind_ok_inv _ _ _ h
          have hi := foreign_create_native_initialize_lane_if_needed builders pool hPoolNeSys inst h3 hi
          cases r3 with
          | Err _ => cases Result.ok_injective h; exact hi
          | Ok _ =>
            obtain ⟨⟨r4, rt5⟩, h4, h⟩ := bind_ok_inv _ _ _ h
            have hi := foreign_create_native_initialize_lane_if_needed builders pool hPoolNeSys inst h4 hi
            cases r4 with
            | Err _ => cases Result.ok_injective h; exact hi
            | Ok _ =>
              obtain ⟨⟨r5, rt6⟩, h5, h⟩ := bind_ok_inv _ _ _ h
              have hi := foreign_create_native_initialize_lane_if_needed builders pool hPoolNeSys inst h5 hi
              cases r5 with
              | Err _ => cases Result.ok_injective h; exact hi
              | Ok _ =>
                obtain ⟨⟨r6, rt7⟩, h6, h⟩ := bind_ok_inv _ _ _ h
                have hi := foreign_create_native_initialize_lane_if_needed builders pool hPoolNeSys inst h6 hi
                cases r6 with
                | Err _ => cases Result.ok_injective h; exact hi
                | Ok _ =>
                  obtain ⟨⟨r7, rt8⟩, h7, h⟩ := bind_ok_inv _ _ _ h
                  have hi := foreign_create_native_initialize_lane_if_needed builders pool hPoolNeSys inst h7 hi
                  cases r7 with
                  | Err _ => cases Result.ok_injective h; exact hi
                  | Ok _ =>
                    obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
                    obtain ⟨⟨r8, rt9⟩, h8, h⟩ := bind_ok_inv _ _ _ h
                    have hi := foreign_initialize_native_vault_account builders pool hPoolNeSys inst h8 hi
                    cases r8 with
                    | Err _ => cases Result.ok_injective h; exact hi
                    | Ok _ => cases Result.ok_injective h; exact hi
  | true =>
    simp only [↓reduceIte] at h
    obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨⟨r, rt0⟩, hPda, h⟩ := bind_ok_inv _ _ _ h
    have hi := foreign_pda_step builders pool hPoolNeSys inst hPda hi
    obtain ⟨cf, _, h⟩ := bind_ok_inv _ _ _ h
    cases cf with
    | Break _ =>
      obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
      cases Result.ok_injective h
      exact hi
    | Continue _ =>
      obtain ⟨⟨r0, rt1⟩, h0, h⟩ := bind_ok_inv _ _ _ h
      have hi := foreign_create_native_initialize_lane_if_needed builders pool hPoolNeSys inst h0 hi
      cases r0 with
      | Err _ => cases Result.ok_injective h; exact hi
      | Ok _ =>
        obtain ⟨⟨r1, rt2⟩, h1, h⟩ := bind_ok_inv _ _ _ h
        have hi := foreign_create_native_initialize_lane_if_needed builders pool hPoolNeSys inst h1 hi
        cases r1 with
        | Err _ => cases Result.ok_injective h; exact hi
        | Ok _ =>
          obtain ⟨⟨r2, rt3⟩, h2, h⟩ := bind_ok_inv _ _ _ h
          have hi := foreign_create_native_initialize_lane_if_needed builders pool hPoolNeSys inst h2 hi
          cases r2 with
          | Err _ => cases Result.ok_injective h; exact hi
          | Ok _ =>
            obtain ⟨⟨r3, rt4⟩, h3, h⟩ := bind_ok_inv _ _ _ h
            have hi := foreign_create_native_initialize_lane_if_needed builders pool hPoolNeSys inst h3 hi
            cases r3 with
            | Err _ => cases Result.ok_injective h; exact hi
            | Ok _ =>
              obtain ⟨⟨r4, rt5⟩, h4, h⟩ := bind_ok_inv _ _ _ h
              have hi := foreign_create_native_initialize_lane_if_needed builders pool hPoolNeSys inst h4 hi
              cases r4 with
              | Err _ => cases Result.ok_injective h; exact hi
              | Ok _ =>
                obtain ⟨⟨r5, rt6⟩, h5, h⟩ := bind_ok_inv _ _ _ h
                have hi := foreign_create_native_initialize_lane_if_needed builders pool hPoolNeSys inst h5 hi
                cases r5 with
                | Err _ => cases Result.ok_injective h; exact hi
                | Ok _ =>
                  obtain ⟨⟨r6, rt7⟩, h6, h⟩ := bind_ok_inv _ _ _ h
                  have hi := foreign_create_native_initialize_lane_if_needed builders pool hPoolNeSys inst h6 hi
                  cases r6 with
                  | Err _ => cases Result.ok_injective h; exact hi
                  | Ok _ =>
                    obtain ⟨⟨r7, rt8⟩, h7, h⟩ := bind_ok_inv _ _ _ h
                    have hi := foreign_create_native_initialize_lane_if_needed builders pool hPoolNeSys inst h7 hi
                    cases r7 with
                    | Err _ => cases Result.ok_injective h; exact hi
                    | Ok _ =>
                      obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
                      obtain ⟨⟨r8, rt9⟩, h8, h⟩ := bind_ok_inv _ _ _ h
                      have hi := foreign_initialize_native_vault_account builders pool hPoolNeSys inst h8 hi
                      cases r8 with
                      | Err _ => cases Result.ok_injective h; exact hi
                      | Ok _ => cases Result.ok_injective h; exact hi

private theorem initializeWrites_only_writes {R : Type}
    (accounts : Slice solana_account_info.AccountInfo)
    (created : pair_forest.InitializeCreatedV1) (master : Array U8 384#usize)
    (lanes : Slice (Array U8 768#usize)) (initial out : List (Entry R))
    (h : initializeWrites accounts created master lanes initial = .ok (.Ok (), out)) :
    ∀ e ∈ out, e ∈ initial ∨ ∃ a lo hi b ans, e = .WRITE a lo hi b ans := by
  unfold initializeWrites write emit at h
  trace_steps h
  all_goals
    have he := Result.ok_injective h
    try casesm* _ × _
    cases he
    try casesm* Unit
    subst_vars
    intro e heOut
    simp only [List.append_assoc, List.mem_append, List.mem_singleton] at heOut
    rcases heOut with hInit | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9
    · exact Or.inl hInit
    · exact Or.inr ⟨_, _, _, _, _, h1⟩
    · exact Or.inr ⟨_, _, _, _, _, h2⟩
    · exact Or.inr ⟨_, _, _, _, _, h3⟩
    · exact Or.inr ⟨_, _, _, _, _, h4⟩
    · exact Or.inr ⟨_, _, _, _, _, h5⟩
    · exact Or.inr ⟨_, _, _, _, _, h6⟩
    · exact Or.inr ⟨_, _, _, _, _, h7⟩
    · exact Or.inr ⟨_, _, _, _, _, h8⟩
    · exact Or.inr ⟨_, _, _, _, _, h9⟩

/-- Every CPI in a successful `initializeTrace` (`AS8I`, both SPL and Native) targets
either System or Legacy SPL Token (`≠ pool`), and there are zero verifier CPIs. -/
theorem initialize_cpis_foreign {R : Type} (builders : SystemBuilders12)
    (pool token : solana_pubkey.Pubkey)
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
    (hPoolNeTok : pool ≠ token)
    (hTok : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (inst : processor.PoolCpiRuntimeV1 R)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (rent : solana_rent.Rent) (r s : R) (out : List (Entry R))
    (h : initializeTrace inst pool accounts data rent r [] = .ok ((.Ok (), s), out)) :
    (∀ c, .pool c ∈ out → (instruction c).program_id ≠ pool) ∧
    (∀ c, .verifier c ∉ out) := by
  unfold initializeTrace nativeInitializeTrace at h
  trace_steps h
  all_goals
    try casesm* _ × _
    trace_steps h
    have he := Result.ok_injective h
    try casesm* _ × _
    cases he
    try casesm* Unit
    simp only [Aeneas.Std.lift, Result.ok.injEq] at *
    subst_vars
    try unfold create_initialize_accounts_v1Trace at *
    try unfold create_native_initialize_accounts_v1Trace at *
    obtain ⟨calls, source, logEq⟩ := collect_inv _ Entry.pool [] _ _ _ (by assumption)
    simp only [List.nil_append] at logEq
    have hCallsF : ForeignPoolLog pool (s, calls) := by
      first
      | exact foreign_create_initialize_accounts builders pool token hPoolNeSys hPoolNeTok hTok inst
          source (fun _ hm => nomatch hm)
      | exact foreign_create_native_initialize_accounts builders pool hPoolNeSys inst
          source (fun _ hm => nomatch hm)
    have hOnly := initializeWrites_only_writes accounts _ _ _ _ _ (by assumption)
    constructor
    · intro c hc
      rcases hOnly (.pool c) hc with hOld | ⟨_, _, _, _, _, hbad⟩
      · rw [logEq] at hOld
        obtain ⟨call, hcm, heq⟩ := List.mem_map.mp hOld
        injection heq with hEq; subst hEq; exact hCallsF call hcm
      · cases hbad
    · intro c hc
      rcases hOnly (.verifier c) hc with hOld | ⟨_, _, _, _, _, hbad⟩
      · rw [logEq] at hOld
        obtain ⟨_, _, heq⟩ := List.mem_map.mp hOld; cases heq
      · cases hbad

def verifierIx {V : Type} : VerifierRecord V → solana_instruction.Instruction
  | .invoke_for_return_data _ _ ix _ _ => ix

/-- **Subgoal (ii) — LAMPORTS (generic fold lemma)**:
For ANY Pool execution log `log` whose:
- every `.pool c ∈ log` has `(instruction c).program_id ≠ pool`,
- every `.verifier c ∈ log` has `(verifierIx c).program_id ≠ pool` (or is framed),
- every `.WRITE a start stop bytes answer ∈ log` has `a.key ≠ k` (from
  `every_write_source` + Subgoal (i)),
under the ADOPTED `PoolCpiOwnerWriteRow` (`CandidateRuntimePoolOwnerWrite`,
lamport clause: non-owner may only credit) and ADOPTED `poolFrame12 w`,
NO lamport debit occurs on `k`: `(before k).copied_lamports.val ≤ (fold u s v w before log k).copied_lamports.val`.
(In SPL `TxClassFee58`, `transfer_lamports_v1` is never called in any constructor.) -/
theorem subgoal_ii_no_marker_lamport_debit {R : Type}
    (pool : solana_pubkey.Pubkey)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (ownerRow : PoolCpiOwnerWriteRow pool u s v)
    (writeFrame : AspisContracts.AccountWriteBoundary.poolFrame12 w)
    (before : PhysicalAccountState) (k : solana_pubkey.Pubkey)
    (log : List (Entry R))
    (hPoolCpi : ∀ c, .pool c ∈ log → (instruction c).program_id ≠ pool)
    (hVerCpi : ∀ c, .verifier c ∈ log → (verifierIx c).program_id ≠ pool)
    (hWriteExcl : ∀ a start stop bytes answer, .WRITE a start stop bytes answer ∈ log → a.key ≠ k)
    (hOwn : (before k).copied_owner = pool) :
    (before k).copied_lamports.val ≤ (fold u s v w before log k).copied_lamports.val ∧
    (fold u s v w before log k).copied_owner = pool ∧
    (fold u s v w before log k).copied_data = (before k).copied_data := by
  induction log generalizing before with
  | nil => exact ⟨Nat.le_refl _, hOwn, rfl⟩
  | cons e rest ih =>
    have hPoolRest : ∀ c, .pool c ∈ rest → (instruction c).program_id ≠ pool :=
      fun c hc => hPoolCpi c (List.mem_cons_of_mem _ hc)
    have hVerRest : ∀ c, .verifier c ∈ rest → (verifierIx c).program_id ≠ pool :=
      fun c hc => hVerCpi c (List.mem_cons_of_mem _ hc)
    have hWriteRest : ∀ a lo hi b ans, .WRITE a lo hi b ans ∈ rest → a.key ≠ k :=
      fun a lo hi b ans hm => hWriteExcl a lo hi b ans (List.mem_cons_of_mem _ hm)
    have hStep :
        (before k).copied_lamports.val ≤ (effect u s v w before e k).copied_lamports.val ∧
        (effect u s v w before e k).copied_owner = pool ∧
        (effect u s v w before e k).copied_data = (before k).copied_data := by
      cases e with
      | pool c =>
        have hNe := hPoolCpi c List.mem_cons_self
        have hRow := ownerRow (instruction c) before k hOwn hNe
        cases c with
        | invoke _ _ ix infos _ =>
          have h := hRow.1 infos
          exact ⟨h.2.2, h.2.1.trans hOwn, h.1⟩
        | invoke_signed _ _ ix infos seeds _ =>
          have h := hRow.2.1 infos seeds
          exact ⟨h.2.2, h.2.1.trans hOwn, h.1⟩
        | invoke_copy_v1 _ _ ix infos _ _ =>
          have h := hRow.1 infos
          exact ⟨h.2.2, h.2.1.trans hOwn, h.1⟩
        | invoke_copy_two_v1 _ _ ix infos _ _ _ =>
          have h := hRow.1 infos
          exact ⟨h.2.2, h.2.1.trans hOwn, h.1⟩
        | invoke_signed_copy_v1 _ _ ix infos seeds _ _ =>
          have h := hRow.2.1 infos seeds
          exact ⟨h.2.2, h.2.1.trans hOwn, h.1⟩
        | invoke_signed_copy_owner_and_account_v1 _ _ ix infos seeds _ _ _ =>
          have h := hRow.2.1 infos seeds
          exact ⟨h.2.2, h.2.1.trans hOwn, h.1⟩
        | invoke_signed_copy_two_v1 _ _ ix infos seeds _ _ _ =>
          have h := hRow.2.1 infos seeds
          exact ⟨h.2.2, h.2.1.trans hOwn, h.1⟩
      | verifier c =>
        have hNe := hVerCpi c List.mem_cons_self
        cases c with
        | invoke_for_return_data _ _ ix infos _ =>
          have h := (ownerRow ix before k hOwn hNe).2.2 infos
          exact ⟨h.2.2, h.2.1.trans hOwn, h.1⟩
      | WRITE a lo hi bytes answer =>
        have hNe := hWriteExcl a lo hi bytes answer List.mem_cons_self
        have hEq := writeFrame a lo hi bytes before k hNe
        change (before k).copied_lamports.val ≤ (w a lo hi bytes before k).copied_lamports.val ∧
          (w a lo hi bytes before k).copied_owner = pool ∧
          (w a lo hi bytes before k).copied_data = (before k).copied_data
        rw [hEq]
        exact ⟨Nat.le_refl _, hOwn, rfl⟩
    have hNext := ih (effect u s v w before e) hPoolRest hVerRest hWriteRest hStep.2.1
    exact ⟨Nat.le_trans hStep.1 hNext.1, hNext.2.1, hNext.2.2.trans hStep.2.2⟩

/-! ### Part 4: Subgoal (iii) — Owner Changes (assign) -/

/-- Nonzero bytes from `history.page_bytes_are_zero data = .ok false`. -/
theorem page_bytes_are_zero_false_nonzero (data : Slice U8)
    (h : history.page_bytes_are_zero data = .ok false) :
    ∃ x ∈ data.val, x ≠ 0#u8 := by
  by_contra hAll
  have hAll' : ∀ x ∈ data.val, x = 0#u8 := by
    intro x hx
    by_contra hne
    exact hAll ⟨x, hx, hne⟩
  have hRep : data.val = List.replicate data.val.length (0#u8) :=
    List.eq_replicate_iff.mpr ⟨rfl, hAll'⟩
  have hSlice : data = Array.to_slice (zeroBytes3 (Slice.len data)) := by
    rw [Slice.eq_iff]
    simpa [zeroBytes3, Array.repeat, Array.to_slice, Slice.len] using hRep
  have hTrue : history.page_bytes_are_zero data = .ok true := by
    rw [hSlice]
    exact page_zero3 (Slice.len data)
  exact Bool.noConfusion (Result.ok_injective (hTrue.symm.trans h))

/-- **Subgoal (iii) — OWNER CHANGES (runtime atom level)**:
Under `OwnerRow44` (`RuntimeOwnerChange8`, carried by EVERY constructor of
`TxClassFee58`), NO execution atom of ANY program `cur` (including `pool`
itself) can change the owner of an `Occupied` account. -/
theorem subgoal_iii_no_marker_owner_change_atom
    (cur pool key : solana_pubkey.Pubkey) (b a : PhysicalAccountState)
    (row : OwnerRow44 cur b a) (hOcc : Occupied pool b key) :
    (a key).copied_owner = pool := by
  have hNz := page_bytes_are_zero_false_nonzero (b key).copied_data.deref hOcc.2
  exact (owner_kept_nonzero44 cur key b a row hNz).trans hOcc.1

/-- **Subgoal (iii) — OWNER CHANGES (Pool log / CPI level)**:
Across any Pool handler log whose CPIs are foreign (`≠ pool`) and whose WRITEs
exclude `k`, no `assign` or `assign_with_seed` CPI changes `(k).copied_owner`. -/
theorem subgoal_iii_no_marker_owner_change_log {R : Type}
    (pool : solana_pubkey.Pubkey)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (ownerRow : PoolCpiOwnerWriteRow pool u s v)
    (writeFrame : AspisContracts.AccountWriteBoundary.poolFrame12 w)
    (before : PhysicalAccountState) (k : solana_pubkey.Pubkey)
    (log : List (Entry R))
    (hPoolCpi : ∀ c, .pool c ∈ log → (instruction c).program_id ≠ pool)
    (hVerCpi : ∀ c, .verifier c ∈ log → (verifierIx c).program_id ≠ pool)
    (hWriteExcl : ∀ a start stop bytes answer, .WRITE a start stop bytes answer ∈ log → a.key ≠ k)
    (hOwn : (before k).copied_owner = pool) :
    (fold u s v w before log k).copied_owner = pool :=
  (subgoal_ii_no_marker_lamport_debit pool u s v w ownerRow writeFrame before k log
    hPoolCpi hVerCpi hWriteExcl hOwn).2.1

/-! ### Part 5: Assembly — `fold_preserves_occupied_marker` & `hPoolPreserve_discharged` -/

/-- **Combined S2 fold preservation** (assembling Subgoals (i), (ii), (iii)):
Any Pool handler log with foreign CPIs and excluded WRITEs preserves
`OccupiedMarker pool · k` AND does not decrease `k`'s lamports. -/
theorem fold_preserves_occupied_marker {R : Type}
    (pool : solana_pubkey.Pubkey)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (ownerRow : PoolCpiOwnerWriteRow pool u s v)
    (writeFrame : AspisContracts.AccountWriteBoundary.poolFrame12 w)
    (before : PhysicalAccountState) (k : solana_pubkey.Pubkey)
    (log : List (Entry R))
    (hPoolCpi : ∀ c, .pool c ∈ log → (instruction c).program_id ≠ pool)
    (hVerCpi : ∀ c, .verifier c ∈ log → (verifierIx c).program_id ≠ pool)
    (hWriteExcl : ∀ a start stop bytes answer, .WRITE a start stop bytes answer ∈ log → a.key ≠ k)
    (hPre : OccupiedMarker pool before k) :
    OccupiedMarker pool (fold u s v w before log) k ∧
    (before k).copied_lamports.val ≤ (fold u s v w before log k).copied_lamports.val := by
  have h := subgoal_ii_no_marker_lamport_debit pool u s v w ownerRow writeFrame before k log
    hPoolCpi hVerCpi hWriteExcl hPre.1.1
  refine ⟨⟨⟨h.2.1, ?_⟩, ?_⟩, h.1⟩
  · rw [h.2.2]; exact hPre.1.2
  · rw [h.2.2]; exact hPre.2

private theorem plan_terminal_fee_spl_program_id
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (pool token : solana_pubkey.Pubkey)
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (accounts : Slice solana_account_info.AccountInfo)
    (masterAcc : solana_account_info.AccountInfo)
    (master : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1)
    (request : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
    (token_start : Usize) (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (withdrawal is_native : Bool) (rent : solana_rent.Rent)
    (fsp : vault.LegacyWithdrawalTransferPlanV1)
    (h : pair_forest.plan_terminal_fee_v1 pool accounts masterAcc master request
      token_start hints withdrawal is_native rent = .ok (.Ok (.Spl fsp))) :
    fsp.instruction.program_id = token := by
  unfold pair_forest.plan_terminal_fee_v1 at h
  cases is_native <;> simp at h
  trace_steps h
  all_goals
    have hR := core.result.Result.Ok.inj (Result.ok_injective h)
    injection hR with hEq
    rw [← hEq]
    have hLegacy : ∃ a1 a2 a3 a4 a5 a6,
        vault.plan_legacy_withdrawal_transfer_from_identity_v1 pool a1 a2 a3 a4 a5 a6 = .ok (.Ok _) :=
      ⟨_, _, _, _, _, _, by assumption⟩
    obtain ⟨_, _, _, _, _, _, hLegacy⟩ := hLegacy
    unfold vault.plan_legacy_withdrawal_transfer_from_identity_v1 at hLegacy
    accepted_steps hLegacy
    all_goals
      have hTc := AspisRefine.Pool.VaultConfig.Prefix8.checked_instruction8 metas _ _ _ _ _ _ _ _ _ _ (by assumption)
      exact Result.ok_injective (hTc.1.symm.trans tokenId)

private theorem plan_terminal_fee_after_withdrawal_spl_program_id
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (pool token : solana_pubkey.Pubkey)
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (accounts : Slice solana_account_info.AccountInfo)
    (masterAcc : solana_account_info.AccountInfo)
    (master : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1)
    (request : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
    (token_start : Usize) (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (withdrawal has_fee is_native : Bool)
    (plan : Option pair_forest.TerminalWithdrawalPlanV1) (rent : solana_rent.Rent)
    (fsp : vault.LegacyWithdrawalTransferPlanV1)
    (h : pair_forest.plan_terminal_fee_after_withdrawal_v1 pool accounts masterAcc master request
      token_start hints withdrawal has_fee is_native plan rent = .ok (.Ok (some (.Spl fsp)))) :
    fsp.instruction.program_id = token := by
  unfold pair_forest.plan_terminal_fee_after_withdrawal_v1 at h
  trace_steps h
  all_goals
    have hOk := core.result.Result.Ok.inj (Result.ok_injective h)
    first
    | (cases hOk; exact plan_terminal_fee_spl_program_id metas pool token tokenId accounts masterAcc master request
        token_start hints withdrawal is_native rent _ (by assumption))
    | (injection hOk with hOpt
       injection hOpt with hSpl
       rw [← hSpl]
       dsimp only
       exact plan_terminal_fee_spl_program_id metas pool token tokenId accounts masterAcc master request
         token_start hints withdrawal is_native rent _ (by assumption))

private theorem prepare_terminal_fee_spl_program_id {R : Type}
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (inst : processor.PoolCpiRuntimeV1 R)
    (pool token : solana_pubkey.Pubkey)
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (accounts : Slice solana_account_info.AccountInfo) (inputs : pair_forest.TerminalInputsV1)
    (rent : solana_rent.Rent) (runtime runtimeOut : R)
    (layout : pair_forest.PairForestSpendLayoutV1)
    (ready : nullifier.PlannedPairForestNullifierMarkerV1)
    (plan : Option pair_forest.TerminalWithdrawalPlanV1)
    (fsp : vault.LegacyWithdrawalTransferPlanV1) (created : Option Usize)
    (h : pair_forest.prepare_terminal_marker_v1 inst pool accounts inputs rent runtime =
      .ok (.Ok (layout, ready, plan, some (.Spl fsp), created), runtimeOut)) :
    fsp.instruction.program_id = token := by
  unfold pair_forest.prepare_terminal_marker_v1 at h
  simp only [core.convert.FromSame, Aeneas.Std.lift, bind_ok] at h
  layout_steps h
  all_goals
    first
    | (have hp := Result.ok_injective h
       have he := core.result.Result.Ok.inj (congrArg Prod.fst hp)
       cases he
       exact plan_terminal_fee_after_withdrawal_spl_program_id metas pool token tokenId accounts _
         inputs.master inputs.request layout.token_start inputs.hints inputs.withdrawal inputs.has_fee
         _ plan rent fsp (by assumption))
    | (simp only [bind_ok, Result.ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and,
        core.convert.FromSame,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
       obtain ⟨h1, -⟩ := h; subst h1
       have hb := ‹Aeneas.Std.bind _ (fun v => Result.ok (core.result.Result.Err v)) = _›
       simp only [bind_ok, Result.ok.injEq, reduceCtorEq] at hb)

private theorem usize_wrapping_add_small_val_p58 (a b : Usize) (ha : a.val ≤ 12) (hb : b.val ≤ 2) :
    (Std.Usize.wrapping_add a b).val = a.val + b.val := by
  have hbits : 32 ≤ System.Platform.numBits := by
    rcases System.Platform.numBits_eq with h | h <;> omega
  have hlt : a.val + b.val < 2 ^ System.Platform.numBits := by
    have hpow : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := Nat.pow_le_pow_right (by decide) hbits
    omega
  change (a.val + b.val) % 2 ^ System.Platform.numBits = a.val + b.val
  exact Nat.mod_eq_of_lt hlt

private theorem load_terminal_withdrawal_of_native_plan_p58
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (inputs : pair_forest.TerminalInputsV1)
    (masterAcc : solana_account_info.AccountInfo)
    (token_start : Usize) (is_native : Bool) (rent : solana_rent.Rent)
    (wp : vault.NativeWithdrawalTransferPlanV1)
    (hLoad : pair_forest.load_terminal_inputs_v1 program accounts data = .ok (.Ok inputs))
    (hPlanW : pair_forest.plan_terminal_withdrawal_v1 program accounts masterAcc inputs.master
      inputs.request token_start inputs.hints is_native rent = .ok (.Ok (some (.Native wp)))) :
    inputs.withdrawal = true := by
  have hPub : ∃ pub, inputs.request.public = .Withdrawal pub := by
    cases hP : inputs.request.public with
    | PrivateTransfer pub =>
      have hNone := AspisRefine.NativeSol.plan_terminal_withdrawal_private_spec program accounts masterAcc
        inputs.master inputs.request token_start inputs.hints is_native rent (some (.Native wp)) pub hP hPlanW
      cases hNone
    | Withdrawal pub => exact ⟨pub, rfl⟩
  obtain ⟨pub, hP⟩ := hPub
  unfold pair_forest.load_terminal_inputs_v1 at hLoad
  accepted_steps hLoad
  all_goals
    try (replace hLoad := core.result.Result.Ok.inj (Result.ok_injective hLoad))
    rw [← hLoad] at hP ⊢
    try (dsimp only at hP ⊢; first | rfl | cases hP)

/-- Direct WRITE exclusion for `terminalWrites` (independent of settlement mode:
covers BOTH SPL and Native-SOL terminal runs). -/
theorem terminalWrites_excludes_occupied_marker {R : Type}
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (inst : processor.PoolCpiRuntimeV1 R)
    (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (before : PhysicalAccountState)
    (entryOwner : EntryOwner8 accounts before)
    (cellBytes : PoolCellBytes)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (entryData : ∀ i a, Slice.index_usize accounts i = .ok a →
      cellBytes a.data = (before a.key).copied_data.deref)
    (inputs : pair_forest.TerminalInputsV1) (rent : solana_rent.Rent)
    (r r1 : R) (pre : List (CallRecord R))
    (layout : pair_forest.PairForestSpendLayoutV1)
    (ready : nullifier.PlannedPairForestNullifierMarkerV1)
    (plan feePlan : Option pair_forest.TerminalWithdrawalPlanV1)
    (created : Option Usize)
    (verified : pair_forest.TerminalVerifiedV1)
    (image : Array U8 208#usize) (writes : List (Entry R))
    (hprep : pair_forest.prepare_terminal_marker_v1 (logged inst) program accounts inputs rent (r, []) =
      .ok (.Ok (layout, ready, plan, feePlan, created), r1, pre))
    (hw : terminalWrites accounts layout inputs.lane verified image created [] = .ok (.Ok (), writes)) :
    ∀ a start stop bytes answer, .WRITE a start stop bytes answer ∈ writes →
      ∀ k, OccupiedMarker program before k → a.key ≠ k := by
  obtain ⟨is_native, _, layoutSource⟩ :=
    prepare_layout_call (logged inst) program accounts inputs rent (r, []) (r1, pre)
      layout ready plan feePlan created hprep
  obtain ⟨markerInput, markerPrep, markerPosition, markerClassified⟩ :=
    AspisRefine.State.prepare_has_classifier (logged inst) program accounts inputs rent (r, []) (r1, pre)
      layout ready plan feePlan created hprep
  obtain ⟨page', hPageIdx', hPageExcl⟩ :=
    terminal_page_excludes_occupied_marker eqRow cellBytes carried before program accounts entryData
      inputs.lane inputs.withdrawal inputs.has_fee is_native inputs.hints layout layoutSource
  obtain ⟨la, pi, pw, pe, pa, ma, ll, pl, ml, hla, hpage, hpa, hma, hll, hpl, hml, facts⟩ :=
    terminal_log_ranges accounts layout inputs.lane verified image created [] writes hw
  obtain ⟨la', ll', hla', hll', hGe⟩ :=
    terminalWrites_lane_len accounts layout inputs.lane verified image created [] writes hw
  have hLaEq : la = la' := Result.ok_injective (hla.symm.trans hla')
  have hSelected := terminal_page_selected_index layout la.key inputs.lane.tree.root
    verified.authenticated.value.verified_afterstate pi pw pe hpage
  have hPaEq : pa = page' := by
    rw [hSelected] at hpa
    exact Result.ok_injective (hpa.symm.trans hPageIdx')
  have hMaEq : ma = markerInput := Result.ok_injective (hma.symm.trans markerPosition)
  intro a start stop bytes answer member k hOcc hEq
  rcases facts a start stop bytes answer member with old | ⟨which, _, _⟩
  · cases old
  · rcases which with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
    · subst hLaEq
      have hLen := account_data_length_carried cellBytes carried before a
        (entryData 2#usize a hla') ll' hll'
      have hOccLen := hOcc.2
      rw [hEq] at hLen
      omega
    · subst hPaEq
      exact hPageExcl k hOcc hEq
    · subst hMaEq
      rw [← hEq] at hOcc
      exact classifier_excludes_occupied_carried eqRow cellBytes carried before program a
        (entryOwner layout.marker_index a markerPosition)
        (entryData layout.marker_index a markerPosition) markerPrep markerClassified hOcc.1

/-- Terminal (`ASQ8`) settlement (BOTH SPL Token AND Native SOL) + fee (SPL or Native)
+ marker creation + verifier CPIs + WRITEs preserve `OccupiedMarker pool · k`
over the extended log `run32` / `fold32` (`RuntimeFaithful32` + adopted `transferLamportsPoolFnV2`). -/
theorem terminal_root_preserves_occupied_marker32
    (pool token system : solana_pubkey.Pubkey)
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (builders : SystemBuilders12)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (lamportPost : AspisRefine.NativeSol.TransferLamportsPostState)
    (createExecute : SignedCopyOneSemantics)
    (createBoundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne createExecute)
    (createMeta : AspisContracts.SdkInstructionBuilders.createWithSeedWritable)
    (allocateMeta : AspisContracts.SdkInstructionBuilders.allocateWithSeedWritable)
    (assignMeta : AspisContracts.SdkInstructionBuilders.assignWithSeedWritable)
    (transferMeta : AspisContracts.SdkInstructionBuilders.transferWritable)
    (unsignedFrame : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame u)
    (signedFrame : AspisContracts.RuntimeCpi.poolInvokeSignedFrame s)
    (createFrame : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneFrame createExecute s)
    (invoke : InvocationSemantics)
    (verifierBoundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData invoke)
    (verifierFrame : AspisContracts.RuntimeCpi.poolInvokeFrame invoke v)
    (ownerRow : PoolCpiOwnerWriteRow pool u s v)
    (writeFrame : AspisContracts.AccountWriteBoundary.poolFrame12 w)
    (lamportBoundary : AspisContracts.AccountWriteBoundary.transferLamportsPoolFnV2 lamportPost)
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
    (hPoolNeTok : pool ≠ token)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent)
    (runtime after : processor.SolanaPoolCpiRuntimeV1)
    (root : Execution21)
    (entryOwner : EntryOwner8 accounts root.pre)
    (cellBytes : PoolCellBytes)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (entryData : AspisContracts.EntryData cellBytes accounts root)
    (cellLamports : PoolCellLamports)
    (lamportsCarried : ∀ i a lam, Slice.index_usize accounts i = .ok a →
      solana_account_info.AccountInfo.impl.lamports a = .ok lam → lam = cellLamports a.lamports)
    (entryLamports : AspisContracts.EntryLamports cellLamports accounts root)
    (faithful : AspisContracts.RuntimeFaithful32 solana pool accounts data slot rent runtime
      u s v w lamportPost root)
    (success : root.RootSuccess)
    (hProc : pair_forest.process_pair_forest_terminal_v1 solana pool accounts data slot rent runtime =
      .ok (.Ok (), after))
    (k : solana_pubkey.Pubkey) (hPre : OccupiedMarker pool root.pre k) :
    OccupiedMarker pool root.post k := by
  obtain ⟨out, hRun32⟩ := successful_run32_logged solana pool accounts data slot rent runtime after hProc
  have hEnd : root.post = fold32 u s v w lamportPost root.pre out := faithful success after out hRun32
  rw [hEnd]
  obtain ⟨inputs, layout, ready, plan, feePlan, created, r1, r2, verified, host1, settlementMaster, image,
    l1, l2, l3, l4, hload, hp32, hv32, hMasterIdx, hs32, hf32, _, hw32⟩ :=
    run32_stages solana pool accounts data slot rent runtime after out hRun32
  -- Step 1: prepare (l1) — only SystemBuilt CPIs (lifted from Combined30)
  obtain ⟨l1_30, hp30, hl1_eq⟩ := liftTrace30_inv _ [] l1 _ hp32
  simp only [List.nil_append] at hl1_eq
  unfold prepareTrace at hp30
  obtain ⟨pre, hprep, hl1_30⟩ := collect_inv _ Entry.pool [] l1_30 _ r1 hp30
  simp only [List.nil_append] at hl1_30
  obtain ⟨masterAcc, is_native, ma, payer, systemAccount, planned, hMasterP, _, hma, hpayer,
    hsystem, hPlanW, hmake⟩ :=
    prepare_terminal_creation_exact (logged solana) pool accounts inputs rent (runtime, []) (r1, pre)
      layout ready plan feePlan created hprep
  obtain ⟨masterAccP, is_native_p, hMasterP', _, hPlanW_p, hPlanF⟩ :=
    prepare_terminal_plans_exact (logged solana) pool accounts inputs rent (runtime, []) (r1, pre)
      layout ready plan feePlan created hprep
  have hMasterEq : masterAcc = settlementMaster := Result.ok_injective (hMasterP.symm.trans hMasterIdx)
  have hMasterEqP : masterAccP = settlementMaster := Result.ok_injective (hMasterP'.symm.trans hMasterIdx)
  subst masterAcc; subst masterAccP
  obtain ⟨is_native', _, hLayout'⟩ := prepare_layout_call (logged solana) pool accounts inputs rent
    (runtime, []) (r1, pre) layout ready plan feePlan created hprep
  obtain ⟨hunique', hmk, hpk, htoken, _⟩ :=
    spend_layout_checks pool accounts inputs.lane inputs.withdrawal inputs.has_fee is_native' inputs.hints layout hLayout'
  have unique : ∀ i j a b, Slice.index_usize accounts i = .ok a →
      Slice.index_usize accounts j = .ok b → i.val ≠ j.val → a.key ≠ b.key :=
    fun i j a b ha hb hne => unique_accounts_disjoint eqRow accounts hunique' i j a b
      (fun he => hne (congrArg UScalar.val he)) ha hb
  have hs12 : layout.token_start.val ≤ 12 := by omega
  have hPreCallsF : ∀ c ∈ pre, (instruction c).program_id ≠ pool := by
    obtain ⟨_, hn | ⟨seed, copy, hcall, _⟩⟩ :=
      marker_creation_result (logged solana) (runtime, []) (r1, pre) pool _ ma payer systemAccount
        (terminalMarkerSeeds inputs) planned ready rent created hmake
    · have hl := congrArg Prod.snd hn.2
      dsimp only at hl
      rw [hl]
      intro c hc; cases hc
    · obtain ⟨recorded, hRec, hTrace⟩ :=
        seed_creation_log solana clone payer ma _ systemAccount seed _ pool (terminalMarkerSeeds inputs)
          rent (runtime, []) (r1, pre) copy hcall
      simp only [List.nil_append] at hRec
      rw [hRec]
      cases hTrace with
      | create _ _ _ _ hCr _ =>
        intro c hc
        obtain rfl := List.mem_singleton.mp hc
        exact system_built_ne_pool builders pool hPoolNeSys _ (.createSeed _ _ _ _ _ _ _ hCr)
      | allocate _ _ _ _ _ hAl hAs _ _ =>
        intro c hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · exact system_built_ne_pool builders pool hPoolNeSys _ (.allocateSeed _ _ _ _ _ hAl)
        · exact system_built_ne_pool builders pool hPoolNeSys _ (.assignSeed _ _ _ _ hAs)
      | fundAllocate _ _ _ _ _ _ _ _ hTr hAl hAs _ _ _ =>
        intro c hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl
        · exact system_built_ne_pool builders pool hPoolNeSys _ (.transfer _ _ _ hTr)
        · exact system_built_ne_pool builders pool hPoolNeSys _ (.allocateSeed _ _ _ _ _ hAl)
        · exact system_built_ne_pool builders pool hPoolNeSys _ (.assignSeed _ _ _ _ hAs)
  have creationFrame : ∀ k', k' ≠ payer.key → k' ≠ ma.key →
      fold u s v w root.pre (pre.map Entry.pool) k' = root.pre k' :=
    marker_log_frame clone createMeta allocateMeta assignMeta transferMeta createExecute
      createBoundary s u unsignedFrame signedFrame createFrame v w root.pre
      runtime r1 pre pool settlementMaster ma payer systemAccount (terminalMarkerSeeds inputs)
      planned ready rent created hmake
  have hL1Eq : fold32 u s v w lamportPost root.pre l1 = fold u s v w root.pre (pre.map Entry.pool) := by
    rw [hl1_eq, hl1_30, fold32_map_liftEntry30]
  have hL1 : OccupiedMarker pool (fold32 u s v w lamportPost root.pre l1) k := by
    rw [hL1Eq]
    exact (fold_preserves_occupied_marker pool u s v w ownerRow writeFrame root.pre k (pre.map Entry.pool)
      (fun c hc => by rcases List.mem_map.mp hc with ⟨call, hcm, heq⟩; injection heq with hEq; subst hEq; exact hPreCallsF call hcm)
      (fun c hc => by rcases List.mem_map.mp hc with ⟨_, _, heq⟩; exact nomatch heq)
      (fun a lo hi b ans hm => by rcases List.mem_map.mp hm with ⟨_, _, heq⟩; exact nomatch heq)
      hPre).1
  -- Step 2: verify (l2) — read-only verifier CPI frames the entire state
  obtain ⟨l2_30, hv30, hl2_eq⟩ := liftTrace30_inv _ l1 l2 _ hv32
  have hVerEq30 : fold u s v w (fold32 u s v w lamportPost root.pre l1) l2_30 =
      fold32 u s v w lamportPost root.pre l1 :=
    verifier_fold metas invoke verifierBoundary u s v w verifierFrame
      (fold32 u s v w lamportPost root.pre l1) pool accounts inputs layout slot () host1 verified [] l2_30 hv30
  have hL2Eq : fold32 u s v w lamportPost root.pre l2 = fold32 u s v w lamportPost root.pre l1 := by
    rw [hl2_eq, fold32_append, fold32_map_liftEntry30, hVerEq30]
  have hL2 : OccupiedMarker pool (fold32 u s v w lamportPost root.pre l2) k := by
    rw [hL2Eq]; exact hL1
  have hBeforeAt2 : ∀ i a, layout.token_start.val ≤ i.val → Slice.index_usize accounts i = .ok a →
      fold32 u s v w lamportPost root.pre l2 a.key = root.pre a.key := by
    intro i a hi ha
    rw [hL2Eq, hL1Eq]
    exact creationFrame a.key
      (unique i layout.payer_index a payer ha hpayer (by omega))
      (unique i layout.marker_index a ma ha hma (by omega))
  -- Step 3: settle (l3) — none, SPL Token CPI, OR Native SOL `transfer_lamports_v1`
  have hL3 : OccupiedMarker pool (fold32 u s v w lamportPost root.pre l3) k ∧
      (∀ wp, plan = some (.Native wp) →
        ∃ va da,
          Slice.index_usize accounts layout.token_start = .ok va ∧
          Slice.index_usize accounts (Std.Usize.wrapping_add layout.token_start 1#usize) = .ok da ∧
          (fold32 u s v w lamportPost root.pre l3 va.key).copied_lamports.val + wp.amount.val =
            (root.pre va.key).copied_lamports.val ∧
          (∀ k', k' ≠ va.key → k' ≠ da.key →
            fold32 u s v w lamportPost root.pre l3 k' =
              fold32 u s v w lamportPost root.pre l2 k')) := by
    cases hpl : plan with
    | none =>
      rw [hpl] at hs32
      obtain ⟨_, hl3⟩ := settleTrace32_none_inv solana r1 r2 accounts settlementMaster layout.token_start l2 l3 hs32
      refine ⟨by rw [hl3]; exact hL2, fun _ hBad => by cases hBad⟩
    | some wp =>
      cases wp with
      | Spl sp =>
        rw [hpl] at hs32 hPlanW
        obtain ⟨l3_30, hs30, hl3_eq⟩ := liftTrace30_inv _ l2 l3 _ hs32
        unfold settleTrace at hs30
        obtain ⟨post, hsettle, hl3_30⟩ := collect_inv _ Entry.pool [] l3_30 _ _ hs30
        simp only [List.nil_append] at hl3_30
        have hSpId : sp.instruction.program_id = token := by
          unfold pair_forest.plan_terminal_withdrawal_v1 at hPlanW
          cases hPub : inputs.request.public <;> rw [hPub] at hPlanW
          · simp at hPlanW
          · cases is_native <;> simp at hPlanW
            trace_steps hPlanW
            all_goals
              have hWp := core.result.Result.Ok.inj (Result.ok_injective hPlanW)
              injection hWp with hWp'
              injection hWp' with hSpEq
              rw [← hSpEq]
              have hLegacy : ∃ a1 a2 a3 a4 a5 a6,
                  vault.plan_legacy_withdrawal_transfer_from_identity_v1 pool a1 a2 a3 a4 a5 a6 = .ok (.Ok _) :=
                ⟨_, _, _, _, _, _, by assumption⟩
              obtain ⟨_, _, _, _, _, _, hLegacy⟩ := hLegacy
              unfold vault.plan_legacy_withdrawal_transfer_from_identity_v1 at hLegacy
              accepted_steps hLegacy
              all_goals
                have hTc := AspisRefine.Pool.VaultConfig.Prefix8.checked_instruction8 metas _ _ _ _ _ _ _ _ _ _ (by assumption)
                exact Result.ok_injective (hTc.1.symm.trans tokenId)
        have hSettleF : ForeignPoolLog pool (r2, post) := by
          unfold pair_forest.settle_terminal_withdrawal_v1 at hsettle
          accepted_steps hsettle
          all_goals
            try casesm* _ × _
            try accepted_steps hsettle
          all_goals
            try casesm* _ × _
            try (have heq := Result.ok_injective hsettle; dsimp only at heq; cases heq)
            first
            | (intro _ hm; exact False.elim (List.not_mem_nil hm))
            | exact invoke_signed_copy_two_foreign pool solana _ _ _ _ _ _ _ _ (by assumption)
                (fun _ hm => False.elim (List.not_mem_nil hm)) (by rw [hSpId]; exact Ne.symm hPoolNeTok)
        rw [hl3_eq, fold32_append, fold32_map_liftEntry30, hl3_30]
        refine ⟨(fold_preserves_occupied_marker pool u s v w ownerRow writeFrame
          (fold32 u s v w lamportPost root.pre l2) k (post.map Entry.pool)
          (fun c hc => by rcases List.mem_map.mp hc with ⟨call, hcm, heq⟩; injection heq with hEq; subst hEq; exact hSettleF call hcm)
          (fun c hc => by rcases List.mem_map.mp hc with ⟨_, _, heq⟩; exact nomatch heq)
          (fun a lo hi b ans hm => by rcases List.mem_map.mp hm with ⟨_, _, heq⟩; exact nomatch heq)
          hL2).1, fun _ hBad => by cases hBad⟩
      | Native np =>
        rw [hpl] at hs32 hPlanW
        obtain ⟨_, va, da, hva, hda, htr, hl3⟩ :=
          settleTrace32_native_inv solana r1 r2 accounts settlementMaster layout.token_start np l2 l3 hs32
        obtain ⟨_, va', da', hva', hda', hNe, hVLam, hDLam, hSub, hAdd⟩ :=
          plan_withdrawal_native_bounds eqRow pool accounts settlementMaster inputs.master inputs.request
            layout.token_start inputs.hints is_native rent np hPlanW
        have hVaEq : va' = va := Result.ok_injective (hva'.symm.trans hva)
        have hDaEq : da' = da := Result.ok_injective (hda'.symm.trans hda)
        subst va'; subst da'
        have hI1 : (Std.Usize.wrapping_add layout.token_start 1#usize).val = layout.token_start.val + 1 :=
          usize_wrapping_add_small_val_p58 layout.token_start 1#usize hs12 (by decide)
        have hSt2V : fold32 u s v w lamportPost root.pre l2 va.key = root.pre va.key :=
          hBeforeAt2 layout.token_start va (Nat.le_refl _) hva
        have hSt2D : fold32 u s v w lamportPost root.pre l2 da.key = root.pre da.key :=
          hBeforeAt2 (Std.Usize.wrapping_add layout.token_start 1#usize) da (by omega) hda
        have hVLamEq : np.vault_before = (root.pre va.key).copied_lamports :=
          (lamportsCarried layout.token_start va np.vault_before hva hVLam).trans
            (entryLamports layout.token_start va hva)
        have hDLamEq : np.destination_before = (root.pre da.key).copied_lamports :=
          (lamportsCarried (Std.Usize.wrapping_add layout.token_start 1#usize) da np.destination_before hda hDLam).trans
            (entryLamports (Std.Usize.wrapping_add layout.token_start 1#usize) da hda)
        have hSub2 : np.amount.val ≤ (fold32 u s v w lamportPost root.pre l2 va.key).copied_lamports.val := by
          rw [hSt2V, ← hVLamEq]; exact hSub
        have hAdd2 : (fold32 u s v w lamportPost root.pre l2 da.key).copied_lamports.val + np.amount.val < 2 ^ 64 := by
          rw [hSt2D, ← hDLamEq]; exact hAdd
        obtain ⟨hDeb, _, hPresAll, hFrame⟩ :=
          lamport_step_effects lamportBoundary va da np.amount
            (fold32 u s v w lamportPost root.pre l2) hNe hSub2 hAdd2 htr
        have hFold3 : fold32 u s v w lamportPost root.pre l3 =
            lamportPost va da np.amount (fold32 u s v w lamportPost root.pre l2) := by
          rw [hl3, fold32_append]; rfl
        refine ⟨?_, fun wp' hEq => ?_⟩
        · rw [hFold3]
          obtain ⟨hOwnEq, hDataEq⟩ := hPresAll k
          exact ⟨⟨hOwnEq.trans hL2.1.1, by rw [hDataEq]; exact hL2.1.2⟩, by rw [hDataEq]; exact hL2.2⟩
        · have hWpEq : np = wp' := by injection hEq with h1; injection h1
          subst hWpEq
          refine ⟨va, da, hva, hda, ?_, fun k' hk1 hk2 => by rw [hFold3, hFrame k' hk1 hk2]⟩
          rw [hFold3, hDeb, hSt2V]
  -- Step 4: fee (l4) — none, SPL Token CPI, OR Native SOL `transfer_lamports_v1`
  have hL4 : OccupiedMarker pool (fold32 u s v w lamportPost root.pre l4) k := by
    cases hfp : feePlan with
    | none =>
      rw [hfp] at hf32
      rw [← hf32.2]; exact hL3.1
    | some fp =>
      cases fp with
      | Spl fsp =>
        rw [hfp] at hf32 hprep
        obtain ⟨l4_30, hf30, hl4_eq⟩ := liftTrace30_inv _ l3 l4 _ hf32
        unfold feeTrace at hf30
        obtain ⟨post2, hfee, hl4_30⟩ := collect_inv _ Entry.pool [] l4_30 _ _ hf30
        simp only [List.nil_append] at hl4_30
        have hFspId : fsp.instruction.program_id = token :=
          prepare_terminal_fee_spl_program_id metas (logged solana) pool token tokenId accounts inputs rent
            (runtime, []) (r1, pre) layout ready plan fsp created hprep
        have hFeeF : ForeignPoolLog pool (after, post2) := by
          unfold pair_forest.settle_terminal_fee_v1 pair_forest.settle_terminal_withdrawal_v1 at hfee
          accepted_steps hfee
          all_goals
            try casesm* _ × _
            try accepted_steps hfee
          all_goals
            try casesm* _ × _
            try (have heq := Result.ok_injective hfee; dsimp only at heq; cases heq)
            first
            | (intro _ hm; exact False.elim (List.not_mem_nil hm))
            | exact invoke_signed_copy_two_foreign pool solana _ _ _ _ _ _ _ _ (by assumption)
                (fun _ hm => False.elim (List.not_mem_nil hm)) (by rw [hFspId]; exact Ne.symm hPoolNeTok)
        rw [hl4_eq, fold32_append, fold32_map_liftEntry30, hl4_30]
        exact (fold_preserves_occupied_marker pool u s v w ownerRow writeFrame
          (fold32 u s v w lamportPost root.pre l3) k (post2.map Entry.pool)
          (fun c hc => by rcases List.mem_map.mp hc with ⟨call, hcm, heq⟩; injection heq with hEq; subst hEq; exact hFeeF call hcm)
          (fun c hc => by rcases List.mem_map.mp hc with ⟨_, _, heq⟩; exact nomatch heq)
          (fun a lo hi b ans hm => by rcases List.mem_map.mp hm with ⟨_, _, heq⟩; exact nomatch heq)
          hL3.1).1
      | Native fnp =>
        rw [hfp] at hf32 hPlanF
        obtain ⟨_, va, pa, hva, hpa, htr, hl4⟩ :=
          feeTrace32_native_inv solana r2 after accounts settlementMaster layout.token_start
            inputs.withdrawal fnp l3 l4 hf32
        obtain ⟨_, _, va', pa', hva', hpa', hNe, hPLam, hAddP, hVaultB⟩ :=
          plan_fee_after_native_bounds eqRow pool accounts settlementMaster inputs.master inputs.request
            layout.token_start inputs.hints inputs.withdrawal inputs.has_fee is_native_p plan fnp rent
            hPlanW_p hPlanF
        have hVaEq : va' = va := Result.ok_injective (hva'.symm.trans hva)
        have hPaEq : pa' = pa := Result.ok_injective (hpa'.symm.trans hpa)
        subst va'; subst pa'
        let pIdx := Std.Usize.wrapping_add layout.token_start (if inputs.withdrawal then 2#usize else 1#usize)
        have hPIdxVal : pIdx.val = layout.token_start.val + (if inputs.withdrawal then 2 else 1) := by
          dsimp only [pIdx]
          cases inputs.withdrawal
          · simpa using usize_wrapping_add_small_val_p58 layout.token_start 1#usize hs12 (by decide)
          · simpa using usize_wrapping_add_small_val_p58 layout.token_start 2#usize hs12 (by decide)
        have hPLamEq : fnp.destination_before = (root.pre pa.key).copied_lamports :=
          (lamportsCarried pIdx pa fnp.destination_before hpa hPLam).trans (entryLamports pIdx pa hpa)
        have hSt3Bounds :
            fnp.amount.val ≤ (fold32 u s v w lamportPost root.pre l3 va.key).copied_lamports.val ∧
            (fold32 u s v w lamportPost root.pre l3 pa.key).copied_lamports.val + fnp.amount.val < 2 ^ 64 := by
          revert hVaultB; revert hs32; revert hPlanW; revert hL3
          cases plan with
          | none =>
            intro _ _ hs32' hVaultB
            obtain ⟨_, hl3⟩ := settleTrace32_none_inv solana r1 r2 accounts settlementMaster layout.token_start l2 l3 hs32'
            have hSt2V := hBeforeAt2 layout.token_start va (Nat.le_refl _) hva
            have hSt2P := hBeforeAt2 pIdx pa (by cases hW : inputs.withdrawal <;> rw [hW] at hPIdxVal <;> simp at hPIdxVal <;> omega) hpa
            have hVLamEq : fnp.vault_before = (root.pre va.key).copied_lamports :=
              (lamportsCarried layout.token_start va fnp.vault_before hva hVaultB.1).trans (entryLamports layout.token_start va hva)
            rw [hl3, hSt2V, hSt2P, ← hVLamEq, ← hPLamEq]
            exact ⟨hVaultB.2, hAddP⟩
          | some twpv =>
            cases twpv with
            | Spl sp => intro _ _ _ hVaultB; exact False.elim hVaultB
            | Native wp =>
              intro hL3' hPlanW' _ hVaultB
              obtain ⟨vb, hVbLam, hSumLe⟩ := hVaultB
              obtain ⟨va2, da2, hva2, hda2, hDeb3, hFr3⟩ := hL3'.2 wp rfl
              have hVa2Eq : va2 = va := Result.ok_injective (hva2.symm.trans hva)
              subst va2
              have hVLamEq : vb = (root.pre va.key).copied_lamports :=
                (lamportsCarried layout.token_start va vb hva hVbLam).trans (entryLamports layout.token_start va hva)
              have hWithTrue : inputs.withdrawal = true :=
                load_terminal_withdrawal_of_native_plan_p58 pool accounts data inputs settlementMaster
                  layout.token_start is_native rent wp hload hPlanW'
              have hI1 : (Std.Usize.wrapping_add layout.token_start 1#usize).val = layout.token_start.val + 1 :=
                usize_wrapping_add_small_val_p58 layout.token_start 1#usize hs12 (by decide)
              have hPNeV : pa.key ≠ va.key := hNe.symm
              have hPNeD : pa.key ≠ da2.key :=
                unique pIdx (Std.Usize.wrapping_add layout.token_start 1#usize) pa da2 hpa hda2
                  (by rw [hWithTrue] at hPIdxVal; simp at hPIdxVal; omega)
              have hSt3P : fold32 u s v w lamportPost root.pre l3 pa.key = root.pre pa.key :=
                (hFr3 pa.key hPNeV hPNeD).trans
                  (hBeforeAt2 pIdx pa (by rw [hWithTrue] at hPIdxVal; simp at hPIdxVal; omega) hpa)
              refine ⟨?_, ?_⟩
              · rw [← hVLamEq] at hDeb3; omega
              · rw [hSt3P, ← hPLamEq]; exact hAddP
        obtain ⟨_, _, hPresAll, _⟩ :=
          lamport_step_effects lamportBoundary va pa fnp.amount
            (fold32 u s v w lamportPost root.pre l3) hNe hSt3Bounds.1 hSt3Bounds.2 htr
        have hFold4 : fold32 u s v w lamportPost root.pre l4 =
            lamportPost va pa fnp.amount (fold32 u s v w lamportPost root.pre l3) := by
          rw [hl4, fold32_append]; rfl
        rw [hFold4]
        obtain ⟨hOwnEq, hDataEq⟩ := hPresAll k
        exact ⟨⟨hOwnEq.trans hL3.1.1.1, by rw [hDataEq]; exact hL3.1.1.2⟩, by rw [hDataEq]; exact hL3.1.2⟩
  -- Step 5: terminalWrites32 suffix
  obtain ⟨outW30, hw30, hOutEq⟩ := liftTrace30_inv _ l4 out _ hw32
  have hWriteExcl := terminalWrites_excludes_occupied_marker eqRow solana pool accounts root.pre
    entryOwner cellBytes carried entryData inputs rent runtime r1 pre layout ready plan feePlan created
    verified image outW30 hprep hw30
  obtain ⟨writes, hOutW, hAllW⟩ :=
    terminalWrites_log accounts layout inputs.lane verified image created [] outW30 hw30
  simp only [List.nil_append] at hOutW
  have hOnlyWrites : ∀ e ∈ writes, ∃ a lo hi b ans, e = .WRITE a lo hi b ans := by
    intro e he
    have hIsW := List.all_eq_true.mp hAllW e he
    cases e with
    | pool _ => simp [Entry.isWrite] at hIsW
    | verifier _ => simp [Entry.isWrite] at hIsW
    | WRITE a lo hi b ans => exact ⟨a, lo, hi, b, ans, rfl⟩
  rw [hOutEq, hOutW, fold32_append, fold32_map_liftEntry30]
  exact (fold_preserves_occupied_marker pool u s v w ownerRow writeFrame
    (fold32 u s v w lamportPost root.pre l4) k writes
    (fun c hc => by obtain ⟨_, _, _, _, _, hbad⟩ := hOnlyWrites _ hc; cases hbad)
    (fun c hc => by obtain ⟨_, _, _, _, _, hbad⟩ := hOnlyWrites _ hc; cases hbad)
    (fun a lo hi b ans hm => hWriteExcl a lo hi b ans (by rw [hOutW]; exact hm) k hPre)
    hL4).1

/-- Deposit (`AS8D`) root preserves `OccupiedMarker pool · k` and does not decrease lamports. -/
theorem deposit_root_preserves_occupied_marker
    (pool token system : solana_pubkey.Pubkey)
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (builders : SystemBuilders12)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (ownerRow : PoolCpiOwnerWriteRow pool u s v)
    (writeFrame : AspisContracts.AccountWriteBoundary.poolFrame12 w)
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
    (hPoolNeTok : pool ≠ token)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (rent : solana_rent.Rent)
    (runtime after : processor.SolanaPoolCpiRuntimeV1)
    (root : Execution21)
    (entryOwner : EntryOwner8 accounts root.pre)
    (cellBytes : PoolCellBytes)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (entryData : AspisContracts.EntryData cellBytes accounts root)
    (faithful : FaithfulLogs6
      (fun log => ∃ outR, depositTrace solana pool accounts data rent runtime [] = .ok ((.Ok (), outR), log))
      u s v w root)
    (success : root.RootSuccess)
    (hProc : pair_forest.process_pair_forest_deposit_with_runtime_v1 solana pool accounts data rent runtime =
      .ok (.Ok (), after))
    (k : solana_pubkey.Pubkey) (hPre : OccupiedMarker pool root.pre k) :
    OccupiedMarker pool root.post k ∧
    (root.pre k).copied_lamports.val ≤ (root.post k).copied_lamports.val := by
  have hp := depositTrace_simulation solana pool accounts data rent runtime []
  unfold Projects at hp
  rw [hProc] at hp
  obtain ⟨⟨⟨ans, outR⟩, log⟩, hTr, he⟩ := bind_ok_inv _ _ _ hp
  have ha := Result.ok_injective he
  have hAns : ans = .Ok () := congrArg Prod.fst ha
  subst hAns
  have hEnd : root.post = fold u s v w root.pre log := faithful success log ⟨outR, hTr⟩
  rw [hEnd]
  have hCpi := deposit_cpis_foreign builders pool token hPoolNeSys hPoolNeTok tokenId solana accounts data rent runtime outR log hTr
  have hWrite := (subgoal_i_marker_sized_writes eqRow solana pool system accounts root.pre
    entryOwner cellBytes carried entryData .deposit log systemId (.deposit data rent runtime outR log hTr)).1
  exact fold_preserves_occupied_marker pool u s v w ownerRow writeFrame root.pre k log
    hCpi.1 (fun c hc => False.elim (hCpi.2 c hc))
    (fun a lo hi b ans hm => hWrite a lo hi b ans hm k hPre) hPre

/-- Checkpoint (`AS8C`) root preserves `OccupiedMarker pool · k` and does not decrease lamports. -/
theorem checkpoint_root_preserves_occupied_marker
    (pool system : solana_pubkey.Pubkey)
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (builders : SystemBuilders12)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (ownerRow : PoolCpiOwnerWriteRow pool u s v)
    (writeFrame : AspisContracts.AccountWriteBoundary.poolFrame12 w)
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (rent : solana_rent.Rent)
    (runtime after : processor.SolanaPoolCpiRuntimeV1)
    (root : Execution21)
    (entryOwner : EntryOwner8 accounts root.pre)
    (cellBytes : PoolCellBytes)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (entryData : AspisContracts.EntryData cellBytes accounts root)
    (faithful : FaithfulLogs6
      (fun log => ∃ outR, checkpointTrace solana pool accounts data rent runtime [] = .ok ((.Ok (), outR), log))
      u s v w root)
    (success : root.RootSuccess)
    (hProc : pair_forest.process_pair_forest_checkpoint_with_runtime_v1 solana pool accounts data rent runtime =
      .ok (.Ok (), after))
    (k : solana_pubkey.Pubkey) (hPre : OccupiedMarker pool root.pre k) :
    OccupiedMarker pool root.post k ∧
    (root.pre k).copied_lamports.val ≤ (root.post k).copied_lamports.val := by
  have hp := checkpointTrace_simulation solana pool accounts data rent runtime []
  unfold Projects at hp
  rw [hProc] at hp
  obtain ⟨⟨⟨ans, outR⟩, log⟩, hTr, he⟩ := bind_ok_inv _ _ _ hp
  have ha := Result.ok_injective he
  have hAns : ans = .Ok () := congrArg Prod.fst ha
  subst hAns
  have hEnd : root.post = fold u s v w root.pre log := faithful success log ⟨outR, hTr⟩
  rw [hEnd]
  have hCpi := checkpoint_cpis_foreign builders pool hPoolNeSys solana accounts data rent runtime outR log hTr
  have hWrite := (subgoal_i_marker_sized_writes eqRow solana pool system accounts root.pre
    entryOwner cellBytes carried entryData .checkpoint log systemId (.checkpoint data rent runtime outR log hTr)).1
  exact fold_preserves_occupied_marker pool u s v w ownerRow writeFrame root.pre k log
    hCpi.1 (fun c hc => False.elim (hCpi.2 c hc))
    (fun a lo hi b ans hm => hWrite a lo hi b ans hm k hPre) hPre

/-- Initialize (`AS8I`, both SPL and Native) root preserves `OccupiedMarker pool · k`
and does not decrease lamports. Every CPI in `initializeTrace` targets System or
Legacy SPL Token (`≠ pool`), and every direct write targets one of the 9 fresh
(unoccupied) initialize accounts (master + 8 lanes). -/
theorem initialize_root_preserves_occupied_marker
    (pool token system : solana_pubkey.Pubkey)
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (builders : SystemBuilders12)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (ownerRow : PoolCpiOwnerWriteRow pool u s v)
    (writeFrame : AspisContracts.AccountWriteBoundary.poolFrame12 w)
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
    (hPoolNeTok : pool ≠ token)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (rent : solana_rent.Rent)
    (runtime after : processor.SolanaPoolCpiRuntimeV1)
    (root : Execution21)
    (entryOwner : EntryOwner8 accounts root.pre)
    (cellBytes : PoolCellBytes)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (entryData : AspisContracts.EntryData cellBytes accounts root)
    (faithful : FaithfulLogs6
      (fun log => ∃ outR, initializeTrace solana pool accounts data rent runtime [] = .ok ((.Ok (), outR), log))
      u s v w root)
    (success : root.RootSuccess)
    (hProc : pair_forest.process_pair_forest_initialize_with_runtime_v1 solana pool accounts data rent runtime =
      .ok (.Ok (), after))
    (k : solana_pubkey.Pubkey) (hPre : OccupiedMarker pool root.pre k) :
    OccupiedMarker pool root.post k ∧
    (root.pre k).copied_lamports.val ≤ (root.post k).copied_lamports.val := by
  have hp := initializeTrace_simulation solana pool accounts data rent runtime []
  unfold Projects at hp
  rw [hProc] at hp
  obtain ⟨⟨⟨ans, outR⟩, log⟩, hTr, he⟩ := bind_ok_inv _ _ _ hp
  have ha := Result.ok_injective he
  have hAns : ans = .Ok () := congrArg Prod.fst ha
  subst hAns
  have hEnd : root.post = fold u s v w root.pre log := faithful success log ⟨outR, hTr⟩
  rw [hEnd]
  have hCpi := initialize_cpis_foreign builders pool token hPoolNeSys hPoolNeTok tokenId solana accounts data rent runtime outR log hTr
  have hWrite := (subgoal_i_marker_sized_writes eqRow solana pool system accounts root.pre
    entryOwner cellBytes carried entryData .initialize log systemId (.initialize data rent runtime outR log hTr)).1
  exact fold_preserves_occupied_marker pool u s v w ownerRow writeFrame root.pre k log
    hCpi.1 (fun c hc => False.elim (hCpi.2 c hc))
    (fun a lo hi b ans hm => hWrite a lo hi b ans hm k hPre) hPre

/-- Helper: bridge `Primitive3.EntryOwner accounts root` to `EntryOwner8 accounts root.pre`. -/
private theorem entryOwner8_of_entryOwner
    {accounts : Slice solana_account_info.AccountInfo} {root : Execution21}
    (h : AspisContracts.EntryOwner accounts root) :
    EntryOwner8 accounts root.pre :=
  fun i a hi => (h i a hi).symm

/-- Helper: sole-root threading gives `root.pre = t.1.entry` and `root.post = t.1.tentative`. -/
private theorem sole_root_endpoints
    {pool token sys : solana_pubkey.Pubkey} {root : Execution21}
    {t : ObservedTransaction13} {rss : List (List Receipt1)}
    (f : TxFacts41 pool token sys root t rss) :
    root.pre = t.1.entry ∧ root.post = t.1.tentative := by
  have hInst : t.1.instructions = [root] := by
    rw [f.rootEnumeration, f.soleRoot]
  have hTh := f.threading
  rw [hInst] at hTh
  cases hTh with
  | cons _ _ _ _ hPre hRest =>
    have hEnd : ∀ l b a, Thread21 l b a → l = [] → b = a := by
      intro l b a h hl
      cases h with
      | nil => rfl
      | cons => cases hl
    exact ⟨hPre, hEnd [] root.post t.1.tentative hRest rfl⟩

/-- Helper: `RootSuccess` from `AllCallsSucceeded` + `ReachedInvocation`. -/
private theorem rootSuccess_of_allCalls
    {root : Execution21} {entryIx : solana_instruction.Instruction}
    {accounts : Slice solana_account_info.AccountInfo}
    (hReached : AspisRefine.BorrowFix3.ReachedInvocation [root] 0 entryIx accounts root)
    (hAll : AspisRefine.BorrowFix6Corrected.AllCallsSucceeded root) : root.RootSuccess := by
  obtain ⟨_, sg, b, a, s, body, rfl⟩ := hReached
  exact hAll.1

/-- Named source-faithfulness obligation for `TxClass58.checkpoint` roots
(because `TxClass58.checkpoint` was defined for SPL Token custody and does not
record which Pool handler ran on its roots). Each root in a `checkpoint`
transaction ran a successful Pool `checkpoint`, `deposit`, or `terminal`
handler faithfully under `(u, s, v, w)` with `EntryOwner8`. -/
def CheckpointPoolSource58 (pool token : solana_pubkey.Pubkey)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (lamportPost : AspisRefine.NativeSol.TransferLamportsPostState)
    (t : ObservedTransaction13) : Prop :=
  t.1.instructions = t.2.map Prod.fst ∧
  Thread21 t.1.instructions t.1.entry t.1.tentative ∧
  ∀ r ∈ t.2, r.1.RootSuccess ∧
    ∃ accounts data rent runtime after cellBytes,
      EntryOwner8 accounts r.1.pre ∧
      AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes ∧
      AspisContracts.EntryData cellBytes accounts r.1 ∧
      ((pair_forest.process_pair_forest_checkpoint_with_runtime_v1 solana pool accounts data rent runtime =
          .ok (.Ok (), after) ∧
        FaithfulLogs6 (fun log => ∃ outR, checkpointTrace solana pool accounts data rent runtime [] = .ok ((.Ok (), outR), log))
          u s v w r.1) ∨
       (vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token ∧ pool ≠ token ∧
        pair_forest.process_pair_forest_deposit_with_runtime_v1 solana pool accounts data rent runtime =
          .ok (.Ok (), after) ∧
        FaithfulLogs6 (fun log => ∃ outR, depositTrace solana pool accounts data rent runtime [] = .ok ((.Ok (), outR), log))
          u s v w r.1) ∨
       (∃ slot cellLamports,
        (∀ i a lam, Slice.index_usize accounts i = .ok a →
          solana_account_info.AccountInfo.impl.lamports a = .ok lam → lam = cellLamports a.lamports) ∧
        AspisContracts.EntryLamports cellLamports accounts r.1 ∧
        vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token ∧ pool ≠ token ∧
        pair_forest.process_pair_forest_terminal_v1 solana pool accounts data slot rent runtime =
          .ok (.Ok (), after) ∧
        AspisContracts.RuntimeFaithful32 solana pool accounts data slot rent runtime u s v w lamportPost r.1))

/-- Scoped `RuntimeFaithful32` for the reached withdrawal / fee-withdrawal roots
of `TxClassFee58` (no quantifier over arbitrary `Execution21`). -/
def TerminalFaithfulTxFee58 (pool token : solana_pubkey.Pubkey)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (lamportPost : AspisRefine.NativeSol.TransferLamportsPostState) : Prop :=
  (∀ (a : Fin 18 → solana_account_info.AccountInfo) data slot rent rt rtOut cells lam root ix d top m,
    WithdrawAntecedent18w pool token a data slot rent rt rtOut cells lam root ix d top m →
    AspisContracts.RuntimeFaithful32 solana pool (Entry18 a) data slot rent rt u s v w lamportPost root) ∧
  (∀ (a : Fin 19 → solana_account_info.AccountInfo) data slot rent rt rtOut cells lam root ix d top m,
    FeeAntecedent19w pool token a data slot rent rt rtOut cells lam root ix d top m →
    AspisContracts.RuntimeFaithful32 solana pool (Entry19 a) data slot rent rt u s v w lamportPost root)

/-- Scoped `FaithfulLogs6` for the reached deposit roots of `Tx49`
(no quantifier over arbitrary `Execution21`). -/
def DepositFaithfulTx49 (pool token : solana_pubkey.Pubkey)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState) : Prop :=
  (∀ (a : Fin 8 → solana_account_info.AccountInfo) data rent rt rtOut cells lam root ix d top m,
    AspisRefine.BorrowFix49.Antecedent16w pool token a data rent rt rtOut cells lam root ix d top m →
    FaithfulLogs6 (fun log => ∃ outR, depositTrace solana pool (EntrySlice10 a) data rent rt [] = .ok ((.Ok (), outR), log)) u s v w root) ∧
  (∀ (sys : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo) data rent rt rtOut cells lam root ix d top,
    AspisRefine.BorrowFix29.Antecedent29w pool token sys a data rent rt rtOut cells lam root ix d top →
    FaithfulLogs6 (fun log => ∃ outR, depositTrace solana pool (Entry26 (layout26 .genesis) a) data rent rt [] = .ok ((.Ok (), outR), log)) u s v w root) ∧
  (∀ (sys : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo) data rent rt rtOut cells lam root ix d top,
    AspisRefine.BorrowFix34.Antecedent34w pool token sys a data rent rt rtOut cells lam root ix d top →
    FaithfulLogs6 (fun log => ∃ outR, depositTrace solana pool (Entry26 (layout26 .rollover) a) data rent rt [] = .ok ((.Ok (), outR), log)) u s v w root) ∧
  (∀ (sys : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo) data rent rt rtOut cells lam root ix d top,
    AspisRefine.BorrowFix40G.Antecedent40w pool token sys a data rent rt rtOut cells lam root ix d top →
    FaithfulLogs6 (fun log => ∃ outR, depositTrace solana pool (Entry26 (layout26 .genesis) a) data rent rt [] = .ok ((.Ok (), outR), log)) u s v w root) ∧
  (∀ (sys : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo) data rent rt rtOut cells lam root ix d top,
    AspisRefine.BorrowFix40R.Antecedent40w pool token sys a data rent rt rtOut cells lam root ix d top →
    FaithfulLogs6 (fun log => ∃ outR, depositTrace solana pool (Entry26 (layout26 .rollover) a) data rent rt [] = .ok ((.Ok (), outR), log)) u s v w root)

/-- Thread `OccupiedMarker` through any `Thread21` instruction list when every
element preserves it. -/
private theorem thread21_preserves_occupiedMarker
    (pool : solana_pubkey.Pubkey)
    (es : List Execution21) (b a : PhysicalAccountState)
    (hTh : Thread21 es b a)
    (hStep : ∀ e ∈ es, ∀ k, OccupiedMarker pool e.pre k → OccupiedMarker pool e.post k)
    (k : solana_pubkey.Pubkey) (hPre : OccupiedMarker pool b k) :
    OccupiedMarker pool a k := by
  induction hTh with
  | nil => exact hPre
  | @cons e rest b' a' hPreEq hRest ih =>
    have h1 : OccupiedMarker pool e.post k :=
      hStep e List.mem_cons_self k (by rw [hPreEq]; exact hPre)
    exact ih (fun x hx => hStep x (List.mem_cons_of_mem _ hx)) h1

/-- **Assembled S2 (`hPoolPreserve_discharged`)**:
Discharges `hPoolPreserve` for EVERY constructor of `CommittedPoolTx58`
(`kind` [all 6 `Tx49` constructors], `feeKind` [all 7 `TxFee49` constructors],
and `checkpoint`) on `OccupiedMarker pool`, from Subgoals (i), (ii), (iii),
adopted `SystemBuilders12`, adopted `poolFrame12`, adopted `PoolCpiOwnerWriteRow`
(`CandidateRuntimePoolOwnerWrite`), adopted `transferLamportsPoolFnV2`, and
named faithfulness rows (`RuntimeFaithful32` for terminals, `FaithfulLogs6` for
deposits, and `CheckpointPoolSource58` for `checkpoint`). -/
theorem hPoolPreserve_discharged
    (pool token key system : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
    -- Adopted SDK / runtime rows:
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (builders : SystemBuilders12)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (lamportPost : AspisRefine.NativeSol.TransferLamportsPostState)
    (createExecute : SignedCopyOneSemantics)
    (createBoundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne createExecute)
    (createMeta : AspisContracts.SdkInstructionBuilders.createWithSeedWritable)
    (allocateMeta : AspisContracts.SdkInstructionBuilders.allocateWithSeedWritable)
    (assignMeta : AspisContracts.SdkInstructionBuilders.assignWithSeedWritable)
    (transferMeta : AspisContracts.SdkInstructionBuilders.transferWritable)
    (unsignedFrame : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame u)
    (signedFrame : AspisContracts.RuntimeCpi.poolInvokeSignedFrame s)
    (createFrame : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneFrame createExecute s)
    (invoke : InvocationSemantics)
    (verifierBoundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData invoke)
    (verifierFrame : AspisContracts.RuntimeCpi.poolInvokeFrame invoke v)
    (ownerRow : PoolCpiOwnerWriteRow pool u s v)
    (writeFrame : AspisContracts.AccountWriteBoundary.poolFrame12 w)
    (lamportBoundary : AspisContracts.AccountWriteBoundary.transferLamportsPoolFnV2 lamportPost)
    -- Named faithfulness rows (unadopted proposals, scoped to reached roots):
    (hTerminalFaithful : TerminalFaithfulTxFee58 pool token u s v w lamportPost)
    (hDepositFaithful : DepositFaithfulTx49 pool token u s v w)
    (hCheckpointSource : ∀ t (_rss : List (List Receipt1)),
      t.1.committed = true →
      (∀ r ∈ t.2, ∀ ix infos sg b a s body, r.1 = .call ix infos sg b a s body →
        ix.program_id = pool ∧ ForeignOnly43 pool token body) →
      CheckpointPoolSource58 pool token u s v w lamportPost t)
    (t : ObservedTransaction13) (rss : List (List Receipt1))
    (hPool : CommittedPoolTx58 pool token key initial t rss)
    (k : solana_pubkey.Pubkey) (hPre : OccupiedMarker pool t.1.entry k) :
    OccupiedMarker pool t.1.tentative k := by
  have hTx49 : ∀ x : Tx49 pool token t rss, OccupiedMarker pool t.1.tentative k := by
    intro x
    cases x with
    | existingSamePage a data rent rt rtOut cells lam root entryIx depth top n sys ant _ f =>
      obtain ⟨hPreEq, hPostEq⟩ := sole_root_endpoints f
      have hFaith := hDepositFaithful.1 a data rent rt rtOut cells lam root entryIx depth top n ant
      rcases ant with ⟨_, _, hNeTok, _, _, _, _, _, hCarried, hED, _, hEO, _, _, _, hTokId, hReach, _, _, _, _, hAll, hProc⟩
      rw [← hPostEq]
      exact (deposit_root_preserves_occupied_marker pool token system eqRow builders u s v w ownerRow writeFrame
        hPoolNeSys hNeTok systemId hTokId _ data rent rt rtOut root
        (entryOwner8_of_entryOwner hEO) cells hCarried hED hFaith
        (rootSuccess_of_allCalls hReach hAll) hProc k (by rw [hPreEq]; exact hPre)).1
    | genesisProgramOwned sys a data rent rt rtOut cells lam root entryIx depth top ant _ f =>
      obtain ⟨hPreEq, hPostEq⟩ := sole_root_endpoints f
      have hFaith := hDepositFaithful.2.1 sys a data rent rt rtOut cells lam root entryIx depth top ant
      rcases ant.1 with ⟨_, _, hNeTok, _, _, _, _, hCarried, hED, _, hEO, _, _, _, hTokId, hReach, _, _, _, _, hAll, hProc⟩
      rw [← hPostEq]
      exact (deposit_root_preserves_occupied_marker pool token system eqRow builders u s v w ownerRow writeFrame
        hPoolNeSys hNeTok systemId hTokId _ data rent rt rtOut root
        (entryOwner8_of_entryOwner hEO) cells hCarried hED hFaith
        (rootSuccess_of_allCalls hReach hAll) hProc k (by rw [hPreEq]; exact hPre)).1
    | rolloverProgramOwned sys a data rent rt rtOut cells lam root entryIx depth top ant _ f =>
      obtain ⟨hPreEq, hPostEq⟩ := sole_root_endpoints f
      have hFaith := hDepositFaithful.2.2.1 sys a data rent rt rtOut cells lam root entryIx depth top ant
      rcases ant.1 with ⟨_, _, hNeTok, _, _, _, _, hCarried, hED, _, hEO, _, _, _, hTokId, hReach, _, _, _, _, hAll, hProc⟩
      rw [← hPostEq]
      exact (deposit_root_preserves_occupied_marker pool token system eqRow builders u s v w ownerRow writeFrame
        hPoolNeSys hNeTok systemId hTokId _ data rent rt rtOut root
        (entryOwner8_of_entryOwner hEO) cells hCarried hED hFaith
        (rootSuccess_of_allCalls hReach hAll) hProc k (by rw [hPreEq]; exact hPre)).1
    | genesisSystemCreated sys a data rent rt rtOut cells lam root entryIx depth top _ ant _ _ f =>
      obtain ⟨hPreEq, hPostEq⟩ := sole_root_endpoints f
      have hFaith := hDepositFaithful.2.2.2.1 sys a data rent rt rtOut cells lam root entryIx depth top ant
      rcases ant.1 with ⟨_, _, hNeTok, _, _, _, _, hCarried, hED, _, hEO, _, _, _, hTokId, hReach, _, _, _, _, hAll, hProc⟩
      rw [← hPostEq]
      exact (deposit_root_preserves_occupied_marker pool token system eqRow builders u s v w ownerRow writeFrame
        hPoolNeSys hNeTok systemId hTokId _ data rent rt rtOut root
        (entryOwner8_of_entryOwner hEO) cells hCarried hED hFaith
        (rootSuccess_of_allCalls hReach hAll) hProc k (by rw [hPreEq]; exact hPre)).1
    | rolloverSystemCreated sys a data rent rt rtOut cells lam root entryIx depth top _ ant _ _ f =>
      obtain ⟨hPreEq, hPostEq⟩ := sole_root_endpoints f
      have hFaith := hDepositFaithful.2.2.2.2 sys a data rent rt rtOut cells lam root entryIx depth top ant
      rcases ant.1 with ⟨_, _, hNeTok, _, _, _, _, hCarried, hED, _, hEO, _, _, _, hTokId, hReach, _, _, _, _, hAll, hProc⟩
      rw [← hPostEq]
      exact (deposit_root_preserves_occupied_marker pool token system eqRow builders u s v w ownerRow writeFrame
        hPoolNeSys hNeTok systemId hTokId _ data rent rt rtOut root
        (entryOwner8_of_entryOwner hEO) cells hCarried hED hFaith
        (rootSuccess_of_allCalls hReach hAll) hProc k (by rw [hPreEq]; exact hPre)).1
    | withdrawal a data slot rent rt rtOut cells lam root entryIx depth top n sys ant f =>
      obtain ⟨hPreEq, hPostEq⟩ := sole_root_endpoints f
      have hFaith := hTerminalFaithful.1 a data slot rent rt rtOut cells lam root entryIx depth top n ant
      rcases ant with ⟨_, _, _, hNeTok, _, _, _, _, _, _, _, _, _, hCarried, hED, hEL, hEO, _, hReadMeta, _, hTokId, hReach, _, _, _, _, hAll, hProc⟩
      have hLamCarried : ∀ i acc lv, Slice.index_usize (Entry18 a) i = .ok acc →
          solana_account_info.AccountInfo.impl.lamports acc = .ok lv → lv = lam acc.lamports :=
        fun i acc lv hi hlv => (hReadMeta i acc hi).2.2 lv hlv
      rw [← hPostEq]
      exact terminal_root_preserves_occupied_marker32 pool token system eqRow clone metas builders u s v w lamportPost
        createExecute createBoundary createMeta allocateMeta assignMeta transferMeta unsignedFrame signedFrame createFrame
        invoke verifierBoundary verifierFrame ownerRow writeFrame lamportBoundary
        hPoolNeSys hNeTok systemId hTokId _ data slot rent rt rtOut root
        (entryOwner8_of_entryOwner hEO) cells hCarried hED lam hLamCarried hEL hFaith
        (rootSuccess_of_allCalls hReach hAll) hProc k (by rw [hPreEq]; exact hPre)
  cases hPool with
  | kind x => exact hTx49 x
  | feeKind x =>
    cases x with
    | base x' => exact hTx49 x'
    | withdrawalFee a data slot rent rt rtOut cells lam root entryIx depth top n sys ant f =>
      obtain ⟨hPreEq, hPostEq⟩ := sole_root_endpoints f
      have hFaith := hTerminalFaithful.2 a data slot rent rt rtOut cells lam root entryIx depth top n ant
      rcases ant with ⟨_, _, _, hNeTok, _, _, _, _, _, _, _, _, _, hCarried, hED, hEL, hEO, _, hReadMeta, _, hTokId, hReach, _, _, _, _, hAll, hProc⟩
      have hLamCarried : ∀ i acc lv, Slice.index_usize (Entry19 a) i = .ok acc →
          solana_account_info.AccountInfo.impl.lamports acc = .ok lv → lv = lam acc.lamports :=
        fun i acc lv hi hlv => (hReadMeta i acc hi).2.2 lv hlv
      rw [← hPostEq]
      exact terminal_root_preserves_occupied_marker32 pool token system eqRow clone metas builders u s v w lamportPost
        createExecute createBoundary createMeta allocateMeta assignMeta transferMeta unsignedFrame signedFrame createFrame
        invoke verifierBoundary verifierFrame ownerRow writeFrame lamportBoundary
        hPoolNeSys hNeTok systemId hTokId _ data slot rent rt rtOut root
        (entryOwner8_of_entryOwner hEO) cells hCarried hED lam hLamCarried hEL hFaith
        (rootSuccess_of_allCalls hReach hAll) hProc k (by rw [hPreEq]; exact hPre)
  | checkpoint hC hBodies =>
    obtain ⟨hEnum, hTh, hRoots⟩ := hCheckpointSource t rss hC hBodies
    apply thread21_preserves_occupiedMarker pool t.1.instructions t.1.entry t.1.tentative hTh _ k hPre
    intro e he k' hOcc'
    rw [hEnum] at he
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
    obtain ⟨hSucc, accounts, data, rent, rt, after, cellBytes, hEO, hCarried, hED, hDisj⟩ := hRoots r hr
    rcases hDisj with ⟨hProc, hFaith⟩ | ⟨hTokId, hNeTok, hProc, hFaith⟩ | ⟨slot, cellLamports, hLamCarried, hEL, hTokId, hNeTok, hProc, hFaith⟩
    · exact (checkpoint_root_preserves_occupied_marker pool system eqRow builders u s v w ownerRow writeFrame
        hPoolNeSys systemId accounts data rent rt after r.1 hEO cellBytes hCarried hED hFaith hSucc hProc k' hOcc').1
    · exact (deposit_root_preserves_occupied_marker pool token system eqRow builders u s v w ownerRow writeFrame
        hPoolNeSys hNeTok systemId hTokId accounts data rent rt after r.1 hEO cellBytes hCarried hED hFaith hSucc hProc k' hOcc').1
    · exact terminal_root_preserves_occupied_marker32 pool token system eqRow clone metas builders u s v w lamportPost
        createExecute createBoundary createMeta allocateMeta assignMeta transferMeta unsignedFrame signedFrame createFrame
        invoke verifierBoundary verifierFrame ownerRow writeFrame lamportBoundary
        hPoolNeSys hNeTok systemId hTokId accounts data slot rent rt after r.1 hEO cellBytes hCarried hED
        cellLamports hLamCarried hEL hFaith hSucc hProc k' hOcc'

/-! ### Part 6: Headline Theorem with `hPoolPreserve` Discharged -/

/-- **Headline theorem (`pool_sequence_no_double_spend_fee58_v3`)**:
Restates `pool_sequence_no_double_spend_fee58_v2` with **`hPoolPreserve`
DISCHARGED** from Subgoals (i), (ii), (iii) via `hPoolPreserve_discharged`.

Remaining explicit hypotheses:
1. Deployment identities: `systemId`, `hPoolNeSys`.
2. S1-pre marker-key binding: `hWithdrawalMarkerKey` (single-master pool).
3. Narrowed scoping: `hNonTerminalPoolNoNullifier` (`deposit49` / `checkpoint` only).
4. S2 ADOPTED runtime row: `hForeignPoolFrame` + `ownerRow` (`CandidateRuntimePoolOwnerWrite`,
   adopted 8 Dec ~21:04 UTC / soundness lead 21:10 UTC).
5. Inherited adopted SDK/runtime rows from `root_marker_size` (18) + `SystemBuilders12` + `poolFrame12`.
6. Named unadopted faithfulness proposals: `hTerminalFaithful` (`RuntimeFaithful31`),
   `hDepositFaithful` (`FaithfulLogs6` for deposit), `hCheckpointSource` (`CheckpointPoolSource58`).

Zero `sorry`, zero new axioms, zero `native_decide`. -/
theorem pool_sequence_no_double_spend_fee58_v3
    (pool token key system : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1)
    (markerKey : Array U32 8#usize → solana_pubkey.Pubkey)
    (ts : List ObservedTransaction13)
    (observations : Observations1)
    (before after : PhysicalAccountState)
    (hThread : Transactions13 ts before after)
    (hClasses : List.Forall₂ (TxClassFee58 pool token key initial) ts observations)
    -- 1. Deployment identities:
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
    -- 2. S1-pre marker-key binding (single-master pool):
    (hWithdrawalMarkerKey : ∀ t rss n, txPaymentNullifier pool t = some n →
      (∀ (a : Fin 18 → solana_account_info.AccountInfo) data slot rent rt rtOut cells lam root ix d top m sys,
        WithdrawAntecedent18w pool token a data slot rent rt rtOut cells lam root ix d top m →
        TxFacts41 pool token sys root t rss →
        (a 4).key = markerKey n) ∧
      (∀ (a : Fin 19 → solana_account_info.AccountInfo) data slot rent rt rtOut cells lam root ix d top m sys,
        FeeAntecedent19w pool token a data slot rent rt rtOut cells lam root ix d top m →
        TxFacts41 pool token sys root t rss →
        (a 4).key = markerKey n))
    -- 3. Narrowed scoping (`deposit49` and `checkpoint` only):
    (hNonTerminalPoolNoNullifier : ∀ t rss,
      NonTerminalPoolTx58 pool token key initial t rss → txPaymentNullifier pool t = none)
    -- 4. S2 ADOPTED Solana runtime row (`CandidateRuntimePoolOwnerWrite`, adopted 8 Dec 2026):
    (hForeignPoolFrame : ∀ t rss,
      CommittedForeignTx58 pool token key initial t rss → ∀ k,
      OccupiedMarker pool t.1.entry k → OccupiedMarker pool t.1.tentative k)
    -- 5. Inherited adopted runtime / SDK rows:
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (builders : SystemBuilders12)
    (createExecute : SignedCopyOneSemantics)
    (createBoundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne createExecute)
    (unsigned : InvocationPostState) (signed : SignedInvocationPostState)
    (createMeta : AspisContracts.SdkInstructionBuilders.createWithSeedWritable)
    (allocateMeta : AspisContracts.SdkInstructionBuilders.allocateWithSeedWritable)
    (assignMeta : AspisContracts.SdkInstructionBuilders.assignWithSeedWritable)
    (transferMeta : AspisContracts.SdkInstructionBuilders.transferWritable)
    (unsignedFrame : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame unsigned)
    (signedFrame : AspisContracts.RuntimeCpi.poolInvokeSignedFrame signed)
    (createFrame : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneFrame createExecute signed)
    (VerifierAccepts : VerifierAcceptance) (response : InvocationSemantics)
    (verifier : InvocationPostState)
    (verifierBoundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData
      (verifierInvocation VerifierAccepts response))
    (verifierFrame : AspisContracts.RuntimeCpi.poolInvokeFrame
      (verifierInvocation VerifierAccepts response) verifier)
    (execute : SignedCopyTwoSemantics)
    (boundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyTwo execute)
    (frame : AspisContracts.RuntimeCpi.poolFrame execute signed)
    (writePost : WriteDataPostState)
    (writeBoundary : AspisContracts.AccountWriteBoundary.poolWriteData writePost)
    (writeFrame : AspisContracts.AccountWriteBoundary.poolFrame12 writePost)
    (lamportPost : AspisRefine.NativeSol.TransferLamportsPostState)
    (lamportBoundary : AspisContracts.AccountWriteBoundary.transferLamportsPoolFnV2 lamportPost)
    (ownerRow : PoolCpiOwnerWriteRow pool unsigned signed verifier)
    -- 6. Named unadopted faithfulness proposals (scoped to reached roots):
    (hTerminalFaithful : TerminalFaithfulTxFee58 pool token unsigned signed verifier writePost lamportPost)
    (hDepositFaithful : DepositFaithfulTx49 pool token unsigned signed verifier writePost)
    (hCheckpointSource : ∀ t (_rss : List (List Receipt1)),
      t.1.committed = true →
      (∀ r ∈ t.2, ∀ ix infos sg b a s body, r.1 = .call ix infos sg b a s body →
        ix.program_id = pool ∧ ForeignOnly43 pool token body) →
      CheckpointPoolSource58 pool token unsigned signed verifier writePost lamportPost t) :
    (committedNullifiers (fun t : ObservedTransaction13 => t.1.committed)
      (txPaymentNullifier pool) ts).Nodup ∧
    SpentOccupied (Occupied pool) markerKey
      (committedNullifiers (fun t : ObservedTransaction13 => t.1.committed)
        (txPaymentNullifier pool) ts) after := by
  have hS2Pool : ∀ t rss,
      CommittedPoolTx58 pool token key initial t rss → ∀ k,
      OccupiedMarker pool t.1.entry k → OccupiedMarker pool t.1.tentative k :=
    fun t rss hPool k hPre =>
      hPoolPreserve_discharged pool token key system initial systemId hPoolNeSys
        eqRow clone metas builders unsigned signed verifier writePost lamportPost
        createExecute createBoundary createMeta allocateMeta assignMeta transferMeta unsignedFrame signedFrame createFrame
        (verifierInvocation VerifierAccepts response) verifierBoundary verifierFrame
        ownerRow writeFrame lamportBoundary hTerminalFaithful hDepositFaithful hCheckpointSource
        t rss hPool k hPre
  have hMemClass : ∀ t ∈ ts, ∃ rss, TxClassFee58 pool token key initial t rss := by
    clear hThread
    induction hClasses with
    | nil => intro t ht; cases ht
    | @cons x y xs' ys' hxy _ ih =>
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hTail
      · exact ⟨y, hxy⟩
      · exact ih u hTail
  have hInd := no_double_spend
    (fun t : ObservedTransaction13 => t.1.before)
    (fun t : ObservedTransaction13 => t.1.after)
    (fun t : ObservedTransaction13 => t.1.committed)
    (txPaymentNullifier pool) (OccupiedMarker pool) markerKey ts before after
    (transactions13_to_sequence ts before after hThread)
    -- S1-pre:
    (by
      intro t ht hComm n hNull
      obtain ⟨rss, hClass⟩ := hMemClass t ht
      cases hClass with
      | old c58 =>
        cases c58 with
        | old c51 =>
          cases c51 with
          | kind x _ _ _ _ _ _ _ =>
            cases x with
            | existingSamePage a data rent rt rtOut cells lam root ix d top m sys ant fr facts =>
              have hNone := hNonTerminalPoolNoNullifier t rss
                (.deposit49 (.existingSamePage a data rent rt rtOut cells lam root ix d top m sys ant fr facts) trivial)
              rw [hNone] at hNull; cases hNull
            | genesisProgramOwned sys a data rent rt rtOut cells lam root ix d top ant fr facts =>
              have hNone := hNonTerminalPoolNoNullifier t rss
                (.deposit49 (.genesisProgramOwned sys a data rent rt rtOut cells lam root ix d top ant fr facts) trivial)
              rw [hNone] at hNull; cases hNull
            | rolloverProgramOwned sys a data rent rt rtOut cells lam root ix d top ant fr facts =>
              have hNone := hNonTerminalPoolNoNullifier t rss
                (.deposit49 (.rolloverProgramOwned sys a data rent rt rtOut cells lam root ix d top ant fr facts) trivial)
              rw [hNone] at hNull; cases hNull
            | genesisSystemCreated sys a data rent rt rtOut cells lam root ix d top rows ant fr rowS facts =>
              have hNone := hNonTerminalPoolNoNullifier t rss
                (.deposit49 (.genesisSystemCreated sys a data rent rt rtOut cells lam root ix d top rows ant fr rowS facts) trivial)
              rw [hNone] at hNull; cases hNull
            | rolloverSystemCreated sys a data rent rt rtOut cells lam root ix d top rows ant fr rowS facts =>
              have hNone := hNonTerminalPoolNoNullifier t rss
                (.deposit49 (.rolloverSystemCreated sys a data rent rt rtOut cells lam root ix d top rows ant fr rowS facts) trivial)
              rw [hNone] at hNull; cases hNull
            | withdrawal a data slot rent rt rtOut cells lam root ix d top m sys ant facts =>
              have hKey := (hWithdrawalMarkerKey t rss n hNull).1
                a data slot rent rt rtOut cells lam root ix d top m sys ant facts
              rw [← hKey]
              intro hOccM
              exact withdrawal_marker_unoccupied_before ant facts hPoolNeSys hOccM.1
          | failed _ hFail _ _ _ _ => rw [hFail] at hComm; cases hComm
          | foreign _ _ hEnum _ _ _ _ _ hRoots hForeign _ _ _ _ =>
            have hNone := foreign_txPaymentNullifier_none hEnum hForeign
            rw [hNone] at hNull; cases hNull
          | token _ _ _ _ _ hEnum _ _ _ _ _ hRoots hNoPool _ _ _ _ _ _ _ _ =>
            have hNone := token_txPaymentNullifier_none hEnum hNoPool
            rw [hNone] at hNull; cases hNull
        | checkpoint _ _ _ _ _ _ _ _ _ _ hPoolRoot hBodyOnly _ _ _ _ =>
          have hNone := hNonTerminalPoolNoNullifier t rss
            (.checkpoint (fun r hr ix infos sg b a s body heq =>
              ⟨hPoolRoot r hr ix infos sg b a s body heq, hBodyOnly r hr ix infos sg b a s body heq⟩))
          rw [hNone] at hNull; cases hNull
      | feeKind x _ _ _ _ _ _ _ =>
        cases x with
        | base x49 =>
          cases x49 with
          | existingSamePage a data rent rt rtOut cells lam root ix d top m sys ant fr facts =>
            have hNone := hNonTerminalPoolNoNullifier t rss
              (.deposit49 (.existingSamePage a data rent rt rtOut cells lam root ix d top m sys ant fr facts) trivial)
            rw [hNone] at hNull; cases hNull
          | genesisProgramOwned sys a data rent rt rtOut cells lam root ix d top ant fr facts =>
            have hNone := hNonTerminalPoolNoNullifier t rss
              (.deposit49 (.genesisProgramOwned sys a data rent rt rtOut cells lam root ix d top ant fr facts) trivial)
            rw [hNone] at hNull; cases hNull
          | rolloverProgramOwned sys a data rent rt rtOut cells lam root ix d top ant fr facts =>
            have hNone := hNonTerminalPoolNoNullifier t rss
              (.deposit49 (.rolloverProgramOwned sys a data rent rt rtOut cells lam root ix d top ant fr facts) trivial)
            rw [hNone] at hNull; cases hNull
          | genesisSystemCreated sys a data rent rt rtOut cells lam root ix d top rows ant fr rowS facts =>
            have hNone := hNonTerminalPoolNoNullifier t rss
              (.deposit49 (.genesisSystemCreated sys a data rent rt rtOut cells lam root ix d top rows ant fr rowS facts) trivial)
            rw [hNone] at hNull; cases hNull
          | rolloverSystemCreated sys a data rent rt rtOut cells lam root ix d top rows ant fr rowS facts =>
            have hNone := hNonTerminalPoolNoNullifier t rss
              (.deposit49 (.rolloverSystemCreated sys a data rent rt rtOut cells lam root ix d top rows ant fr rowS facts) trivial)
            rw [hNone] at hNull; cases hNull
          | withdrawal a data slot rent rt rtOut cells lam root ix d top m sys ant facts =>
            have hKey := (hWithdrawalMarkerKey t rss n hNull).1
              a data slot rent rt rtOut cells lam root ix d top m sys ant facts
            rw [← hKey]
            intro hOccM
            exact withdrawal_marker_unoccupied_before ant facts hPoolNeSys hOccM.1
        | withdrawalFee a data slot rent rt rtOut cells lam root ix d top m sys ant facts =>
          have hKey := (hWithdrawalMarkerKey t rss n hNull).2
            a data slot rent rt rtOut cells lam root ix d top m sys ant facts
          rw [← hKey]
          intro hOccM
          exact withdrawalFee_marker_unoccupied_before ant facts hPoolNeSys hOccM.1)
    -- S1-post (discharged from `withdrawal_marker_post_discharged` / `withdrawalFee_marker_post_discharged` + `image.property` for len = 208):
    (by
      intro t ht hComm n hNull
      obtain ⟨rss, hClass⟩ := hMemClass t ht
      cases hClass with
      | old c58 =>
        cases c58 with
        | old c51 =>
          cases c51 with
          | kind x _ _ _ _ _ _ _ =>
            cases x with
            | existingSamePage a data rent rt rtOut cells lam root ix d top m sys ant fr facts =>
              have hNone := hNonTerminalPoolNoNullifier t rss
                (.deposit49 (.existingSamePage a data rent rt rtOut cells lam root ix d top m sys ant fr facts) trivial)
              rw [hNone] at hNull; cases hNull
            | genesisProgramOwned sys a data rent rt rtOut cells lam root ix d top ant fr facts =>
              have hNone := hNonTerminalPoolNoNullifier t rss
                (.deposit49 (.genesisProgramOwned sys a data rent rt rtOut cells lam root ix d top ant fr facts) trivial)
              rw [hNone] at hNull; cases hNull
            | rolloverProgramOwned sys a data rent rt rtOut cells lam root ix d top ant fr facts =>
              have hNone := hNonTerminalPoolNoNullifier t rss
                (.deposit49 (.rolloverProgramOwned sys a data rent rt rtOut cells lam root ix d top ant fr facts) trivial)
              rw [hNone] at hNull; cases hNull
            | genesisSystemCreated sys a data rent rt rtOut cells lam root ix d top rows ant fr rowS facts =>
              have hNone := hNonTerminalPoolNoNullifier t rss
                (.deposit49 (.genesisSystemCreated sys a data rent rt rtOut cells lam root ix d top rows ant fr rowS facts) trivial)
              rw [hNone] at hNull; cases hNull
            | rolloverSystemCreated sys a data rent rt rtOut cells lam root ix d top rows ant fr rowS facts =>
              have hNone := hNonTerminalPoolNoNullifier t rss
                (.deposit49 (.rolloverSystemCreated sys a data rent rt rtOut cells lam root ix d top rows ant fr rowS facts) trivial)
              rw [hNone] at hNull; cases hNull
            | withdrawal a data slot rent rt rtOut cells lam root ix d top m sys ant facts =>
              have hKey := (hWithdrawalMarkerKey t rss n hNull).1
                a data slot rent rt rtOut cells lam root ix d top m sys ant facts
              rw [← hKey]
              obtain ⟨hOwn, payload, image, hEnc, hBytes⟩ :=
                withdrawal_marker_post_discharged eqRow clone metas createExecute createBoundary
                  unsigned signed createMeta allocateMeta assignMeta transferMeta
                  unsignedFrame signedFrame createFrame VerifierAccepts response verifier
                  verifierBoundary verifierFrame execute boundary frame writePost writeBoundary
                  lamportPost lamportBoundary ant facts (hTerminalFaithful.1 a data slot rent rt rtOut cells lam root ix d top m ant)
              refine ⟨⟨hOwn, encoded_marker_nonzero payload image
                (t.1.after (a 4).key).copied_data.deref hEnc hBytes⟩, ?_⟩
              rw [hBytes]
              exact image.property
          | failed _ hFail _ _ _ _ => rw [hFail] at hComm; cases hComm
          | foreign _ _ hEnum _ _ _ _ _ hRoots hForeign _ _ _ _ =>
            have hNone := foreign_txPaymentNullifier_none hEnum hForeign
            rw [hNone] at hNull; cases hNull
          | token _ _ _ _ _ hEnum _ _ _ _ _ hRoots hNoPool _ _ _ _ _ _ _ _ =>
            have hNone := token_txPaymentNullifier_none hEnum hNoPool
            rw [hNone] at hNull; cases hNull
        | checkpoint _ _ _ _ _ _ _ _ _ _ hPoolRoot hBodyOnly _ _ _ _ =>
          have hNone := hNonTerminalPoolNoNullifier t rss
            (.checkpoint (fun r hr ix infos sg b a s body heq =>
              ⟨hPoolRoot r hr ix infos sg b a s body heq, hBodyOnly r hr ix infos sg b a s body heq⟩))
          rw [hNone] at hNull; cases hNull
      | feeKind x _ _ _ _ _ _ _ =>
        cases x with
        | base x49 =>
          cases x49 with
          | existingSamePage a data rent rt rtOut cells lam root ix d top m sys ant fr facts =>
            have hNone := hNonTerminalPoolNoNullifier t rss
              (.deposit49 (.existingSamePage a data rent rt rtOut cells lam root ix d top m sys ant fr facts) trivial)
            rw [hNone] at hNull; cases hNull
          | genesisProgramOwned sys a data rent rt rtOut cells lam root ix d top ant fr facts =>
            have hNone := hNonTerminalPoolNoNullifier t rss
              (.deposit49 (.genesisProgramOwned sys a data rent rt rtOut cells lam root ix d top ant fr facts) trivial)
            rw [hNone] at hNull; cases hNull
          | rolloverProgramOwned sys a data rent rt rtOut cells lam root ix d top ant fr facts =>
            have hNone := hNonTerminalPoolNoNullifier t rss
              (.deposit49 (.rolloverProgramOwned sys a data rent rt rtOut cells lam root ix d top ant fr facts) trivial)
            rw [hNone] at hNull; cases hNull
          | genesisSystemCreated sys a data rent rt rtOut cells lam root ix d top rows ant fr rowS facts =>
            have hNone := hNonTerminalPoolNoNullifier t rss
              (.deposit49 (.genesisSystemCreated sys a data rent rt rtOut cells lam root ix d top rows ant fr rowS facts) trivial)
            rw [hNone] at hNull; cases hNull
          | rolloverSystemCreated sys a data rent rt rtOut cells lam root ix d top rows ant fr rowS facts =>
            have hNone := hNonTerminalPoolNoNullifier t rss
              (.deposit49 (.rolloverSystemCreated sys a data rent rt rtOut cells lam root ix d top rows ant fr rowS facts) trivial)
            rw [hNone] at hNull; cases hNull
          | withdrawal a data slot rent rt rtOut cells lam root ix d top m sys ant facts =>
            have hKey := (hWithdrawalMarkerKey t rss n hNull).1
              a data slot rent rt rtOut cells lam root ix d top m sys ant facts
            rw [← hKey]
            obtain ⟨hOwn, payload, image, hEnc, hBytes⟩ :=
              withdrawal_marker_post_discharged eqRow clone metas createExecute createBoundary
                unsigned signed createMeta allocateMeta assignMeta transferMeta
                unsignedFrame signedFrame createFrame VerifierAccepts response verifier
                verifierBoundary verifierFrame execute boundary frame writePost writeBoundary
                lamportPost lamportBoundary ant facts (hTerminalFaithful.1 a data slot rent rt rtOut cells lam root ix d top m ant)
            refine ⟨⟨hOwn, encoded_marker_nonzero payload image
              (t.1.after (a 4).key).copied_data.deref hEnc hBytes⟩, ?_⟩
            rw [hBytes]
            exact image.property
        | withdrawalFee a data slot rent rt rtOut cells lam root ix d top m sys ant facts =>
          have hKey := (hWithdrawalMarkerKey t rss n hNull).2
            a data slot rent rt rtOut cells lam root ix d top m sys ant facts
          rw [← hKey]
          obtain ⟨hOwn, payload, image, hEnc, hBytes⟩ :=
            withdrawalFee_marker_post_discharged eqRow clone metas createExecute createBoundary
              unsigned signed createMeta allocateMeta assignMeta transferMeta
              unsignedFrame signedFrame createFrame VerifierAccepts response verifier
              verifierBoundary verifierFrame execute boundary frame writePost writeBoundary
              lamportPost lamportBoundary ant facts (hTerminalFaithful.2 a data slot rent rt rtOut cells lam root ix d top m ant)
          refine ⟨⟨hOwn, encoded_marker_nonzero payload image
            (t.1.after (a 4).key).copied_data.deref hEnc hBytes⟩, ?_⟩
          rw [hBytes]
          exact image.property)
    -- S2 (Pool DISCHARGED via `hS2Pool`; foreign/token via adopted `hForeignPoolFrame`):
    (by
      intro t ht hComm k hOcc
      obtain ⟨rss, hClass⟩ := hMemClass t ht
      have hAfterEq : t.1.after = t.1.tentative := by simp [Transaction21.after, hComm]
      rw [hAfterEq]
      cases hClass with
      | old c58 =>
        cases c58 with
        | old c51 =>
          cases c51 with
          | kind x _ _ _ _ _ _ _ =>
            have hPre : OccupiedMarker pool t.1.entry k := by
              cases x with
              | existingSamePage _ _ _ _ _ _ _ _ _ _ _ _ sys _ _ f
              | genesisProgramOwned sys _ _ _ _ _ _ _ _ _ _ _ _ _ f
              | rolloverProgramOwned sys _ _ _ _ _ _ _ _ _ _ _ _ _ f
              | genesisSystemCreated sys _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f
              | rolloverSystemCreated sys _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f
              | withdrawal _ _ _ _ _ _ _ _ _ _ _ _ _ sys _ f =>
                exact (occupiedMarker_iff_preprocess pool sys t.1 k f.preprocess
                  (hPoolNeSys sys f.preprocess.1)).mp hOcc
            exact hS2Pool t rss (.kind x) k hPre
          | failed _ hFail _ _ _ _ => rw [hFail] at hComm; cases hComm
          | foreign sys hC _ _ _ hPre _ _ _ hFor _ _ _ _ =>
            have hPre' := (occupiedMarker_iff_preprocess pool sys t.1 k hPre
              (hPoolNeSys sys hPre.1)).mp hOcc
            exact hForeignPoolFrame t rss (.foreign hC hFor) k hPre'
          | token sys _ _ _ hC _ _ _ hPre _ _ _ hNoPool _ _ _ _ _ _ _ _ =>
            have hPre' := (occupiedMarker_iff_preprocess pool sys t.1 k hPre
              (hPoolNeSys sys hPre.1)).mp hOcc
            exact hForeignPoolFrame t rss (.token hC hNoPool) k hPre'
        | checkpoint sys hC _ _ _ hPre _ _ _ _ hPoolRoot hBodyOnly _ _ _ _ =>
          have hPre' := (occupiedMarker_iff_preprocess pool sys t.1 k hPre
            (hPoolNeSys sys hPre.1)).mp hOcc
          exact hS2Pool t rss (.checkpoint hC (fun r hr ix infos sg b a s body heq =>
            ⟨hPoolRoot r hr ix infos sg b a s body heq, hBodyOnly r hr ix infos sg b a s body heq⟩)) k hPre'
      | feeKind x _ _ _ _ _ _ _ =>
        have hPre : OccupiedMarker pool t.1.entry k := by
          cases x with
          | base x49 =>
            cases x49 with
            | existingSamePage _ _ _ _ _ _ _ _ _ _ _ _ sys _ _ f
            | genesisProgramOwned sys _ _ _ _ _ _ _ _ _ _ _ _ _ f
            | rolloverProgramOwned sys _ _ _ _ _ _ _ _ _ _ _ _ _ f
            | genesisSystemCreated sys _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f
            | rolloverSystemCreated sys _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f
            | withdrawal _ _ _ _ _ _ _ _ _ _ _ _ _ sys _ f =>
              exact (occupiedMarker_iff_preprocess pool sys t.1 k f.preprocess
                (hPoolNeSys sys f.preprocess.1)).mp hOcc
          | withdrawalFee _ _ _ _ _ _ _ _ _ _ _ _ _ sys _ f =>
            exact (occupiedMarker_iff_preprocess pool sys t.1 k f.preprocess
              (hPoolNeSys sys f.preprocess.1)).mp hOcc
        exact hS2Pool t rss (.feeKind x) k hPre)
    -- S3 (100% discharged from `FailedTransactionRow43`):
    (by
      intro t ht hFail k hOcc
      obtain ⟨rss, hClass⟩ := hMemClass t ht
      cases hClass with
      | old c58 =>
        cases c58 with
        | old c51 =>
          cases c51 with
          | failed sys hF _ hRow hPre _ =>
            exact failed_preserves_occupiedMarker pool sys t.1 hRow hF (hPoolNeSys sys hPre.1) k hOcc
          | kind x _ _ _ _ _ _ _ =>
            exfalso
            cases x with
            | existingSamePage _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f => rw [f.committed] at hFail; cases hFail
            | genesisProgramOwned _ _ _ _ _ _ _ _ _ _ _ _ _ _ f => rw [f.committed] at hFail; cases hFail
            | rolloverProgramOwned _ _ _ _ _ _ _ _ _ _ _ _ _ _ f => rw [f.committed] at hFail; cases hFail
            | genesisSystemCreated _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f => rw [f.committed] at hFail; cases hFail
            | rolloverSystemCreated _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f => rw [f.committed] at hFail; cases hFail
            | withdrawal _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f => rw [f.committed] at hFail; cases hFail
          | foreign _ hC _ _ _ _ _ _ _ _ _ _ _ _ => rw [hC] at hFail; cases hFail
          | token _ _ _ _ hC _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rw [hC] at hFail; cases hFail
        | checkpoint _ hC _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rw [hC] at hFail; cases hFail
      | feeKind x _ _ _ _ _ _ _ =>
        exfalso
        cases x with
        | base x49 =>
          cases x49 with
          | existingSamePage _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f => rw [f.committed] at hFail; cases hFail
          | genesisProgramOwned _ _ _ _ _ _ _ _ _ _ _ _ _ _ f => rw [f.committed] at hFail; cases hFail
          | rolloverProgramOwned _ _ _ _ _ _ _ _ _ _ _ _ _ _ f => rw [f.committed] at hFail; cases hFail
          | genesisSystemCreated _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f => rw [f.committed] at hFail; cases hFail
          | rolloverSystemCreated _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f => rw [f.committed] at hFail; cases hFail
          | withdrawal _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f => rw [f.committed] at hFail; cases hFail
        | withdrawalFee _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f => rw [f.committed] at hFail; cases hFail)
  refine ⟨hInd.1, fun n hn => (hInd.2 n hn).1⟩

#print axioms subgoal_i_marker_sized_writes
#print axioms subgoal_ii_no_marker_lamport_debit
#print axioms subgoal_iii_no_marker_owner_change_atom
#print axioms subgoal_iii_no_marker_owner_change_log
#print axioms fold_preserves_occupied_marker
#print axioms initialize_cpis_foreign
#print axioms initialize_root_preserves_occupied_marker
#print axioms terminal_root_preserves_occupied_marker32
#print axioms hPoolPreserve_discharged
#print axioms pool_sequence_no_double_spend_fee58_v3

end AspisSequenceInvariants.PoolPreserve58
end
