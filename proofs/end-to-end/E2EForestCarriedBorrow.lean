import E2EMerkleForestModel
import AspisVaultEveryWrite6
import AspisVaultPoolFold12
import AspisVaultTerminalConfig8
import AspisVaultTerminalToken8
import AspisVaultTransactionSequence13
import AspisVaultPhysicalCorrected6
import AspisMarkerCpiFold33
import AspisFailedRow43
import AspisTokenTree44
import AspisPoolHashChainCertified3
import AspisPoolHashCheckpointCodec4
import AspisPoolHashNextLane4
import contracts.EntryData
import contracts.S2TrustedSdkBorrow_PoolBorrowCarried
import PoolInvocationEnv7
import AspisVaultNestedResult15
import contracts.SdkTypeModels_poolPubkeyBytes
import contracts.SdkTypeModels_poolPubkeyEq

/-!
# E2EForestCarriedBorrow — Carried-Borrow, Ownership, Faithfulness & Pool-Hash Primitives for M-F1-6

Reuses the repaired `gm-dsinv5` double-spend framework on top of `main f8885630f3c`
(`OFFLOADS/pnland-ed79a5b0bb9/stage/objects`), with ZERO edits to existing modules and ZERO
single-snapshot all-states quantifiers (`PoolBorrowCarried` + per-root `EntryData` everywhere).

Contains:
1. **Adopted runtime ownership & nested-CPI rules**:
   - `PoolCpiOwnerWriteRow` & `AtomPoolOwnerWrite` (adopted `CandidateRuntimePoolOwnerWrite`, 8 Dec 2026).
   - `NestedPoolGate` & `nested_pool_call_aborts` (using adopted per-invocation
     `RuntimePoolNestedOutcome15At7` from `PoolInvocationEnv7`, 9 Dec 2026; zero 0-arg
     `runtime_stack_height_v1` constant).
   - `TreeEndpoints`, generic multi-step `Sequence`, and `Transactions13` / `Thread21` adapters.
2. **Named open hypotheses (never claimed adopted)**:
   - `DataOwnerEndpoint` / `DataOwnerFaithfulLogs` / `DataOwnerFaithfulTerminal`: data-and-owner
     projection of unadopted `RuntimeFaithful31` / `FaithfulLogs6`. Strictly weaker than both,
     valid on BOTH SPL and Native SOL (because `transfer_lamports_v1` touches only `copied_lamports`),
     coordinating with `gm-dsinv6`'s `RuntimeFaithful32` repair.
   - `ForeignZeroAssignAtom` / `ForeignZeroAssignCpi`: a non-Pool atom/CPI that changes an account's
     owner from `≠ pool` to `pool` leaves its `copied_data` all-zero (on single-syscall Solana atoms,
     follows from adopted `RuntimeOwnerChange8` + `CandidateRuntimePoolOwnerWrite`).
3. **Carried-borrow & account-format lemmas**:
   - `borrow_data_carried`, `account_data_len_carried`, `nonZeroBytes` checks for `ASM8` (384 B),
     `ASL8` (768 B), and `ASC8` (192 B).
   - `fold_preserves_pool_data_owner` & `fold_no_forged_nonzero_pool`: exact data/owner preservation
     and non-forgery across `Combined30.fold` logs.
4. **Exact `AspisX2` Poseidon2 & empty-root bridge** (100% symbolic, via `AspisPoolHashChainCertified3`):
   - `poolCompress`, `poolEmptyLeaf`, `emptyNode_pool_eq`, `pool_global_root_eq_forestSuperRoot`.

Zero `sorry`, zero `native_decide`, zero new axioms.
-/

set_option autoImplicit false
noncomputable section

namespace AspisE2E.ForestBase

open Aeneas Aeneas.Std AspisX2
open AspisRefine.Pool AspisRefine.Payment
open AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30 AspisRefine.Pool.Faithful31
open AspisRefine.Pool.InvocationEnv7
open AspisRefine.Pool.VaultConfig AspisRefine.Pool.VaultConfig.Write6
open AspisRefine.Pool.VaultConfig.Handlers12 AspisRefine.Pool.VaultConfig.Prefix8
open AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.Pool.VaultCons.Trace6
open AspisRefine.BorrowFix6Corrected
open AspisRefine.State.Log5 AspisRefine.State.Runtime6 AspisRefine.State.Fold8
open AspisRefine.State.MarkerFold33
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix43 AspisRefine.BorrowFix44
open AspisRefine.PoolHash1 AspisRefine.PoolHash2 AspisRefine.PoolHash3 AspisRefine.PoolHash3.Cert AspisRefine.PoolHash4
open AspisE2E.MerkleForest

attribute [local instance] Classical.propDecidable

local notation "solana" =>
  processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-! ## 1. Generic Multi-Step Threading & `Transactions13` / `Thread21` Adapters -/

/-- Ordered threading of states across a list of steps (transactions or roots). -/
def Sequence {State Step : Type}
    (stepPre stepPost : Step → State) : List Step → State → State → Prop
  | [], before, after => before = after
  | t :: ts, before, after => stepPre t = before ∧ Sequence stepPre stepPost ts (stepPost t) after

theorem thread21_to_sequence {es : List Execution21} {b a : PhysicalAccountState}
    (h : Thread21 es b a) :
    Sequence Execution21.pre Execution21.post es b a := by
  induction h with
  | nil _ => rfl
  | cons _ _ _ _ hPre _ ih => exact ⟨hPre, ih⟩

theorem transactions13_to_sequence
    (ts : List ObservedTransaction13) (before after : PhysicalAccountState)
    (h : Transactions13 ts before after) :
    Sequence (fun t : ObservedTransaction13 => t.1.before)
      (fun t : ObservedTransaction13 => t.1.after) ts before after := by
  induction ts generalizing before with
  | nil => exact h
  | cons t ts ih => exact ⟨h.1, ih t.1.after h.2⟩

theorem rootSuccess_of_allCalls_call
    {ix : solana_instruction.Instruction} {infos : Slice solana_account_info.AccountInfo}
    {sg : List solana_pubkey.Pubkey} {b a : PhysicalAccountState} {ok : Bool} {body : Execution21}
    (hAll : AllCallsSucceeded (.call ix infos sg b a ok body)) :
    (Execution21.call ix infos sg b a ok body).RootSuccess :=
  hAll.1

/-! ## 2. Adopted Runtime Ownership, Nested-CPI Rejection & Open Named Hypotheses -/

/-- Structural endpoint threading of an `Execution21` tree (same as `gm-dsinv5`). -/
def TreeEndpoints : Execution21 → Prop
  | .atom _ _ => True
  | .call _ _ _ b a _ body =>
      body.pre = b ∧ body.post = a ∧ TreeEndpoints body
  | .seq x y =>
      x.post = y.pre ∧ TreeEndpoints x ∧ TreeEndpoints y

/-- ADOPTED Solana runtime ownership rule (`CandidateRuntimePoolOwnerWrite`, adopted 8 Dec 2026)
projected onto the three CPI post-state primitives `(u, s, v)` of `Combined30.fold`. -/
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

/-- ADOPTED Solana runtime ownership rule (`CandidateRuntimePoolOwnerWrite`, adopted 8 Dec 2026)
at every atom of an `Execution21` tree under enclosing program `cur`. -/
def AtomPoolOwnerWrite (pool : solana_pubkey.Pubkey) :
    solana_pubkey.Pubkey → Execution21 → Prop
  | cur, .atom b a =>
      cur ≠ pool → ∀ k, (b k).copied_owner = pool →
        (a k).copied_data = (b k).copied_data ∧
        (a k).copied_owner = pool ∧
        (b k).copied_lamports.val ≤ (a k).copied_lamports.val
  | cur, .seq x y =>
      AtomPoolOwnerWrite pool cur x ∧ AtomPoolOwnerWrite pool cur y
  | _, .call ix _ _ _ _ _ body =>
      AtomPoolOwnerWrite pool ix.program_id body

/-- OPEN NAMED HYPOTHESIS (`ForeignZeroAssignAtom`, NOT adopted):
if a non-Pool atom `(b, a)` (`cur ≠ pool`) assigns a previously non-Pool-owned account `k` to
`pool` (`(b k).copied_owner ≠ pool` and `(a k).copied_owner = pool`), then `(a k).copied_data`
contains only zero bytes (`∀ x ∈ (a k).copied_data.deref.val, x = 0#u8`).
On single-syscall Solana atoms, this follows from adopted `RuntimeOwnerChange8` (`set_owner`
requires `is_zeroed`) + `CandidateRuntimePoolOwnerWrite` (non-Pool cannot write after `owner = pool`). -/
def ForeignZeroAssignAtom (pool : solana_pubkey.Pubkey) :
    solana_pubkey.Pubkey → Execution21 → Prop
  | cur, .atom b a =>
      cur ≠ pool → ∀ k, (b k).copied_owner ≠ pool → (a k).copied_owner = pool →
        ∀ x ∈ (a k).copied_data.deref.val, x = 0#u8
  | cur, .seq x y =>
      ForeignZeroAssignAtom pool cur x ∧ ForeignZeroAssignAtom pool cur y
  | _, .call ix _ _ _ _ _ body =>
      ForeignZeroAssignAtom pool ix.program_id body

/-- OPEN NAMED HYPOTHESIS (`ForeignZeroAssignCpi`, NOT adopted):
same zero-data assign clause projected onto the three CPI post-state primitives `(u, s, v)`:
any non-Pool CPI (`ix.program_id ≠ pool`) that transitions `k` from `(before k).copied_owner ≠ pool`
to `(after k).copied_owner = pool` (such as System `create_account` / `assign`) leaves
`(after k).copied_data` all-zero. -/
def ForeignZeroAssignCpi (pool : solana_pubkey.Pubkey)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) : Prop :=
  ∀ ix before key, (before key).copied_owner ≠ pool → ix.program_id ≠ pool →
    (∀ infos, (u ix infos before key).copied_owner = pool →
      ∀ x ∈ (u ix infos before key).copied_data.deref.val, x = 0#u8) ∧
    (∀ infos seeds, (s ix infos seeds before key).copied_owner = pool →
      ∀ x ∈ (s ix infos seeds before key).copied_data.deref.val, x = 0#u8) ∧
    (∀ infos, (v ix infos before key).copied_owner = pool →
      ∀ x ∈ (v ix infos before key).copied_data.deref.val, x = 0#u8)

/-- Per-invocation nested Pool CPI gate obligation on any subtree below a top-level root,
using ADOPTED `RuntimePoolNestedOutcome15At7` (`PoolInvocationEnv7`, 9 Dec 2026) and
per-invocation `env.stackHeight` (NO 0-argument `processor.runtime_stack_height_v1` constant,
so top-level Pool calls and nested Pool CPIs coexist without contradiction). -/
def NestedPoolGate (pool : solana_pubkey.Pubkey) : Execution21 → Prop
  | .atom _ _ => True
  | .seq x y => NestedPoolGate pool x ∧ NestedPoolGate pool y
  | .call ix infos sg b a s body =>
      (ix.program_id = pool →
        ∃ (env : InvocationSyscalls7) (height top : Usize),
          env.stackHeight = .ok height ∧
          solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok top ∧
          height ≠ top ∧
          AspisContracts.RuntimePoolNestedOutcome15At7 env pool height top
            (.call ix infos sg b a s body)) ∧
      NestedPoolGate pool body

/-- Under `AllCallsSucceeded` + `NestedPoolGate` (ADOPTED `RuntimePoolNestedOutcome15At7`),
NO nested Pool call can appear anywhere inside `tree` (`NoPool44 pool tree` is PROVED). -/
theorem nested_pool_call_aborts
    (pool : solana_pubkey.Pubkey) (tree : Execution21)
    (hAll : AllCallsSucceeded tree)
    (hGate : NestedPoolGate pool tree) :
    NoPool44 pool tree := by
  induction tree with
  | atom _ _ => trivial
  | seq x y ihx ihy => exact ⟨ihx hAll.1 hGate.1, ihy hAll.2 hGate.2⟩
  | call ix infos sg b a s body ih =>
    obtain ⟨hs, hBodyAll⟩ := hAll
    subst hs
    refine ⟨?_, ih hBodyAll hGate.2⟩
    intro hProg
    obtain ⟨env, height, top, hStack, hConst, hNe, hRow⟩ := hGate.1 hProg
    exact nested_outcome_violator7
      env pool height top hStack hConst hNe ix hProg infos sg b a body hRow

/-- OPEN NAMED HYPOTHESIS (`DataOwnerEndpoint`, NOT adopted):
data-and-owner projection of `Faithful31.Endpoint`. Unlike `RuntimeFaithful31` (which equates
`copied_lamports` too and is therefore FALSE on native SOL `transfer_lamports_v1`),
`DataOwnerEndpoint` equates ONLY `copied_owner` and `copied_data` across all keys, which holds
for BOTH SPL and Native SOL (coordinating with `gm-dsinv6`'s `RuntimeFaithful32` repair). -/
def DataOwnerEndpoint {R : Type}
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (log : List (Entry R)) (root : Execution21) : Prop :=
  ∀ k,
    (root.post k).copied_owner = (fold u s v w root.pre log k).copied_owner ∧
    (root.post k).copied_data = (fold u s v w root.pre log k).copied_data

/-- OPEN NAMED HYPOTHESIS (`DataOwnerFaithfulLogs`, NOT adopted):
data-and-owner weakening of `FaithfulLogs6`, valid on BOTH SPL and Native SOL. -/
def DataOwnerFaithfulLogs {R : Type} (successLogs : List (Entry R) → Prop)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (root : Execution21) : Prop :=
  root.RootSuccess → ∀ log, successLogs log → DataOwnerEndpoint u s v w log root

/-- OPEN NAMED HYPOTHESIS (`DataOwnerFaithfulTerminal`, NOT adopted):
data-and-owner weakening of `RuntimeFaithful31`, valid on BOTH SPL and Native SOL. -/
def DataOwnerFaithfulTerminal {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent) (runtime : R)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState) (root : Execution21) : Prop :=
  DataOwnerFaithfulLogs
    (fun log => ∃ after, run inst program accounts data slot rent runtime [] = .ok ((.Ok (), after), log))
    u s v w root

theorem dataOwnerFaithfulLogs_of_faithfulLogs6 {R : Type} {successLogs : List (Entry R) → Prop}
    {u : InvocationPostState} {s : SignedInvocationPostState}
    {v : InvocationPostState} {w : WriteDataPostState} {root : Execution21}
    (h : FaithfulLogs6 successLogs u s v w root) :
    DataOwnerFaithfulLogs successLogs u s v w root := by
  intro hSucc log hLog k
  have heq := h hSucc log hLog
  rw [heq]
  exact ⟨rfl, rfl⟩

theorem dataOwnerFaithfulTerminal_of_runtimeFaithful31 {R : Type} {inst : processor.PoolCpiRuntimeV1 R}
    {program : solana_pubkey.Pubkey} {accounts : Slice solana_account_info.AccountInfo}
    {data : Slice U8} {slot : U64} {rent : solana_rent.Rent} {runtime : R}
    {u : InvocationPostState} {s : SignedInvocationPostState}
    {v : InvocationPostState} {w : WriteDataPostState} {root : Execution21}
    (h : AspisContracts.RuntimeFaithful31 inst program accounts data slot rent runtime u s v w root) :
    DataOwnerFaithfulTerminal inst program accounts data slot rent runtime u s v w root := by
  intro hSucc log ⟨after, hRun⟩ k
  have heq := h hSucc after log hRun
  rw [heq]
  exact ⟨rfl, rfl⟩

/-! ## 3. Nonzero Data & Carried-Borrow Helpers (`PoolBorrowCarried` + per-root `EntryData`) -/

/-- An account's byte list contains at least one nonzero byte. -/
def HasNonzeroByte (bytes : List U8) : Prop := ∃ x ∈ bytes, x ≠ 0#u8

/-- A Pool-owned account whose `copied_data` has at least one nonzero byte. -/
def PoolNonzeroAccount (pool : solana_pubkey.Pubkey) (s : PhysicalAccountState)
    (k : solana_pubkey.Pubkey) : Prop :=
  (s k).copied_owner = pool ∧ HasNonzeroByte (s k).copied_data.deref.val

/-- Non-Pool tree preserves ALL Pool-owned accounts' data/owner AND never creates a new
Pool-owned account with nonzero data. -/
theorem nonPool_tree_data_owner_invariant
    (pool : solana_pubkey.Pubkey) (tree : Execution21) :
    ∀ cur, cur ≠ pool →
      NoPool44 pool tree →
      AllCallsSucceeded tree →
      TreeEndpoints tree →
      AtomPoolOwnerWrite pool cur tree →
      ForeignZeroAssignAtom pool cur tree →
      (∀ k, (tree.pre k).copied_owner = pool →
        (tree.post k).copied_owner = pool ∧ (tree.post k).copied_data = (tree.pre k).copied_data) ∧
      (∀ k, (tree.pre k).copied_owner ≠ pool → (tree.post k).copied_owner = pool →
        ∀ x ∈ (tree.post k).copied_data.deref.val, x = 0#u8) := by
  induction tree with
  | atom b a =>
    intro cur hNe _ _ _ hAtom hZero
    refine ⟨fun k hOwn => ?_, fun k hNotOwn hNowOwn => hZero hNe k hNotOwn hNowOwn⟩
    obtain ⟨hD, hO, _⟩ := hAtom hNe k hOwn
    exact ⟨hO, hD⟩
  | seq x y ihx ihy =>
    intro cur hNe hNoP hAll hEp hAtom hZero
    obtain ⟨hxOwn, hxNew⟩ := ihx cur hNe hNoP.1 hAll.1 hEp.2.1 hAtom.1 hZero.1
    obtain ⟨hyOwn, hyNew⟩ := ihy cur hNe hNoP.2 hAll.2 hEp.2.2 hAtom.2 hZero.2
    refine ⟨fun k hOwn => ?_, fun k hNotOwn hNowOwn => ?_⟩
    · obtain ⟨hO1, hD1⟩ := hxOwn k hOwn
      rw [hEp.1] at hO1 hD1
      obtain ⟨hO2, hD2⟩ := hyOwn k hO1
      exact ⟨hO2, hD2.trans hD1⟩
    · by_cases hMid : (x.post k).copied_owner = pool
      · have hZero1 := hxNew k hNotOwn hMid
        rw [hEp.1] at hMid hZero1
        obtain ⟨_, hD2⟩ := hyOwn k hMid
        change ∀ x_1 ∈ (y.post k).copied_data.deref.val, x_1 = 0#u8
        rw [hD2]
        exact hZero1
      · rw [hEp.1] at hMid
        exact hyNew k hMid hNowOwn
  | call ix infos sg b a s body ih =>
    intro cur _ hNoP hAll hEp hAtom hZero
    obtain ⟨hs, hBodyAll⟩ := hAll
    subst hs
    obtain ⟨hbOwn, hbNew⟩ := ih ix.program_id hNoP.1 hNoP.2 hBodyAll hEp.2.2 hAtom hZero
    refine ⟨fun k hOwn => ?_, fun k hNotOwn hNowOwn => ?_⟩
    · have h1 := hbOwn k (by rw [hEp.1]; exact hOwn)
      simpa [Execution21.pre, Execution21.post, hEp.1, hEp.2.1] using h1
    · have h1 := hbNew k (by rw [hEp.1]; exact hNotOwn) (by rw [hEp.2.1]; exact hNowOwn)
      simpa [Execution21.post, hEp.2.1] using h1

/-- Non-Pool root corollary: every Pool-owned nonzero account in `post` was ALREADY Pool-owned with
the exact same `copied_data` in `pre` (and vice versa). -/
theorem nonPool_root_pool_nonzero_iff
    (pool : solana_pubkey.Pubkey)
    (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
    (sg : List solana_pubkey.Pubkey) (b a : PhysicalAccountState) (s : Bool) (body : Execution21)
    (hNe : ix.program_id ≠ pool)
    (hAll : AllCallsSucceeded (.call ix infos sg b a s body))
    (hEp : TreeEndpoints (.call ix infos sg b a s body))
    (hAtom : AtomPoolOwnerWrite pool ix.program_id body)
    (hZero : ForeignZeroAssignAtom pool ix.program_id body)
    (hGate : NestedPoolGate pool body)
    (k : solana_pubkey.Pubkey) :
    ((b k).copied_owner = pool → (a k).copied_owner = pool ∧ (a k).copied_data = (b k).copied_data) ∧
    (PoolNonzeroAccount pool a k → (b k).copied_owner = pool ∧ (a k).copied_data = (b k).copied_data) := by
  have hNoP : NoPool44 pool body := nested_pool_call_aborts pool body hAll.2 hGate
  obtain ⟨hs, hBodyAll⟩ := hAll
  subst hs
  obtain ⟨hOwn, hNew⟩ := nonPool_tree_data_owner_invariant pool (.call ix infos sg b a true body)
    ix.program_id hNe ⟨hNe, hNoP⟩ ⟨rfl, hBodyAll⟩ hEp hAtom hZero
  dsimp only [Execution21.pre, Execution21.post, ↓reduceIte] at hOwn hNew
  refine ⟨hOwn k, fun ⟨hAOwn, x, hxMem, hxNe⟩ => ?_⟩
  by_cases hBOwn : (b k).copied_owner = pool
  · exact ⟨hBOwn, (hOwn k hBOwn).2⟩
  · exact False.elim (hxNe (hNew k hBOwn hAOwn x hxMem))

/-- Carried-borrow data read (`PoolBorrowCarried` + per-root `EntryData`). -/
theorem borrow_data_carried
    (cellBytes : PoolCellBytes)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (before : PhysicalAccountState)
    (account : solana_account_info.AccountInfo)
    (hCell : cellBytes account.data = (before account.key).copied_data.deref)
    (guard : core.cell.Ref (Slice U8))
    (release : core.result.Result (core.cell.Ref (Slice U8)) solana_program_error.ProgramError → Unit)
    (bytes : Slice U8)
    (hb : solana_account_info.AccountInfo.try_borrow_data account = .ok (.Ok guard, release))
    (hd : core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard = .ok bytes) :
    bytes = (before account.key).copied_data.deref :=
  (carried account guard release bytes hb hd).trans hCell

theorem account_data_len_carried
    (cellBytes : PoolCellBytes)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (before : PhysicalAccountState)
    (account : solana_account_info.AccountInfo)
    (hCell : cellBytes account.data = (before account.key).copied_data.deref)
    (len : Usize)
    (h : pair_forest.account_data_len_v1 account = .ok (.Ok len)) :
    len.val = (before account.key).copied_data.deref.val.length := by
  unfold pair_forest.account_data_len_v1 at h
  obtain ⟨⟨res, back⟩, hb, h⟩ := bind_ok_inv _ _ _ h
  cases res with
  | Err _ => simp at h
  | Ok guard =>
    obtain ⟨bytes, hd, h⟩ := bind_ok_inv _ _ _ h
    have he := core.result.Result.Ok.inj (Result.ok_injective h)
    have hbytes := borrow_data_carried cellBytes carried before account hCell guard back bytes hb hd
    rw [← he]
    simp only [hbytes, Slice.len, Usize.ofNatCore_val_eq]

/-! ## 4. Account Format Sizes & Nonzero Magic Bytes (`ASC8` 192 B, `ASM8` 384 B, `ASL8` 768 B) -/

theorem decode_checkpoint_len_192
    (bytes : Slice U8)
    (ck : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestCheckpointV1)
    (h : aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_checkpoint_v1 bytes =
      .ok (.Ok ck)) :
    bytes.val.length = 192 := by
  unfold aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_checkpoint_v1 at h
  dsimp only at h
  by_cases hEq : Slice.len bytes =
      aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES
  · have hVal := congrArg UScalar.val hEq
    simpa [Slice.len,
      aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES] using hVal
  · have hNe : (Slice.len bytes !=
        aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES) = true :=
      bne_iff_ne.mpr hEq
    rw [hNe] at h
    simp only [↓reduceIte, Result.ok.injEq, reduceCtorEq] at h

/-- Helper: if `PartialEqSlice.eq` returns `false` on `s != magic` where `magic` begins with `65#u8`,
then `s.val` has first byte `65#u8 ≠ 0#u8`, hence `HasNonzeroByte bytes.val`. -/
private theorem slice_eq_magic_has_nonzero
    (bytes s s1 : Slice U8) (magic : Array U8 4#usize)
    (hSlice : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
      bytes { «end» := 4#usize } = .ok s)
    (hMagic : core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice U8)) magic () = .ok s1)
    (hNeFalse : core.cmp.PartialEq.ne.trait_default
      (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) s s1 = .ok false)
    (hHead : magic.val[0]? = some 65#u8) :
    HasNonzeroByte bytes.val := by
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
  have hvalEq : bytes.val.take 4 = magic.val := hsEq.symm.trans (congrArg Slice.val hsSame |>.trans hs1Eq)
  have hmem : 65#u8 ∈ bytes.val.take 4 := by
    rw [hvalEq]
    exact List.mem_of_getElem? hHead
  exact ⟨65#u8, List.mem_of_mem_take hmem, by decide⟩

theorem decode_checkpoint_nonzero
    (bytes : Slice U8)
    (ck : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestCheckpointV1)
    (h : aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_checkpoint_v1 bytes =
      .ok (.Ok ck)) :
    HasNonzeroByte bytes.val := by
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
    exact slice_eq_magic_has_nonzero bytes s s1
      aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_CHECKPOINT_MAGIC
      hs hs1 hb (by
        unfold aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_CHECKPOINT_MAGIC
        simp [Array.make_val])

theorem decode_master_len_384
    (bytes : Slice U8)
    (m : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1)
    (h : aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_master_v1 bytes =
      .ok (.Ok m)) :
    bytes.val.length = 384 := by
  unfold aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_master_v1 at h
  dsimp only at h
  by_cases hEq : Slice.len bytes =
      aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES
  · have hVal := congrArg UScalar.val hEq
    simpa [Slice.len,
      aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES] using hVal
  · have hNe : (Slice.len bytes !=
        aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES) = true :=
      bne_iff_ne.mpr hEq
    rw [hNe] at h
    simp only [↓reduceIte, Result.ok.injEq, reduceCtorEq] at h

theorem decode_master_nonzero
    (bytes : Slice U8)
    (m : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1)
    (h : aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_master_v1 bytes =
      .ok (.Ok m)) :
    HasNonzeroByte bytes.val := by
  have hLen := decode_master_len_384 bytes m h
  unfold aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_master_v1 at h
  dsimp only at h
  have hLenEq : (Slice.len bytes !=
      aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES) = false := by
    rw [bne_eq_false_iff_eq]
    apply UScalar.eq_of_val_eq
    simpa [Slice.len,
      aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES] using hLen
  rw [hLenEq] at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨s, hs, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨s1, hs1, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨b, hb, h⟩ := bind_ok_inv _ _ _ h
  cases b with
  | true => simp at h
  | false =>
    exact slice_eq_magic_has_nonzero bytes s s1
      aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_MAGIC
      hs hs1 hb (by
        unfold aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_MAGIC
        simp [Array.make_val])

theorem lane_bytes_const_768 :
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

theorem decode_lane_len_768
    (bytes : Slice U8) (empty : EmptyRoots12)
    (lane : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1)
    (h : aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_lane_state_v1
      bytes empty = .ok (.Ok lane)) :
    bytes.val.length = 768 := by
  unfold aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_lane_state_v1 at h
  rw [lane_bytes_const_768, bind_ok] at h
  by_cases hEq : Slice.len bytes = 768#usize
  · have hVal := congrArg UScalar.val hEq
    simpa [Slice.len] using hVal
  · have hNe : (Slice.len bytes != 768#usize) = true := bne_iff_ne.mpr hEq
    rw [hNe] at h
    simp only [↓reduceIte, Result.ok.injEq, reduceCtorEq] at h

theorem decode_lane_nonzero
    (bytes : Slice U8) (empty : EmptyRoots12)
    (lane : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1)
    (h : aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_lane_state_v1
      bytes empty = .ok (.Ok lane)) :
    HasNonzeroByte bytes.val := by
  have hLen := decode_lane_len_768 bytes empty lane h
  unfold aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_lane_state_v1 at h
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
  | true => simp at h
  | false =>
    exact slice_eq_magic_has_nonzero bytes s s1
      aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_MAGIC
      hs hs1 hb (by
        unfold aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_MAGIC
        simp [Array.make_val])

theorem decode_lane_inv_len_768
    (bytes : Slice U8) (master : solana_pubkey.Pubkey) (expected_lane bump : U8)
    (lane : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1)
    (h : pair_forest.decode_lane_bytes_from_program_invariant_v1 bytes master expected_lane bump =
      .ok (.Ok lane)) :
    bytes.val.length = 768 := by
  unfold pair_forest.decode_lane_bytes_from_program_invariant_v1 at h
  rw [lane_bytes_const_768, bind_ok] at h
  by_cases hEq : Slice.len bytes = 768#usize
  · have hVal := congrArg UScalar.val hEq
    simpa [Slice.len] using hVal
  · have hNe : (Slice.len bytes != 768#usize) = true := bne_iff_ne.mpr hEq
    rw [hNe] at h
    simp only [↓reduceIte] at h
    obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
    cases Result.ok_injective h

theorem decode_lane_inv_nonzero
    (bytes : Slice U8) (master : solana_pubkey.Pubkey) (expected_lane bump : U8)
    (lane : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1)
    (h : pair_forest.decode_lane_bytes_from_program_invariant_v1 bytes master expected_lane bump =
      .ok (.Ok lane)) :
    HasNonzeroByte bytes.val := by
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
    exact slice_eq_magic_has_nonzero bytes s s1
      aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_MAGIC
      hs hs1 hb (by
        unfold aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_MAGIC
        simp [Array.make_val])

/-- `page_bytes_are_zero s = .ok true` implies every byte of `s` is `0#u8` (hence `¬ HasNonzeroByte`). -/
theorem page_bytes_are_zero_all_zero (s : Slice U8)
    (h : history.page_bytes_are_zero s = .ok true) :
    ∀ x ∈ s.val, x = 0#u8 := by
  unfold history.page_bytes_are_zero at h
  obtain ⟨isEmpty, hEmpty, h⟩ := bind_ok_inv _ _ _ h
  cases isEmpty with
  | true =>
    unfold core.slice.Slice.is_empty at hEmpty
    have hLen0 : s.val.length = 0 := by
      have := Result.ok_injective hEmpty
      simpa [Slice.length] using of_decide_eq_true this
    intro x hx
    obtain ⟨j, hj, _⟩ := List.getElem_of_mem hx
    omega
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    have hPos : 0 < s.val.length := by
      unfold core.slice.Slice.is_empty at hEmpty
      have hne : s.val.length ≠ 0 := by
        have := Result.ok_injective hEmpty
        simpa [Slice.length] using of_decide_eq_false this
      omega
    obtain ⟨b0, hb0, h⟩ := bind_ok_inv _ _ _ h
    have hb0Val : b0 = s.val[0]'hPos := by
      simp only [Slice.index_usize, Slice.getElem?_Usize_eq, UScalar.ofNatCore_val_eq] at hb0
      rw [List.getElem?_eq_getElem hPos] at hb0
      exact (Result.ok_injective hb0).symm
    by_cases h0 : b0 = 0#u8
    · simp only [h0, ↓reduceIte, lift, bind_ok] at h
      obtain ⟨pre, hPre, h⟩ := bind_ok_inv _ _ _ h
      obtain ⟨suf, hSuf, h⟩ := bind_ok_inv _ _ _ h
      rw [byte_slice_eq3] at h
      have hEqSlices : pre = suf := of_decide_eq_true (Result.ok_injective h)
      have hSub : (Usize.wrapping_sub (Slice.len s) 1#usize).val = s.val.length - 1 := by
        have hGe : 1 ≤ (Slice.len s).val := by
          have : 1 ≤ s.val.length := hPos
          simpa [Slice.len] using this
        have := small_sub12 (Slice.len s) 1#usize (by scalar_tac)
        simpa [Slice.len] using this
      have hPreVal : pre.val = s.val.take (s.val.length - 1) := by
        simp only [core.slice.index.Slice.index] at hPre
        unfold core.slice.index.SliceIndexRangeToUsizeSlice.index at hPre
        dsimp only at hPre
        split at hPre
        · have he := Result.ok_injective hPre
          rw [← he]
          simp [Slice.val, Slice.from, List.slice, Data.ListN.ListN.from_to_inverse, hSub]
        · exact False.elim (fail_not_ok hPre)
      have hSufVal : suf.val = s.val.drop 1 := by
        simp only [core.slice.index.Slice.index] at hSuf
        unfold core.slice.index.SliceIndexRangeFromUsizeSlice.index at hSuf
        dsimp only at hSuf
        split at hSuf
        · have he := Result.ok_injective hSuf
          rw [← he]
          simp [Slice.drop, Slice.val, Slice.from, Data.ListN.ListN.from_to_inverse, List.drop_one]
        · exact False.elim (fail_not_ok hSuf)
      have hShift : s.val.take (s.val.length - 1) = s.val.drop 1 :=
        hPreVal.symm.trans ((congrArg Slice.val hEqSlices).trans hSufVal)
      have hAllIdx : ∀ j (hj : j < s.val.length), s.val[j]'hj = 0#u8 := by
        intro j
        induction j with
        | zero => intro _; rw [← hb0Val]; exact h0
        | succ j ih =>
          intro hj
          have hjLt : j < (s.val.take (s.val.length - 1)).length := by
            rw [List.length_take]; omega
          have hStep := congrArg (fun l : List U8 => l[j]?) hShift
          rw [List.getElem?_eq_getElem hjLt, List.getElem?_eq_getElem (by rw [List.length_drop]; omega)] at hStep
          have hEqElem := Option.some.inj hStep
          rw [List.getElem_take, List.getElem_drop] at hEqElem
          have : s.val[1 + j]'(by omega) = s.val[j]'(by omega) := hEqElem.symm
          have : s.val[j + 1]'hj = s.val[j]'(by omega) := by simpa [Nat.add_comm] using this
          rw [this]
          exact ih (by omega)
      intro x hx
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
      exact hAllIdx j hj
    · rw [if_neg h0] at h
      exact False.elim (Bool.noConfusion (Result.ok_injective h))

theorem not_hasNonzeroByte_of_zeroed (s : Slice U8)
    (h : history.page_bytes_are_zero s = .ok true) :
    ¬ HasNonzeroByte s.val := by
  rintro ⟨x, hx, hne⟩
  exact hne (page_bytes_are_zero_all_zero s h x hx)

/-! ## 5. General `Combined30.fold` Data/Owner Preservation & Non-Forgery -/

/-- Across a log whose every `.pool` call has `ix.program_id ≠ pool`, every `.verifier` call has
`ix.program_id ≠ pool`, and every `.WRITE` targets a key `≠ k`, `fold` preserves `(s k).copied_owner`
and `(s k).copied_data` for Pool-owned `k` AND never turns a non-Pool-owned `k` into a Pool-owned
account with nonzero data. -/
theorem fold_preserves_unwritten_pool_key {R : Type}
    (pool : solana_pubkey.Pubkey)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (ownerRow : PoolCpiOwnerWriteRow pool u s v)
    (zeroAssign : ForeignZeroAssignCpi pool u s v)
    (writeFrame : AspisContracts.AccountWriteBoundary.poolFrame12 w)
    (before : PhysicalAccountState) (log : List (Entry R)) (k : solana_pubkey.Pubkey)
    (hCpiNe : ∀ e ∈ log, match e with
      | .pool c => (instruction c).program_id ≠ pool
      | .verifier (.invoke_for_return_data _ _ ix _ _) => ix.program_id ≠ pool
      | .WRITE a _ _ _ _ => a.key ≠ k) :
    ((before k).copied_owner = pool →
      (fold u s v w before log k).copied_owner = pool ∧
      (fold u s v w before log k).copied_data = (before k).copied_data) ∧
    ((before k).copied_owner ≠ pool →
      (fold u s v w before log k).copied_owner = pool →
      ∀ x ∈ (fold u s v w before log k).copied_data.deref.val, x = 0#u8) := by
  induction log generalizing before with
  | nil =>
    exact ⟨fun h => ⟨h, rfl⟩, fun h1 h2 => False.elim (h1 h2)⟩
  | cons e rest ih =>
    have he := hCpiNe e (List.mem_cons_self ..)
    have hrest : ∀ e' ∈ rest, match e' with
        | .pool c => (instruction c).program_id ≠ pool
        | .verifier (.invoke_for_return_data _ _ ix _ _) => ix.program_id ≠ pool
        | .WRITE a _ _ _ _ => a.key ≠ k :=
      fun e' hm => hCpiNe e' (List.mem_cons_of_mem _ hm)
    have hStep :
        ((before k).copied_owner = pool →
          (effect u s v w before e k).copied_owner = pool ∧
          (effect u s v w before e k).copied_data = (before k).copied_data) ∧
        ((before k).copied_owner ≠ pool →
          (effect u s v w before e k).copied_owner = pool →
          ∀ x ∈ (effect u s v w before e k).copied_data.deref.val, x = 0#u8) := by
      cases e with
      | pool c =>
        dsimp only at he
        cases c with
        | invoke _ _ ix infos _ =>
          refine ⟨fun hO => ?_, fun hNO hNow => (zeroAssign ix before k hNO he).1 infos hNow⟩
          have h := (ownerRow ix before k hO he).1 infos
          exact ⟨h.2.1.trans hO, h.1⟩
        | invoke_signed _ _ ix infos seeds _ =>
          refine ⟨fun hO => ?_, fun hNO hNow => (zeroAssign ix before k hNO he).2.1 infos seeds hNow⟩
          have h := (ownerRow ix before k hO he).2.1 infos seeds
          exact ⟨h.2.1.trans hO, h.1⟩
        | invoke_copy_v1 _ _ ix infos _ _ =>
          refine ⟨fun hO => ?_, fun hNO hNow => (zeroAssign ix before k hNO he).1 infos hNow⟩
          have h := (ownerRow ix before k hO he).1 infos
          exact ⟨h.2.1.trans hO, h.1⟩
        | invoke_copy_two_v1 _ _ ix infos _ _ _ =>
          refine ⟨fun hO => ?_, fun hNO hNow => (zeroAssign ix before k hNO he).1 infos hNow⟩
          have h := (ownerRow ix before k hO he).1 infos
          exact ⟨h.2.1.trans hO, h.1⟩
        | invoke_signed_copy_v1 _ _ ix infos seeds _ _ =>
          refine ⟨fun hO => ?_, fun hNO hNow => (zeroAssign ix before k hNO he).2.1 infos seeds hNow⟩
          have h := (ownerRow ix before k hO he).2.1 infos seeds
          exact ⟨h.2.1.trans hO, h.1⟩
        | invoke_signed_copy_owner_and_account_v1 _ _ ix infos seeds _ _ _ =>
          refine ⟨fun hO => ?_, fun hNO hNow => (zeroAssign ix before k hNO he).2.1 infos seeds hNow⟩
          have h := (ownerRow ix before k hO he).2.1 infos seeds
          exact ⟨h.2.1.trans hO, h.1⟩
        | invoke_signed_copy_two_v1 _ _ ix infos seeds _ _ _ =>
          refine ⟨fun hO => ?_, fun hNO hNow => (zeroAssign ix before k hNO he).2.1 infos seeds hNow⟩
          have h := (ownerRow ix before k hO he).2.1 infos seeds
          exact ⟨h.2.1.trans hO, h.1⟩
      | verifier vc =>
        cases vc with
        | invoke_for_return_data _ _ ix infos _ =>
          dsimp only at he
          refine ⟨fun hO => ?_, fun hNO hNow => (zeroAssign ix before k hNO he).2.2 infos hNow⟩
          have h := (ownerRow ix before k hO he).2.2 infos
          exact ⟨h.2.1.trans hO, h.1⟩
      | WRITE a lo hi bytes ans =>
        dsimp only at he
        have hEq := writeFrame a lo hi bytes before k he
        change ((before k).copied_owner = pool →
            (w a lo hi bytes before k).copied_owner = pool ∧
            (w a lo hi bytes before k).copied_data = (before k).copied_data) ∧
          ((before k).copied_owner ≠ pool →
            (w a lo hi bytes before k).copied_owner = pool →
            ∀ x ∈ (w a lo hi bytes before k).copied_data.deref.val, x = 0#u8)
        rw [hEq]
        exact ⟨fun h => ⟨h, rfl⟩, fun h1 h2 => False.elim (h1 h2)⟩
    obtain ⟨ihOwn, ihNew⟩ := ih (effect u s v w before e) hrest
    refine ⟨fun hO => ?_, fun hNO hNow => ?_⟩
    · obtain ⟨hO1, hD1⟩ := hStep.1 hO
      obtain ⟨hO2, hD2⟩ := ihOwn hO1
      exact ⟨hO2, hD2.trans hD1⟩
    · by_cases hMid : (effect u s v w before e k).copied_owner = pool
      · have hz1 := hStep.2 hNO hMid
        obtain ⟨_, hD2⟩ := ihOwn hMid
        change ∀ x ∈ (fold u s v w (effect u s v w before e) rest k).copied_data.deref.val, x = 0#u8
        rw [hD2]
        exact hz1
      · exact ihNew hMid hNow

/-- Every `SystemBuilt` instruction targets `system_program.id`. -/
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

/-- Every CPI in a call log targets a program `≠ pool`. -/
def ForeignPoolLog {R : Type} (pool : solana_pubkey.Pubkey)
    (state : R × List (CallRecord R)) : Prop :=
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

theorem foreign_create_or_allocate_pda {R : Type}
    (builders : SystemBuilders12) (pool : solana_pubkey.Pubkey)
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
    (inst : processor.PoolCpiRuntimeV1 R)
    (runtime : R × List (CallRecord R)) (payer : solana_account_info.AccountInfo)
    (payer_owner : solana_pubkey.Pubkey) (account system_program_account : solana_account_info.AccountInfo)
    (exact_bytes : Usize) (owner : solana_pubkey.Pubkey) (signer_seeds : Slice (Slice U8))
    (answer : core.result.Result Unit solana_program_error.ProgramError)
    (final : R × List (CallRecord R))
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
           (system_built_ne_pool builders pool hPoolNeSys _ (.allocate _ _ (by assumption))))
      | (apply invoke_signed_foreign pool inst _ _ _ _ _ _ (by assumption) _
           (system_built_ne_pool builders pool hPoolNeSys _ (.create _ _ _ _ _ (by assumption))))
      | (apply invoke_signed_foreign pool inst _ _ _ _ _ _ (by assumption) _
           (system_built_ne_pool builders pool hPoolNeSys _ (.assign _ _ (by assumption))))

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

theorem foreign_initialize_vault_account {R : Type}
    (builders : SystemBuilders12) (pool token : solana_pubkey.Pubkey)
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
    (hPoolNeTok : pool ≠ token) (hTok : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (inst : processor.PoolCpiRuntimeV1 R)
    (runtime : R × List (CallRecord R))
    (program_id poolKey : solana_pubkey.Pubkey)
    (mint vault_account token_program payer : solana_account_info.AccountInfo)
    (payer_owner : solana_pubkey.Pubkey) (system_program_account : solana_account_info.AccountInfo)
    (preparation : processor.VaultPreparationV1)
    (answer : core.result.Result Unit solana_program_error.ProgramError)
    (final : R × List (CallRecord R))
    (h : processor.initialize_vault_account (logged inst) runtime program_id poolKey mint
      vault_account token_program payer payer_owner system_program_account preparation = .ok (answer, final))
    (hi : ForeignPoolLog pool runtime) : ForeignPoolLog pool final := by
  unfold processor.initialize_vault_account at h
  accepted_steps h
  all_goals
    try (have he := Result.ok_injective h; cases he)
    repeat' first
      | exact hi
      | (apply invoke_copy_foreign pool inst _ _ _ _ _ _ (by assumption) _
           (by have hpEq : _ = token := Result.ok_injective ((by assumption : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok _).symm.trans hTok)
               simpa [hpEq] using Ne.symm hPoolNeTok))
      | exact foreign_create_or_allocate_pda builders pool hPoolNeSys inst _ _ _ _ _ _ _ _ _ _ (by assumption) hi

theorem foreign_initialize_native_vault_account {R : Type}
    (builders : SystemBuilders12) (pool : solana_pubkey.Pubkey)
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
    (inst : processor.PoolCpiRuntimeV1 R)
    (runtime : R × List (CallRecord R))
    (program_id poolKey : solana_pubkey.Pubkey)
    (vault_account payer : solana_account_info.AccountInfo)
    (payer_owner : solana_pubkey.Pubkey) (system_program_account : solana_account_info.AccountInfo)
    (preparation : processor.VaultPreparationV1) (rent : solana_rent.Rent)
    (answer : core.result.Result Unit solana_program_error.ProgramError)
    (final : R × List (CallRecord R))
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
    (program_id : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (plan : pair_forest.InitializePlanV1) (lane : Usize)
    (payer_owner : Option solana_pubkey.Pubkey) (runtime : R × List (CallRecord R))
    (answer : core.result.Result (Option solana_pubkey.Pubkey × Option account_write.AccountCopyV1)
      solana_program_error.ProgramError)
    (final : R × List (CallRecord R))
    (h : pair_forest.create_initialize_lane_if_needed_v1 (logged inst) program_id accounts plan lane
      payer_owner runtime = .ok (answer, final))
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
    (program_id : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (plan : pair_forest.InitializePlanV1) (lane : Usize)
    (payer_owner : Option solana_pubkey.Pubkey) (runtime : R × List (CallRecord R))
    (answer : core.result.Result (Option solana_pubkey.Pubkey × Option account_write.AccountCopyV1)
      solana_program_error.ProgramError)
    (final : R × List (CallRecord R))
    (h : pair_forest.create_native_initialize_lane_if_needed_v1 (logged inst) program_id accounts plan lane
      payer_owner runtime = .ok (answer, final))
    (hi : ForeignPoolLog pool runtime) : ForeignPoolLog pool final := by
  unfold pair_forest.create_native_initialize_lane_if_needed_v1 at h
  accepted_steps h
  all_goals
    try (have he := Result.ok_injective h; cases he)
    first
    | exact hi
    | exact foreign_create_or_allocate_pda_copy_owner_and_account builders pool hPoolNeSys inst _ _ _ _ _ _ _ _ _ _ (by assumption) hi

private theorem foreign_match_ok {R A B : Type} (pool : solana_pubkey.Pubkey)
    {final : R × List (CallRecord R)}
    {m : Result (core.result.Result A solana_program_error.ProgramError × (R × List (CallRecord R)))}
    {k : A → R × List (CallRecord R) → Result (core.result.Result B solana_program_error.ProgramError × (R × List (CallRecord R)))}
    {ans : core.result.Result B solana_program_error.ProgramError}
    (h : (do
        let (r, rt1) ← m
        match r with
        | core.result.Result.Ok val => k val rt1
        | core.result.Result.Err err => Result.ok (core.result.Result.Err err, rt1)) = .ok (ans, final))
    (hm : ∀ a rt1, m = .ok (a, rt1) → ForeignPoolLog pool rt1)
    (hk : ∀ val rt1, ForeignPoolLog pool rt1 → k val rt1 = .ok (ans, final) → ForeignPoolLog pool final) :
    ForeignPoolLog pool final := by
  obtain ⟨⟨r, rt1⟩, h1, h⟩ := bind_ok_inv _ _ _ h
  have hF1 := hm r rt1 h1
  cases r with
  | Ok val => exact hk val rt1 hF1 h
  | Err err =>
    have hEq := congrArg Prod.snd (Result.ok_injective h)
    dsimp only at hEq
    subst hEq
    exact hF1

private theorem foreign_init_lanes_tail {R : Type}
    (builders : SystemBuilders12) (pool token : solana_pubkey.Pubkey)
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
    (hPoolNeTok : pool ≠ token) (hTok : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (inst : processor.PoolCpiRuntimeV1 R)
    (program_id : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (plan : pair_forest.InitializePlanV1)
    (ai1 ai2 ai3 ai4 ai5 : solana_account_info.AccountInfo)
    (mc : Option account_write.AccountCopyV1)
    (po0 : Option solana_pubkey.Pubkey) (rt0 final : R × List (CallRecord R))
    (answer : core.result.Result pair_forest.InitializeCreatedV1 solana_program_error.ProgramError)
    (hF0 : ForeignPoolLog pool rt0)
    (hk : (do
      let (r1, rt1) ← pair_forest.create_initialize_lane_if_needed_v1 (logged inst) program_id accounts plan 0#usize po0 rt0
      match r1 with
      | core.result.Result.Ok created =>
        let (po1, lc0) := created
        let (r2, rt2) ← pair_forest.create_initialize_lane_if_needed_v1 (logged inst) program_id accounts plan 1#usize po1 rt1
        match r2 with
        | core.result.Result.Ok created1 =>
          let (po2, lc1) := created1
          let (r3, rt3) ← pair_forest.create_initialize_lane_if_needed_v1 (logged inst) program_id accounts plan 2#usize po2 rt2
          match r3 with
          | core.result.Result.Ok created2 =>
            let (po3, lc2) := created2
            let (r4, rt4) ← pair_forest.create_initialize_lane_if_needed_v1 (logged inst) program_id accounts plan 3#usize po3 rt3
            match r4 with
            | core.result.Result.Ok created3 =>
              let (po4, lc3) := created3
              let (r5, rt5) ← pair_forest.create_initialize_lane_if_needed_v1 (logged inst) program_id accounts plan 4#usize po4 rt4
              match r5 with
              | core.result.Result.Ok created4 =>
                let (po5, lc4) := created4
                let (r6, rt6) ← pair_forest.create_initialize_lane_if_needed_v1 (logged inst) program_id accounts plan 5#usize po5 rt5
                match r6 with
                | core.result.Result.Ok created5 =>
                  let (po6, lc5) := created5
                  let (r7, rt7) ← pair_forest.create_initialize_lane_if_needed_v1 (logged inst) program_id accounts plan 6#usize po6 rt6
                  match r7 with
                  | core.result.Result.Ok created6 =>
                    let (po7, lc6) := created6
                    let (r8, rt8) ← pair_forest.create_initialize_lane_if_needed_v1 (logged inst) program_id accounts plan 7#usize po7 rt7
                    match r8 with
                    | core.result.Result.Ok created7 =>
                      let (po8, lc7) := created7
                      let p1 ← pair_forest.initialize_payer_owner_v1 ai4 po8
                      let (r9, rt9) ← processor.initialize_vault_account (logged inst) rt8 program_id
                        plan.expected_master ai1 ai2 ai3 ai4 p1 ai5 plan.vault_preparation
                      match r9 with
                      | core.result.Result.Ok _ =>
                        Result.ok (core.result.Result.Ok ({ created := Array.make 9#usize [mc, lc0, lc1, lc2, lc3, lc4, lc5, lc6, lc7] } : pair_forest.InitializeCreatedV1), rt9)
                      | core.result.Result.Err err => Result.ok (core.result.Result.Err err, rt9)
                    | core.result.Result.Err err => Result.ok (core.result.Result.Err err, rt8)
                  | core.result.Result.Err err => Result.ok (core.result.Result.Err err, rt7)
                | core.result.Result.Err err => Result.ok (core.result.Result.Err err, rt6)
              | core.result.Result.Err err => Result.ok (core.result.Result.Err err, rt5)
            | core.result.Result.Err err => Result.ok (core.result.Result.Err err, rt4)
          | core.result.Result.Err err => Result.ok (core.result.Result.Err err, rt3)
        | core.result.Result.Err err => Result.ok (core.result.Result.Err err, rt2)
      | core.result.Result.Err err => Result.ok (core.result.Result.Err err, rt1)) = .ok (answer, final)) :
    ForeignPoolLog pool final := by
  obtain ⟨⟨r1, rt1⟩, hL1, hk⟩ := bind_ok_inv _ _ _ hk
  have hF1 := foreign_create_initialize_lane_if_needed builders pool hPoolNeSys inst _ _ _ _ _ _ _ _ hL1 hF0
  cases r1 with
  | Err _ => have he := congrArg Prod.snd (Result.ok_injective hk); dsimp only at he; subst he; exact hF1
  | Ok v1 =>
    rcases v1 with ⟨po1, lc0⟩
    obtain ⟨⟨r2, rt2⟩, hL2, hk⟩ := bind_ok_inv _ _ _ hk
    have hF2 := foreign_create_initialize_lane_if_needed builders pool hPoolNeSys inst _ _ _ _ _ _ _ _ hL2 hF1
    cases r2 with
    | Err _ => have he := congrArg Prod.snd (Result.ok_injective hk); dsimp only at he; subst he; exact hF2
    | Ok v2 =>
      rcases v2 with ⟨po2, lc1⟩
      obtain ⟨⟨r3, rt3⟩, hL3, hk⟩ := bind_ok_inv _ _ _ hk
      have hF3 := foreign_create_initialize_lane_if_needed builders pool hPoolNeSys inst _ _ _ _ _ _ _ _ hL3 hF2
      cases r3 with
      | Err _ => have he := congrArg Prod.snd (Result.ok_injective hk); dsimp only at he; subst he; exact hF3
      | Ok v3 =>
        rcases v3 with ⟨po3, lc2⟩
        obtain ⟨⟨r4, rt4⟩, hL4, hk⟩ := bind_ok_inv _ _ _ hk
        have hF4 := foreign_create_initialize_lane_if_needed builders pool hPoolNeSys inst _ _ _ _ _ _ _ _ hL4 hF3
        cases r4 with
        | Err _ => have he := congrArg Prod.snd (Result.ok_injective hk); dsimp only at he; subst he; exact hF4
        | Ok v4 =>
          rcases v4 with ⟨po4, lc3⟩
          obtain ⟨⟨r5, rt5⟩, hL5, hk⟩ := bind_ok_inv _ _ _ hk
          have hF5 := foreign_create_initialize_lane_if_needed builders pool hPoolNeSys inst _ _ _ _ _ _ _ _ hL5 hF4
          cases r5 with
          | Err _ => have he := congrArg Prod.snd (Result.ok_injective hk); dsimp only at he; subst he; exact hF5
          | Ok v5 =>
            rcases v5 with ⟨po5, lc4⟩
            obtain ⟨⟨r6, rt6⟩, hL6, hk⟩ := bind_ok_inv _ _ _ hk
            have hF6 := foreign_create_initialize_lane_if_needed builders pool hPoolNeSys inst _ _ _ _ _ _ _ _ hL6 hF5
            cases r6 with
            | Err _ => have he := congrArg Prod.snd (Result.ok_injective hk); dsimp only at he; subst he; exact hF6
            | Ok v6 =>
              rcases v6 with ⟨po6, lc5⟩
              obtain ⟨⟨r7, rt7⟩, hL7, hk⟩ := bind_ok_inv _ _ _ hk
              have hF7 := foreign_create_initialize_lane_if_needed builders pool hPoolNeSys inst _ _ _ _ _ _ _ _ hL7 hF6
              cases r7 with
              | Err _ => have he := congrArg Prod.snd (Result.ok_injective hk); dsimp only at he; subst he; exact hF7
              | Ok v7 =>
                rcases v7 with ⟨po7, lc6⟩
                obtain ⟨⟨r8, rt8⟩, hL8, hk⟩ := bind_ok_inv _ _ _ hk
                have hF8 := foreign_create_initialize_lane_if_needed builders pool hPoolNeSys inst _ _ _ _ _ _ _ _ hL8 hF7
                cases r8 with
                | Err _ => have he := congrArg Prod.snd (Result.ok_injective hk); dsimp only at he; subst he; exact hF8
                | Ok v8 =>
                  rcases v8 with ⟨po8, lc7⟩
                  obtain ⟨p1, _, hk⟩ := bind_ok_inv _ _ _ hk
                  obtain ⟨⟨r9, rt9⟩, hV, hk⟩ := bind_ok_inv _ _ _ hk
                  have hF9 := foreign_initialize_vault_account builders pool token hPoolNeSys hPoolNeTok hTok inst _ _ _ _ _ _ _ _ _ _ _ _ hV hF8
                  cases r9 with
                  | Err _ => have he := congrArg Prod.snd (Result.ok_injective hk); dsimp only at he; subst he; exact hF9
                  | Ok _ => have he := congrArg Prod.snd (Result.ok_injective hk); dsimp only at he; subst he; exact hF9

theorem foreign_create_initialize_accounts {R : Type}
    (builders : SystemBuilders12) (pool token : solana_pubkey.Pubkey)
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
    (hPoolNeTok : pool ≠ token) (hTok : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (inst : processor.PoolCpiRuntimeV1 R)
    (program_id : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (plan : pair_forest.InitializePlanV1) (runtime : R × List (CallRecord R))
    (answer : core.result.Result pair_forest.InitializeCreatedV1 solana_program_error.ProgramError)
    (final : R × List (CallRecord R))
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
  | true =>
    simp only [↓reduceIte] at h
    obtain ⟨s, _, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨s1, _, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨seeds, _, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨p, _, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨⟨r, rt1⟩, hM, h⟩ := bind_ok_inv _ _ _ h
    have hF1 := foreign_create_or_allocate_pda_copy_owner_and_account builders pool hPoolNeSys inst _ _ _ _ _ _ _ _ _ _ hM hi
    obtain ⟨cf, _, h⟩ := bind_ok_inv _ _ _ h
    cases cf with
    | Continue val =>
      rcases val with ⟨po, mc⟩
      exact foreign_init_lanes_tail builders pool token hPoolNeSys hPoolNeTok hTok inst program_id accounts plan
        ai1 ai2 ai3 ai4 ai5 (some mc) (some po) rt1 final answer hF1 h
    | Break residual =>
      obtain ⟨r1, _, h⟩ := bind_ok_inv _ _ _ h
      have hEq := congrArg Prod.snd (Result.ok_injective h)
      dsimp only at hEq
      subst hEq
      exact hF1
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    exact foreign_init_lanes_tail builders pool token hPoolNeSys hPoolNeTok hTok inst program_id accounts plan
      ai1 ai2 ai3 ai4 ai5 none none runtime final answer hi h

private theorem foreign_native_init_lanes_tail {R : Type}
    (builders : SystemBuilders12) (pool : solana_pubkey.Pubkey)
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
    (inst : processor.PoolCpiRuntimeV1 R)
    (program_id : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (plan : pair_forest.InitializePlanV1) (rent : solana_rent.Rent)
    (ai1 ai2 ai3 : solana_account_info.AccountInfo)
    (mc : Option account_write.AccountCopyV1)
    (po0 : Option solana_pubkey.Pubkey) (rt0 final : R × List (CallRecord R))
    (answer : core.result.Result pair_forest.InitializeCreatedV1 solana_program_error.ProgramError)
    (hF0 : ForeignPoolLog pool rt0)
    (hk : (do
      let (r1, rt1) ← pair_forest.create_native_initialize_lane_if_needed_v1 (logged inst) program_id accounts plan 0#usize po0 rt0
      match r1 with
      | core.result.Result.Ok created =>
        let (po1, lc0) := created
        let (r2, rt2) ← pair_forest.create_native_initialize_lane_if_needed_v1 (logged inst) program_id accounts plan 1#usize po1 rt1
        match r2 with
        | core.result.Result.Ok created1 =>
          let (po2, lc1) := created1
          let (r3, rt3) ← pair_forest.create_native_initialize_lane_if_needed_v1 (logged inst) program_id accounts plan 2#usize po2 rt2
          match r3 with
          | core.result.Result.Ok created2 =>
            let (po3, lc2) := created2
            let (r4, rt4) ← pair_forest.create_native_initialize_lane_if_needed_v1 (logged inst) program_id accounts plan 3#usize po3 rt3
            match r4 with
            | core.result.Result.Ok created3 =>
              let (po4, lc3) := created3
              let (r5, rt5) ← pair_forest.create_native_initialize_lane_if_needed_v1 (logged inst) program_id accounts plan 4#usize po4 rt4
              match r5 with
              | core.result.Result.Ok created4 =>
                let (po5, lc4) := created4
                let (r6, rt6) ← pair_forest.create_native_initialize_lane_if_needed_v1 (logged inst) program_id accounts plan 5#usize po5 rt5
                match r6 with
                | core.result.Result.Ok created5 =>
                  let (po6, lc5) := created5
                  let (r7, rt7) ← pair_forest.create_native_initialize_lane_if_needed_v1 (logged inst) program_id accounts plan 6#usize po6 rt6
                  match r7 with
                  | core.result.Result.Ok created6 =>
                    let (po7, lc6) := created6
                    let (r8, rt8) ← pair_forest.create_native_initialize_lane_if_needed_v1 (logged inst) program_id accounts plan 7#usize po7 rt7
                    match r8 with
                    | core.result.Result.Ok created7 =>
                      let (po8, lc7) := created7
                      let p1 ← pair_forest.initialize_payer_owner_v1 ai2 po8
                      let (r9, rt9) ← processor.initialize_native_vault_account (logged inst) rt8 program_id
                        plan.expected_master ai1 ai2 p1 ai3 plan.vault_preparation rent
                      match r9 with
                      | core.result.Result.Ok _ =>
                        Result.ok (core.result.Result.Ok ({ created := Array.make 9#usize [mc, lc0, lc1, lc2, lc3, lc4, lc5, lc6, lc7] } : pair_forest.InitializeCreatedV1), rt9)
                      | core.result.Result.Err err => Result.ok (core.result.Result.Err err, rt9)
                    | core.result.Result.Err err => Result.ok (core.result.Result.Err err, rt8)
                  | core.result.Result.Err err => Result.ok (core.result.Result.Err err, rt7)
                | core.result.Result.Err err => Result.ok (core.result.Result.Err err, rt6)
              | core.result.Result.Err err => Result.ok (core.result.Result.Err err, rt5)
            | core.result.Result.Err err => Result.ok (core.result.Result.Err err, rt4)
          | core.result.Result.Err err => Result.ok (core.result.Result.Err err, rt3)
        | core.result.Result.Err err => Result.ok (core.result.Result.Err err, rt2)
      | core.result.Result.Err err => Result.ok (core.result.Result.Err err, rt1)) = .ok (answer, final)) :
    ForeignPoolLog pool final := by
  obtain ⟨⟨r1, rt1⟩, hL1, hk⟩ := bind_ok_inv _ _ _ hk
  have hF1 := foreign_create_native_initialize_lane_if_needed builders pool hPoolNeSys inst _ _ _ _ _ _ _ _ hL1 hF0
  cases r1 with
  | Err _ => have he := congrArg Prod.snd (Result.ok_injective hk); dsimp only at he; subst he; exact hF1
  | Ok v1 =>
    rcases v1 with ⟨po1, lc0⟩
    obtain ⟨⟨r2, rt2⟩, hL2, hk⟩ := bind_ok_inv _ _ _ hk
    have hF2 := foreign_create_native_initialize_lane_if_needed builders pool hPoolNeSys inst _ _ _ _ _ _ _ _ hL2 hF1
    cases r2 with
    | Err _ => have he := congrArg Prod.snd (Result.ok_injective hk); dsimp only at he; subst he; exact hF2
    | Ok v2 =>
      rcases v2 with ⟨po2, lc1⟩
      obtain ⟨⟨r3, rt3⟩, hL3, hk⟩ := bind_ok_inv _ _ _ hk
      have hF3 := foreign_create_native_initialize_lane_if_needed builders pool hPoolNeSys inst _ _ _ _ _ _ _ _ hL3 hF2
      cases r3 with
      | Err _ => have he := congrArg Prod.snd (Result.ok_injective hk); dsimp only at he; subst he; exact hF3
      | Ok v3 =>
        rcases v3 with ⟨po3, lc2⟩
        obtain ⟨⟨r4, rt4⟩, hL4, hk⟩ := bind_ok_inv _ _ _ hk
        have hF4 := foreign_create_native_initialize_lane_if_needed builders pool hPoolNeSys inst _ _ _ _ _ _ _ _ hL4 hF3
        cases r4 with
        | Err _ => have he := congrArg Prod.snd (Result.ok_injective hk); dsimp only at he; subst he; exact hF4
        | Ok v4 =>
          rcases v4 with ⟨po4, lc3⟩
          obtain ⟨⟨r5, rt5⟩, hL5, hk⟩ := bind_ok_inv _ _ _ hk
          have hF5 := foreign_create_native_initialize_lane_if_needed builders pool hPoolNeSys inst _ _ _ _ _ _ _ _ hL5 hF4
          cases r5 with
          | Err _ => have he := congrArg Prod.snd (Result.ok_injective hk); dsimp only at he; subst he; exact hF5
          | Ok v5 =>
            rcases v5 with ⟨po5, lc4⟩
            obtain ⟨⟨r6, rt6⟩, hL6, hk⟩ := bind_ok_inv _ _ _ hk
            have hF6 := foreign_create_native_initialize_lane_if_needed builders pool hPoolNeSys inst _ _ _ _ _ _ _ _ hL6 hF5
            cases r6 with
            | Err _ => have he := congrArg Prod.snd (Result.ok_injective hk); dsimp only at he; subst he; exact hF6
            | Ok v6 =>
              rcases v6 with ⟨po6, lc5⟩
              obtain ⟨⟨r7, rt7⟩, hL7, hk⟩ := bind_ok_inv _ _ _ hk
              have hF7 := foreign_create_native_initialize_lane_if_needed builders pool hPoolNeSys inst _ _ _ _ _ _ _ _ hL7 hF6
              cases r7 with
              | Err _ => have he := congrArg Prod.snd (Result.ok_injective hk); dsimp only at he; subst he; exact hF7
              | Ok v7 =>
                rcases v7 with ⟨po7, lc6⟩
                obtain ⟨⟨r8, rt8⟩, hL8, hk⟩ := bind_ok_inv _ _ _ hk
                have hF8 := foreign_create_native_initialize_lane_if_needed builders pool hPoolNeSys inst _ _ _ _ _ _ _ _ hL8 hF7
                cases r8 with
                | Err _ => have he := congrArg Prod.snd (Result.ok_injective hk); dsimp only at he; subst he; exact hF8
                | Ok v8 =>
                  rcases v8 with ⟨po8, lc7⟩
                  obtain ⟨p1, _, hk⟩ := bind_ok_inv _ _ _ hk
                  obtain ⟨⟨r9, rt9⟩, hV, hk⟩ := bind_ok_inv _ _ _ hk
                  have hF9 := foreign_initialize_native_vault_account builders pool hPoolNeSys inst _ _ _ _ _ _ _ _ _ _ _ hV hF8
                  cases r9 with
                  | Err _ => have he := congrArg Prod.snd (Result.ok_injective hk); dsimp only at he; subst he; exact hF9
                  | Ok _ => have he := congrArg Prod.snd (Result.ok_injective hk); dsimp only at he; subst he; exact hF9

theorem foreign_create_native_initialize_accounts {R : Type}
    (builders : SystemBuilders12) (pool : solana_pubkey.Pubkey)
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
    (inst : processor.PoolCpiRuntimeV1 R)
    (program_id : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (plan : pair_forest.InitializePlanV1) (rent : solana_rent.Rent)
    (runtime : R × List (CallRecord R))
    (answer : core.result.Result pair_forest.InitializeCreatedV1 solana_program_error.ProgramError)
    (final : R × List (CallRecord R))
    (h : pair_forest.create_native_initialize_accounts_v1 (logged inst) program_id accounts plan rent runtime = .ok (answer, final))
    (hi : ForeignPoolLog pool runtime) : ForeignPoolLog pool final := by
  unfold pair_forest.create_native_initialize_accounts_v1 at h
  obtain ⟨ai, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨ai1, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨ai2, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨ai3, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨b, _, h⟩ := bind_ok_inv _ _ _ h
  cases b with
  | true =>
    simp only [↓reduceIte] at h
    obtain ⟨p, _, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨nmb, _, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨s, _, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨s1, _, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨seeds, _, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨p1, _, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨⟨r, rt1⟩, hM, h⟩ := bind_ok_inv _ _ _ h
    have hF1 := foreign_create_or_allocate_pda_copy_owner_and_account builders pool hPoolNeSys inst _ _ _ _ _ _ _ _ _ _ hM hi
    obtain ⟨cf, _, h⟩ := bind_ok_inv _ _ _ h
    cases cf with
    | Continue val =>
      rcases val with ⟨po, mc⟩
      exact foreign_native_init_lanes_tail builders pool hPoolNeSys inst program_id accounts plan rent
        ai1 ai2 ai3 (some mc) (some po) rt1 final answer hF1 h
    | Break residual =>
      obtain ⟨r1, _, h⟩ := bind_ok_inv _ _ _ h
      have hEq := congrArg Prod.snd (Result.ok_injective h)
      dsimp only at hEq
      subst hEq
      exact hF1
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    exact foreign_native_init_lanes_tail builders pool hPoolNeSys inst program_id accounts plan rent
      ai1 ai2 ai3 none none runtime final answer hi h

private theorem initializeWrites_only_writes {R : Type}
    (accounts : Slice solana_account_info.AccountInfo)
    (created : pair_forest.InitializeCreatedV1) (master : Array U8 384#usize)
    (lanes : Slice (Array U8 768#usize)) (initial final : List (Entry R))
    (h : initializeWrites accounts created master lanes initial = .ok (.Ok (), final)) :
    ∀ e ∈ final, e ∈ initial ∨ ∃ a lo hi b ans, e = .WRITE a lo hi b ans := by
  unfold initializeWrites write emit at h
  trace_steps h
  all_goals
    have hwe := Result.ok_injective h
    cases hwe
    intro e heW
    simp only [List.append_assoc, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at heW
    rcases heW with hInit | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl hInit
    all_goals exact Or.inr ⟨_, _, _, _, _, rfl⟩

/-- Every CPI in a successful `initializeTrace` (SPL or native) targets a program `≠ pool`. -/
theorem initialize_cpis_foreign {R : Type} (builders : SystemBuilders12)
    (pool token : solana_pubkey.Pubkey)
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
    (hPoolNeTok : pool ≠ token) (hTok : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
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
    obtain ⟨calls, hCreate, hLogEq⟩ := collect_inv _ Entry.pool [] _ _ _ (by assumption)
    simp only [List.nil_append] at hLogEq
    have hF : ForeignPoolLog pool (s, calls) := by
      first
      | exact foreign_create_initialize_accounts builders pool token hPoolNeSys hPoolNeTok hTok inst _ _ _ _ _ _ hCreate (fun _ hm => nomatch hm)
      | exact foreign_create_native_initialize_accounts builders pool hPoolNeSys inst _ _ _ _ _ _ _ hCreate (fun _ hm => nomatch hm)
    have hOnly := initializeWrites_only_writes _ _ _ _ _ _ (by assumption)
    constructor
    · intro c hc
      rcases hOnly (.pool c) hc with hOld | ⟨_, _, _, _, _, hbad⟩
      · rw [hLogEq] at hOld
        obtain ⟨call, hcm, heq⟩ := List.mem_map.mp hOld
        injection heq with hEq; subst hEq; exact hF call hcm
      · cases hbad
    · intro c hc
      rcases hOnly (.verifier c) hc with hOld | ⟨_, _, _, _, _, hbad⟩
      · rw [hLogEq] at hOld
        obtain ⟨_, _, heq⟩ := List.mem_map.mp hOld; cases heq
      · cases hbad

/-- Every CPI in a successful `checkpointTrace` targets a program `≠ pool`. -/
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
        injection heq with hEq; subst hEq; exact hCallsF call hcm
      · exact nomatch h1
      · exact nomatch h2
    · intro c hc
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with hOld | h1 | h2
      · rcases List.mem_map.mp hOld with ⟨_, _, heq⟩; exact nomatch heq
      · exact nomatch h1
      · exact nomatch h2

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

private theorem deposit_identity_program_id (program pool token : solana_pubkey.Pubkey)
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

private theorem native_deposit_identity_system_built (program pool : solana_pubkey.Pubkey)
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

private def DepositPlanForeign (pool : solana_pubkey.Pubkey) : pair_forest.DepositTransferPlanV1 → Prop
  | .Spl sp => sp.instruction.program_id ≠ pool
  | .Native np => np.instruction.program_id ≠ pool

private theorem deposit_plan_foreign (builders : SystemBuilders12)
    (pool token : solana_pubkey.Pubkey)
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
    (hPoolNeTok : pool ≠ token) (hTok : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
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
      rw [hId]; exact Ne.symm hPoolNeTok
  · simp only [ite_true] at h
    trace_steps h
    all_goals
      have he := core.result.Result.Ok.inj (Result.ok_injective h)
      cases he
      dsimp only [DepositPlanForeign]
      exact system_built_ne_pool builders pool hPoolNeSys _
        (native_deposit_identity_system_built pool _ inputs.master.identity _ inputs.amount rent _ (by assumption))

private theorem adjust_deposit_plan_foreign (pool : solana_pubkey.Pubkey)
    (p p' : pair_forest.DepositTransferPlanV1) (extra : Option U64)
    (h : pair_forest.adjust_deposit_transfer_plan_v1 p extra = .ok (.Ok p'))
    (hp : DepositPlanForeign pool p) : DepositPlanForeign pool p' := by
  cases p <;> unfold pair_forest.adjust_deposit_transfer_plan_v1 at h
  · have he := core.result.Result.Ok.inj (Result.ok_injective h); subst he; exact hp
  · cases extra with
    | none => have he := core.result.Result.Ok.inj (Result.ok_injective h); subst he; exact hp
    | some e =>
      accepted_steps h
      all_goals
        have he := core.result.Result.Ok.inj (Result.ok_injective h); cases he; exact hp

private theorem foreign_settle_deposit_transfer {R : Type} (pool : solana_pubkey.Pubkey)
    (inst : processor.PoolCpiRuntimeV1 R)
    (program_id : solana_pubkey.Pubkey) (runtime : R × List (CallRecord R))
    (accounts : Slice solana_account_info.AccountInfo) (token_start : Usize)
    (p : pair_forest.DepositTransferPlanV1)
    (answer : core.result.Result Unit solana_program_error.ProgramError)
    (final : R × List (CallRecord R))
    (h : pair_forest.settle_deposit_transfer_v1 (logged inst) program_id runtime accounts token_start p = .ok (answer, final))
    (hi : ForeignPoolLog pool runtime) (hp : DepositPlanForeign pool p) :
    ForeignPoolLog pool final := by
  cases p with
  | Spl sp =>
    unfold pair_forest.settle_deposit_transfer_v1 at h
    trace_steps h
    all_goals
      try (have he := congrArg Prod.snd (Result.ok_injective h); cases he)
      first | exact hi | exact invoke_copy_two_foreign pool inst _ _ _ _ _ _ _ (by assumption) hi hp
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

/-- Every CPI in a successful `depositTrace` (SPL or native) targets a program `≠ pool`. -/
theorem deposit_cpis_foreign {R : Type} (builders : SystemBuilders12)
    (pool token : solana_pubkey.Pubkey)
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
    (hPoolNeTok : pool ≠ token) (hTok : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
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

/-! ## 6. Exact `AspisX2` Poseidon2 Compression & Empty-Root Bridge (100% Symbolic) -/

/-- Exact Pool Poseidon2 compression function (`aspis_statement.pool_v1.format.pool_v1_tree_parent`)
totalized to `Digest12 → Digest12 → Digest12`. On all canonical inputs it equals `pool_v1_tree_parent`
verbatim (`poolCompress_spec`). -/
def poolCompress (left right : Digest12) : Digest12 :=
  if h : ∃ out, aspis_statement.pool_v1.format.pool_v1_tree_parent left right = .ok out then
    Classical.choose h
  else
    zeroDigest

theorem poolCompress_spec (left right : Digest12)
    (hl : CanonicalWords11 left) (hr : CanonicalWords11 right) :
    aspis_statement.pool_v1.format.pool_v1_tree_parent left right = .ok (poolCompress left right) ∧
    CanonicalWords11 (poolCompress left right) := by
  obtain ⟨out, hEq, hCanon⟩ := tree_parent_success left right hl hr
  have hEx : ∃ o, aspis_statement.pool_v1.format.pool_v1_tree_parent left right = .ok o := ⟨out, hEq⟩
  have hDef : poolCompress left right = Classical.choose hEx := dif_pos hEx
  have hCh := Classical.choose_spec hEx
  have hSame : Classical.choose hEx = out := Result.ok_injective (hCh.symm.trans hEq)
  rw [hDef, hSame]
  exact ⟨hEq, hCanon⟩

theorem poolCompress_eq_of_ok {left right out : Digest12}
    (h : aspis_statement.pool_v1.format.pool_v1_tree_parent left right = .ok out) :
    poolCompress left right = out := by
  have hEx : ∃ o, aspis_statement.pool_v1.format.pool_v1_tree_parent left right = .ok o := ⟨out, h⟩
  rw [poolCompress, dif_pos hEx]
  exact Result.ok_injective ((Classical.choose_spec hEx).symm.trans h)

/-- Exact Pool empty pair leaf (`POOL_V1_PAIR_EMPTY_ROOTS[0] = chain3 1 = H(chain3 0, chain3 0)`). -/
def poolEmptyLeaf : Digest12 := chain3 1

/-- 100% symbolic bridge to `AspisPoolHashChainCertified3.checked_chain_nat3`:
for every `k ≤ 20`, `emptyNode poolCompress poolEmptyLeaf k = chain3 (k + 1)`. -/
theorem emptyNode_pool_eq_chain3 (k : Nat) (hk : k ≤ 20) :
    emptyNode poolCompress poolEmptyLeaf k = chain3 (k + 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold emptyNode
    rw [ih (by omega)]
    exact poolCompress_eq_of_ok (checked_chain_nat3 (k + 1) (by omega))

/-- 100% symbolic bridge to `AspisPoolHashChainCertified3.fixed_table_constructed3`:
for every `k ≤ 20`, `emptyNode poolCompress poolEmptyLeaf k` equals the `k`-th entry of the
Pool's frozen `POOL_V1_PAIR_EMPTY_ROOTS` table (`constructedEmpty3 chain3`)! -/
theorem emptyNode_pool_eq_emptyAt3 :
    ∃ empty : EmptyRoots12,
      empty_roots.POOL_V1_PAIR_EMPTY_ROOTS = .ok empty ∧
      CanonicalNodes12 empty ∧
      ∀ k ≤ 20, emptyNode poolCompress poolEmptyLeaf k = emptyAt3 empty k := by
  refine ⟨constructedEmpty3 chain3, pair_table_image3, constructed_empty_canonical3 chain3 chain_canonical3, ?_⟩
  intro k hk
  rw [emptyNode_pool_eq_chain3 k hk, constructed_empty_at3 chain3 k (by omega)]

/-- 100% symbolic bridge from `pair_forest.pool_v1_pair_forest_global_root_v1` to
`MerkleForest.forestSuperRoot poolCompress`: for any 8 canonical lane roots `r : Fin 8 → Digest12`,
`pool_v1_pair_forest_global_root_v1` returns `.ok (forestSuperRoot poolCompress r)` and is canonical. -/
theorem pool_global_root_eq_forestSuperRoot
    (r : Fin 8 → Digest12)
    (hCanon : ∀ i : Fin 8, CanonicalWords11 (r i)) :
    let arr : Array Digest12 8#usize := Array.make 8#usize
      [r ⟨0, by decide⟩, r ⟨1, by decide⟩, r ⟨2, by decide⟩, r ⟨3, by decide⟩,
       r ⟨4, by decide⟩, r ⟨5, by decide⟩, r ⟨6, by decide⟩, r ⟨7, by decide⟩]
    pair_forest.pool_v1_pair_forest_global_root_v1 arr =
      .ok (forestSuperRoot poolCompress r) ∧
    CanonicalWords11 (forestSuperRoot poolCompress r) := by
  intro arr
  obtain ⟨h01, hc01⟩ := poolCompress_spec (r ⟨0, by decide⟩) (r ⟨1, by decide⟩) (hCanon _) (hCanon _)
  obtain ⟨h23, hc23⟩ := poolCompress_spec (r ⟨2, by decide⟩) (r ⟨3, by decide⟩) (hCanon _) (hCanon _)
  obtain ⟨h45, hc45⟩ := poolCompress_spec (r ⟨4, by decide⟩) (r ⟨5, by decide⟩) (hCanon _) (hCanon _)
  obtain ⟨h67, hc67⟩ := poolCompress_spec (r ⟨6, by decide⟩) (r ⟨7, by decide⟩) (hCanon _) (hCanon _)
  obtain ⟨h0123, hc0123⟩ := poolCompress_spec _ _ hc01 hc23
  obtain ⟨h4567, hc4567⟩ := poolCompress_spec _ _ hc45 hc67
  obtain ⟨hTop, hcTop⟩ := poolCompress_spec _ _ hc0123 hc4567
  refine ⟨?_, hcTop⟩
  unfold pair_forest.pool_v1_pair_forest_global_root_v1 forestSuperRoot
  have i0 : Array.index_usize arr 0#usize = .ok (r ⟨0, by decide⟩) := by
    simp [arr, Array.index_usize, Array.make_val]
  have i1 : Array.index_usize arr 1#usize = .ok (r ⟨1, by decide⟩) := by
    simp [arr, Array.index_usize, Array.make_val]
  have i2 : Array.index_usize arr 2#usize = .ok (r ⟨2, by decide⟩) := by
    simp [arr, Array.index_usize, Array.make_val]
  have i3 : Array.index_usize arr 3#usize = .ok (r ⟨3, by decide⟩) := by
    simp [arr, Array.index_usize, Array.make_val]
  have i4 : Array.index_usize arr 4#usize = .ok (r ⟨4, by decide⟩) := by
    simp [arr, Array.index_usize, Array.make_val]
  have i5 : Array.index_usize arr 5#usize = .ok (r ⟨5, by decide⟩) := by
    simp [arr, Array.index_usize, Array.make_val]
  have i6 : Array.index_usize arr 6#usize = .ok (r ⟨6, by decide⟩) := by
    simp [arr, Array.index_usize, Array.make_val]
  have i7 : Array.index_usize arr 7#usize = .ok (r ⟨7, by decide⟩) := by
    simp [arr, Array.index_usize, Array.make_val]
  rw [i0, bind_ok, i1, bind_ok, h01, bind_ok,
      i2, bind_ok, i3, bind_ok, h23, bind_ok,
      i4, bind_ok, i5, bind_ok, h45, bind_ok,
      i6, bind_ok, i7, bind_ok, h67, bind_ok]
  simp only [Array.index_usize, Array.getElem?_Usize_eq, Array.make_val, UScalar.ofNatCore_val_eq,
    List.getElem?_cons_zero, List.getElem?_cons_succ, bind_ok, h0123, h4567, hTop]

#print axioms nested_pool_call_aborts
#print axioms nonPool_root_pool_nonzero_iff
#print axioms decode_checkpoint_len_192
#print axioms decode_checkpoint_nonzero
#print axioms decode_master_len_384
#print axioms decode_master_nonzero
#print axioms decode_lane_len_768
#print axioms decode_lane_nonzero
#print axioms decode_lane_inv_len_768
#print axioms decode_lane_inv_nonzero
#print axioms page_bytes_are_zero_all_zero
#print axioms fold_preserves_unwritten_pool_key
#print axioms emptyNode_pool_eq_emptyAt3
#print axioms pool_global_root_eq_forestSuperRoot

end AspisE2E.ForestBase
end
