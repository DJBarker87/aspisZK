import PoolDoubleSpendSeq58V3
import DoubleSpendInductionMulti
import PoolInvocationEnv7

/-!
Fourth–Ninth pass (`gm-dsinv4`–`gm-dsinv9`) on the double-spend sequence
induction for the Pool program as translated (`AspisX2`).

TARGET LINE: release on main 61abe449c8f
(selection build/proofs/selection/SELECTION-RELEASE-20261208.tsv, 9,881 modules,
one environment); the Pool program's translation AspisX2 as selected there;
custody lane ("fund-v3"); adopted rows on main + `CandidateRuntimePoolOwnerWrite`
(adopted 8 Dec 2026) + `RuntimePoolNestedOutcome15` (adopted 9 Dec 2026) +
`RuntimePoolNestedOutcome15At7` (adopted 9 Dec 2026) + `RuntimeFaithfulPool33`
(adopted 9 Dec 2026 with conditions discharged in Pass 8).

Ninth pass (`gm-dsinv9`) changes:
- Removes the single-master scope (`hMaster` in `PoolRootEntrypoint7`) by
  introducing multi-master `PoolRootEntrypoint8`, `RootClassDS8`, and `TxClassDS8`
  (no `master` parameter and no `hMaster` hypothesis; zero new premises).
- Re-proves BOTH headlines (`pool_sequence_no_double_spend` and
  `same_tx_double_spend_aborts`) over sequences touching ANY number of masters
  by projection onto each master `m : solana_pubkey.Pubkey`:
  - roots whose `accounts[0].key = m` satisfy the single-master `PoolRootEntrypoint7`
    premises for `master = m` (`PoolRootEntrypoint8.toSingleMaster`);
  - roots belonging to any other master `m' ≠ m` (and all non-Pool roots) emit
    `rootNullifierForMaster pool m r = none` and preserve `OccupiedMarker pool`
    at every key `k` unconditionally with zero new premises
    (`pool_root_entrypoint8_preserves_occupied_marker`).
- Preserves single-master specializations (`pool_sequence_no_double_spend_single_master`,
  `same_tx_double_spend_aborts_single_master`) as corollaries of the multi-master
  headlines. (No per-master address frame lemma is used or needed: the
  projection rests on `pool_root_entrypoint8_preserves_occupied_marker`. Address
  disjointness across masters and the cross-master asset/note binding analysis,
  both supplementary, are in `PoolMultiMasterFrame9.lean`.)

Remaining open premises of the two headlines (explicit, never called adopted):
- Top-level entrypoint outcome agreement `hProc : processAt7 env pool infos ix.data.slice = .ok (.Ok ())`
  inside `PoolRootEntrypoint8`,
- `PoolVerifierCodecBridge` (`hCodecBridge`, `pool_sequence_no_double_spend` only;
  proved on `archive wip/e2e`, not merged into `main 61abe449c8f`).
-/

set_option autoImplicit false
noncomputable section

namespace AspisSequenceInvariants.PoolSeq4

open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool AspisRefine.Payment
open AspisRefine.State AspisRefine.State.RawMarker8 AspisRefine.State.MarkerFold33
open AspisRefine.State.Log5 AspisRefine.State.Runtime6 AspisRefine.State.Fold8
open AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30 AspisRefine.Pool.Faithful31
open AspisRefine.Pool.Combined32 AspisRefine.Pool.Faithful32
open AspisRefine.Pool.InvocationEnv7
open AspisRefine.Pool.VaultConfig.Handlers12 AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.Pool.VaultCons.Hybrid15
open AspisRefine.BorrowFix4 AspisRefine.BorrowFix6Corrected
open AspisRefine.BorrowFix43 AspisRefine.BorrowFix44
open AspisSequenceInvariants.PoolSeq58
open AspisSequenceInvariants.PoolSeq58V2
open AspisSequenceInvariants.PoolPreserve58
open AspisSequenceInvariants.PoolSeq58V3
open AspisSequenceInvariants.CarriedBorrow
open AspisSequenceInvariants.NativeBounds32
open AspisSequenceInvariants.DispatchInit6
open AspisSequenceInvariants.Multi

attribute [local instance] Classical.propDecidable

local notation "solana" =>
  processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-! ## 1. Multi-Root Nullifier Extraction (F1 / Goal (a)) -/

/-- Nullifier extracted from a single root execution node: returns `some n` iff
the root is a Pool call (`ix.program_id = pool`) whose `load_terminal_inputs_v1`
succeeds and yields request nullifier `n` (covering both `PrivateTransfer` and
`Withdrawal`, with and without fee). -/
def rootNullifier (pool : solana_pubkey.Pubkey) : Execution21 → Option NullifierWords
  | .call ix infos _ _ _ _ _ =>
    if ix.program_id = pool then
      if h : ∃ (inputs : pair_forest.TerminalInputsV1) (n : NullifierWords),
          pair_forest.load_terminal_inputs_v1 pool infos ix.data.slice = .ok (.Ok inputs) ∧
          aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier
            inputs.request.public = .ok n then
        some (Classical.choose (Classical.choose_spec h))
      else none
    else none
  | _ => none

/-- All nullifiers extracted from root Pool calls in `t.1.instructions`
(any position, any number of roots), in execution order. -/
def txNullifiers (pool : solana_pubkey.Pubkey) (t : ObservedTransaction13) :
    List NullifierWords :=
  rootsNullifiers (rootNullifier pool) t.1.instructions

/-- Concatenation of `txNullifiers pool t` over all committed transactions in `ts`. -/
def committedNullifiers (pool : solana_pubkey.Pubkey) (ts : List ObservedTransaction13) :
    List NullifierWords :=
  committedNullifiersMulti (fun t : ObservedTransaction13 => t.1.committed)
    (fun t : ObservedTransaction13 => t.1.instructions) (rootNullifier pool) ts

theorem rootNullifier_of_call
    {pool : solana_pubkey.Pubkey}
    {ix : solana_instruction.Instruction} {infos : Slice solana_account_info.AccountInfo}
    {sg : List solana_pubkey.Pubkey} {b a : PhysicalAccountState} {s : Bool} {body : Execution21}
    {inputs : pair_forest.TerminalInputsV1} {n : NullifierWords}
    (hProg : ix.program_id = pool)
    (hLoad : pair_forest.load_terminal_inputs_v1 pool infos ix.data.slice = .ok (.Ok inputs))
    (hNull : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier
      inputs.request.public = .ok n) :
    rootNullifier pool (.call ix infos sg b a s body) = some n := by
  unfold rootNullifier
  have hex : ∃ (inputs' : pair_forest.TerminalInputsV1) (n' : NullifierWords),
      pair_forest.load_terminal_inputs_v1 pool infos ix.data.slice = .ok (.Ok inputs') ∧
      aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier
        inputs'.request.public = .ok n' := ⟨inputs, n, hLoad, hNull⟩
  simp only [hProg, ↓reduceIte, hex, ↓reduceDIte]
  have hSpec := Classical.choose_spec (Classical.choose_spec hex)
  have hInEq : Classical.choose hex = inputs :=
    core.result.Result.Ok.inj (Result.ok_injective (hSpec.1.symm.trans hLoad))
  have hN1 : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier
      inputs.request.public = .ok (Classical.choose (Classical.choose_spec hex)) :=
    hInEq ▸ hSpec.2
  exact congrArg some (Result.ok_injective (hN1.symm.trans hNull))

theorem nonPool_rootNullifier_none
    {pool : solana_pubkey.Pubkey}
    {ix : solana_instruction.Instruction} {infos : Slice solana_account_info.AccountInfo}
    {sg : List solana_pubkey.Pubkey} {b a : PhysicalAccountState} {s : Bool} {body : Execution21}
    (hNe : ix.program_id ≠ pool) :
    rootNullifier pool (.call ix infos sg b a s body) = none := by
  unfold rootNullifier
  simp [hNe]

/-! ### Per-Master Nullifier Extraction & Projection Algebra (`gm-dsinv9`) -/

/-- A successful `load_terminal_inputs_v1` always indexes `accounts[0]` (the master account). -/
theorem load_terminal_has_master_account
    (pool : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (inputs : pair_forest.TerminalInputsV1)
    (h : pair_forest.load_terminal_inputs_v1 pool accounts data = .ok (.Ok inputs)) :
    ∃ mAcc, Slice.index_usize accounts 0#usize = .ok mAcc := by
  unfold pair_forest.load_terminal_inputs_v1 at h
  obtain ⟨r, _, h⟩ := bind_ok_inv _ _ _ h
  cases r with
  | Err _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at h
    obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
    cases Result.ok_injective h
  | Ok p =>
    rcases p with ⟨reqBytes, hints⟩
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    obtain ⟨r1, _, h⟩ := bind_ok_inv _ _ _ h
    cases r1 with
    | Err _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
      unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at h
      obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
      cases Result.ok_injective h
    | Ok req =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
      obtain ⟨b0, _, h⟩ := bind_ok_inv _ _ _ h
      cases b0 with
      | true => simp only [↓reduceIte, Result.ok.injEq, reduceCtorEq] at h
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨a0, ha0, _⟩ := bind_ok_inv _ _ _ h
        exact ⟨a0, ha0⟩

/-- `(master, nullifier)` extracted from a single root execution node: returns
`some (mAcc.key, n)` iff the root is a Pool call (`ix.program_id = pool`),
`accounts[0]` is `mAcc`, and `load_terminal_inputs_v1` succeeds with request
nullifier `n` (covering all 4 terminal variants across any master). -/
def rootMasterNullifier (pool : solana_pubkey.Pubkey) :
    Execution21 → Option (solana_pubkey.Pubkey × NullifierWords)
  | .call ix infos _ _ _ _ _ =>
    if ix.program_id = pool then
      if h : ∃ (mAcc : solana_account_info.AccountInfo) (inputs : pair_forest.TerminalInputsV1)
          (n : NullifierWords),
          Slice.index_usize infos 0#usize = .ok mAcc ∧
          pair_forest.load_terminal_inputs_v1 pool infos ix.data.slice = .ok (.Ok inputs) ∧
          aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier
            inputs.request.public = .ok n then
        some ((Classical.choose h).key,
          Classical.choose (Classical.choose_spec (Classical.choose_spec h)))
      else none
    else none
  | _ => none

/-- Nullifier extracted from a single root execution node projected to master `m`:
returns `some n` iff `rootMasterNullifier pool e = some (m, n)`, and `none` for
every root belonging to another master `m' ≠ m`, every non-terminal Pool root,
and every non-Pool root. -/
def rootNullifierForMaster (pool master : solana_pubkey.Pubkey) (e : Execution21) :
    Option NullifierWords :=
  match rootMasterNullifier pool e with
  | some (m, n) => if m = master then some n else none
  | none => none

/-- All `(master, nullifier)` pairs extracted from root Pool calls in
`t.1.instructions`, in execution order. -/
def txMasterNullifiers (pool : solana_pubkey.Pubkey) (t : ObservedTransaction13) :
    List (solana_pubkey.Pubkey × NullifierWords) :=
  rootsNullifiers (rootMasterNullifier pool) t.1.instructions

/-- Concatenation of `txMasterNullifiers pool t` over all committed transactions in `ts`. -/
def committedMasterNullifiers (pool : solana_pubkey.Pubkey) (ts : List ObservedTransaction13) :
    List (solana_pubkey.Pubkey × NullifierWords) :=
  committedNullifiersMulti (fun t : ObservedTransaction13 => t.1.committed)
    (fun t : ObservedTransaction13 => t.1.instructions) (rootMasterNullifier pool) ts

/-- All nullifiers extracted from root Pool calls in `t.1.instructions` belonging
to master `master` (`accounts[0].key = master`), in execution order. -/
def txNullifiersForMaster (pool master : solana_pubkey.Pubkey) (t : ObservedTransaction13) :
    List NullifierWords :=
  rootsNullifiers (rootNullifierForMaster pool master) t.1.instructions

/-- Concatenation of `txNullifiersForMaster pool master t` over all committed
transactions in `ts` (the sequence projected onto master `master`). -/
def committedNullifiersForMaster (pool master : solana_pubkey.Pubkey)
    (ts : List ObservedTransaction13) : List NullifierWords :=
  committedNullifiersMulti (fun t : ObservedTransaction13 => t.1.committed)
    (fun t : ObservedTransaction13 => t.1.instructions) (rootNullifierForMaster pool master) ts

theorem rootMasterNullifier_of_call
    {pool : solana_pubkey.Pubkey}
    {ix : solana_instruction.Instruction} {infos : Slice solana_account_info.AccountInfo}
    {sg : List solana_pubkey.Pubkey} {b a : PhysicalAccountState} {s : Bool} {body : Execution21}
    {mAcc : solana_account_info.AccountInfo} {inputs : pair_forest.TerminalInputsV1}
    {n : NullifierWords}
    (hProg : ix.program_id = pool)
    (hIdx0 : Slice.index_usize infos 0#usize = .ok mAcc)
    (hLoad : pair_forest.load_terminal_inputs_v1 pool infos ix.data.slice = .ok (.Ok inputs))
    (hNull : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier
      inputs.request.public = .ok n) :
    rootMasterNullifier pool (.call ix infos sg b a s body) = some (mAcc.key, n) := by
  unfold rootMasterNullifier
  have hex : ∃ (mAcc' : solana_account_info.AccountInfo) (inputs' : pair_forest.TerminalInputsV1)
      (n' : NullifierWords),
      Slice.index_usize infos 0#usize = .ok mAcc' ∧
      pair_forest.load_terminal_inputs_v1 pool infos ix.data.slice = .ok (.Ok inputs') ∧
      aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier
        inputs'.request.public = .ok n' := ⟨mAcc, inputs, n, hIdx0, hLoad, hNull⟩
  simp only [hProg, ↓reduceIte, hex, ↓reduceDIte]
  have hSpec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex))
  have hMAccEq : Classical.choose hex = mAcc :=
    Result.ok_injective (hSpec.1.symm.trans hIdx0)
  have hInEq : Classical.choose (Classical.choose_spec hex) = inputs :=
    core.result.Result.Ok.inj (Result.ok_injective (hSpec.2.1.symm.trans hLoad))
  have hN1 : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier
      inputs.request.public =
      .ok (Classical.choose (Classical.choose_spec (Classical.choose_spec hex))) :=
    hInEq ▸ hSpec.2.2
  have hNEq : Classical.choose (Classical.choose_spec (Classical.choose_spec hex)) = n :=
    Result.ok_injective (hN1.symm.trans hNull)
  exact congrArg some (Prod.ext (congrArg solana_account_info.AccountInfo.key hMAccEq) hNEq)

theorem rootNullifierForMaster_eq_some_iff
    {pool master : solana_pubkey.Pubkey} {e : Execution21} {n : NullifierWords} :
    rootNullifierForMaster pool master e = some n ↔
      rootMasterNullifier pool e = some (master, n) := by
  unfold rootNullifierForMaster
  cases h : rootMasterNullifier pool e with
  | none => simp
  | some p =>
    rcases p with ⟨m, n'⟩
    by_cases hm : m = master
    · subst hm; simp
    · simp [hm]

theorem rootNullifierForMaster_of_call
    {pool master : solana_pubkey.Pubkey}
    {ix : solana_instruction.Instruction} {infos : Slice solana_account_info.AccountInfo}
    {sg : List solana_pubkey.Pubkey} {b a : PhysicalAccountState} {s : Bool} {body : Execution21}
    {mAcc : solana_account_info.AccountInfo} {inputs : pair_forest.TerminalInputsV1}
    {n : NullifierWords}
    (hProg : ix.program_id = pool)
    (hIdx0 : Slice.index_usize infos 0#usize = .ok mAcc)
    (hMaster : mAcc.key = master)
    (hLoad : pair_forest.load_terminal_inputs_v1 pool infos ix.data.slice = .ok (.Ok inputs))
    (hNull : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier
      inputs.request.public = .ok n) :
    rootNullifierForMaster pool master (.call ix infos sg b a s body) = some n := by
  rw [rootNullifierForMaster_eq_some_iff, ← hMaster]
  exact rootMasterNullifier_of_call hProg hIdx0 hLoad hNull

theorem rootNullifierForMaster_none_of_other_master
    {pool master : solana_pubkey.Pubkey}
    {ix : solana_instruction.Instruction} {infos : Slice solana_account_info.AccountInfo}
    {sg : List solana_pubkey.Pubkey} {b a : PhysicalAccountState} {s : Bool} {body : Execution21}
    {mAcc : solana_account_info.AccountInfo}
    (hIdx0 : Slice.index_usize infos 0#usize = .ok mAcc)
    (hNe : mAcc.key ≠ master) :
    rootNullifierForMaster pool master (.call ix infos sg b a s body) = none := by
  cases h : rootNullifierForMaster pool master (.call ix infos sg b a s body) with
  | none => rfl
  | some n =>
    exfalso
    have hM := rootNullifierForMaster_eq_some_iff.mp h
    unfold rootMasterNullifier at hM
    by_cases hProg : ix.program_id = pool
    · simp only [hProg, ↓reduceIte] at hM
      by_cases hex : ∃ (mAcc' : solana_account_info.AccountInfo)
          (inputs' : pair_forest.TerminalInputsV1) (n' : NullifierWords),
          Slice.index_usize infos 0#usize = .ok mAcc' ∧
          pair_forest.load_terminal_inputs_v1 pool infos ix.data.slice = .ok (.Ok inputs') ∧
          aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier
            inputs'.request.public = .ok n'
      · simp only [hex, ↓reduceDIte] at hM
        have hPair := Option.some.inj hM
        have hSpec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex))
        have hEq : Classical.choose hex = mAcc :=
          Result.ok_injective (hSpec.1.symm.trans hIdx0)
        have hKey : mAcc.key = master := by
          rw [← hEq]
          exact congrArg Prod.fst hPair
        exact hNe hKey
      · simp only [hex, ↓reduceDIte] at hM; cases hM
    · simp only [hProg, ↓reduceIte] at hM; cases hM

theorem nonPool_rootNullifierForMaster_none
    {pool master : solana_pubkey.Pubkey}
    {ix : solana_instruction.Instruction} {infos : Slice solana_account_info.AccountInfo}
    {sg : List solana_pubkey.Pubkey} {b a : PhysicalAccountState} {s : Bool} {body : Execution21}
    (hNe : ix.program_id ≠ pool) :
    rootNullifierForMaster pool master (.call ix infos sg b a s body) = none := by
  unfold rootNullifierForMaster rootMasterNullifier
  simp [hNe]

/-- Extracting `rootNullifierForMaster pool master (.call ...) = some n` recovers
`accounts[0] = mAcc` with `mAcc.key = master`, `rootNullifier = some n`, and
the exact `load_terminal_inputs_v1` witness. -/
theorem rootNullifierForMaster_some_inv
    {pool master : solana_pubkey.Pubkey}
    {ix : solana_instruction.Instruction} {infos : Slice solana_account_info.AccountInfo}
    {sg : List solana_pubkey.Pubkey} {b a : PhysicalAccountState} {s : Bool} {body : Execution21}
    {n : NullifierWords}
    (h : rootNullifierForMaster pool master (.call ix infos sg b a s body) = some n) :
    ix.program_id = pool ∧
    (∃ mAcc inputs,
      Slice.index_usize infos 0#usize = .ok mAcc ∧
      mAcc.key = master ∧
      pair_forest.load_terminal_inputs_v1 pool infos ix.data.slice = .ok (.Ok inputs) ∧
      aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier
        inputs.request.public = .ok n) ∧
    rootNullifier pool (.call ix infos sg b a s body) = some n := by
  have hM := rootNullifierForMaster_eq_some_iff.mp h
  unfold rootMasterNullifier at hM
  by_cases hProg : ix.program_id = pool
  · simp only [hProg, ↓reduceIte] at hM
    by_cases hex : ∃ (mAcc' : solana_account_info.AccountInfo)
        (inputs' : pair_forest.TerminalInputsV1) (n' : NullifierWords),
        Slice.index_usize infos 0#usize = .ok mAcc' ∧
        pair_forest.load_terminal_inputs_v1 pool infos ix.data.slice = .ok (.Ok inputs') ∧
        aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier
          inputs'.request.public = .ok n'
    · simp only [hex, ↓reduceDIte] at hM
      have hPair := Option.some.inj hM
      have hSpec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex))
      have hKey : (Classical.choose hex).key = master := congrArg Prod.fst hPair
      have hN : Classical.choose (Classical.choose_spec (Classical.choose_spec hex)) = n :=
        congrArg Prod.snd hPair
      rw [hN] at hSpec
      refine ⟨hProg, ⟨Classical.choose hex, Classical.choose (Classical.choose_spec hex),
        hSpec.1, hKey, hSpec.2.1, hSpec.2.2⟩,
        rootNullifier_of_call hProg hSpec.2.1 hSpec.2.2⟩
    · simp only [hex, ↓reduceDIte] at hM; cases hM
  · simp only [hProg, ↓reduceIte] at hM; cases hM

/-- On any root whose `load_terminal_inputs_v1` pins `accounts[0].key = master`,
`rootNullifierForMaster pool master e = rootNullifier pool e`. -/
theorem rootNullifierForMaster_eq_rootNullifier_of_single_master
    {pool master : solana_pubkey.Pubkey} {e : Execution21}
    (hSingle : ∀ ix infos sg b a s body,
      e = .call ix infos sg b a s body →
      ix.program_id = pool →
      (∃ inputs, pair_forest.load_terminal_inputs_v1 pool infos ix.data.slice = .ok (.Ok inputs)) →
      ∀ mAcc, Slice.index_usize infos 0#usize = .ok mAcc → mAcc.key = master) :
    rootNullifierForMaster pool master e = rootNullifier pool e := by
  cases e with
  | atom _ _ => rfl
  | seq _ _ => rfl
  | call ix infos sg b a s body =>
    cases h : rootNullifier pool (.call ix infos sg b a s body) with
    | none =>
      cases h' : rootNullifierForMaster pool master (.call ix infos sg b a s body) with
      | none => rfl
      | some n =>
        have hR := (rootNullifierForMaster_some_inv h').2.2
        rw [h] at hR; cases hR
    | some n =>
      unfold rootNullifier at h
      by_cases hProg : ix.program_id = pool
      · simp only [hProg, ↓reduceIte] at h
        by_cases hex : ∃ (inputs : pair_forest.TerminalInputsV1) (n' : NullifierWords),
            pair_forest.load_terminal_inputs_v1 pool infos ix.data.slice = .ok (.Ok inputs) ∧
            aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier
              inputs.request.public = .ok n'
        · simp only [hex, ↓reduceDIte] at h
          have hN : Classical.choose (Classical.choose_spec hex) = n := Option.some.inj h
          have hSpec := Classical.choose_spec (Classical.choose_spec hex)
          rw [hN] at hSpec
          obtain ⟨mAcc, hIdx0⟩ := load_terminal_has_master_account pool infos ix.data.slice _ hSpec.1
          have hMKey := hSingle ix infos sg b a s body rfl hProg ⟨_, hSpec.1⟩ mAcc hIdx0
          exact rootNullifierForMaster_of_call hProg hIdx0 hMKey hSpec.1 hSpec.2
        · simp only [hex, ↓reduceDIte] at h; cases h
      · simp only [hProg, ↓reduceIte] at h; cases h

private def projMaster {α β : Type} (m : α) (l : List (α × β)) : List β :=
  l.filterMap (fun p => if p.1 = m then some p.2 else none)

private theorem mem_projMaster_iff {α β : Type} {m : α} {b : β} {l : List (α × β)} :
    b ∈ projMaster m l ↔ (m, b) ∈ l := by
  unfold projMaster
  simp only [List.mem_filterMap]
  constructor
  · rintro ⟨⟨a, b'⟩, hMem, hEq⟩
    by_cases hm : a = m
    · subst hm
      simp only [↓reduceIte, Option.some.injEq] at hEq
      subst hEq
      exact hMem
    · simp only [hm, ↓reduceIte, reduceCtorEq] at hEq
  · intro hMem
    exact ⟨(m, b), hMem, by simp⟩

private theorem nodup_iff_forall_projMaster {α β : Type} (l : List (α × β)) :
    l.Nodup ↔ ∀ m, (projMaster m l).Nodup := by
  induction l with
  | nil => simp [projMaster]
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    constructor
    · intro hNd m
      rw [List.nodup_cons] at hNd
      dsimp only [projMaster]
      rw [List.filterMap_cons]
      by_cases hm : a = m
      · subst hm
        simp only [↓reduceIte, List.nodup_cons]
        exact ⟨fun hIn => hNd.1 (mem_projMaster_iff.mp hIn), (ih.mp hNd.2) a⟩
      · simp only [hm, ↓reduceIte]
        exact (ih.mp hNd.2) m
    · intro hAll
      rw [List.nodup_cons]
      refine ⟨?_, ih.mpr fun m => ?_⟩
      · intro hIn
        have ha := hAll a
        dsimp only [projMaster] at ha
        rw [List.filterMap_cons] at ha
        simp only [↓reduceIte, List.nodup_cons] at ha
        exact ha.1 (mem_projMaster_iff.mpr hIn)
      · have hm := hAll m
        dsimp only [projMaster] at hm
        rw [List.filterMap_cons] at hm
        by_cases hEq : a = m
        · subst hEq
          simp only [↓reduceIte, List.nodup_cons] at hm
          exact hm.2
        · simp only [hEq, ↓reduceIte] at hm
          exact hm

private theorem rootsNullifiers_forMaster_eq_proj
    (pool master : solana_pubkey.Pubkey) (rs : List Execution21) :
    rootsNullifiers (rootNullifierForMaster pool master) rs =
      projMaster master (rootsNullifiers (rootMasterNullifier pool) rs) := by
  induction rs with
  | nil => rfl
  | cons r rest ih =>
    simp only [rootsNullifiers, List.filterMap_cons, projMaster] at ih ⊢
    cases h : rootMasterNullifier pool r with
    | none =>
      have hHead : rootNullifierForMaster pool master r = none := by
        simp [rootNullifierForMaster, h]
      rw [hHead]
      exact ih
    | some p =>
      rcases p with ⟨m, n⟩
      by_cases hm : m = master
      · subst hm
        have hHead : rootNullifierForMaster pool m r = some n := by
          simp [rootNullifierForMaster, h]
        rw [hHead]
        simp only [List.filterMap_cons, ↓reduceIte, List.cons.injEq, true_and]
        exact ih
      · have hHead : rootNullifierForMaster pool master r = none := by
          simp [rootNullifierForMaster, h, hm]
        rw [hHead]
        simp only [List.filterMap_cons, hm, ↓reduceIte]
        exact ih

theorem txNullifiersForMaster_eq_proj
    (pool master : solana_pubkey.Pubkey) (t : ObservedTransaction13) :
    txNullifiersForMaster pool master t = projMaster master (txMasterNullifiers pool t) :=
  rootsNullifiers_forMaster_eq_proj pool master t.1.instructions

theorem committedNullifiersForMaster_eq_proj
    (pool master : solana_pubkey.Pubkey) (ts : List ObservedTransaction13) :
    committedNullifiersForMaster pool master ts =
      projMaster master (committedMasterNullifiers pool ts) := by
  induction ts with
  | nil => rfl
  | cons t rest ih =>
    unfold committedNullifiersForMaster committedMasterNullifiers committedNullifiersMulti at ih ⊢
    rw [List.flatMap_cons, List.flatMap_cons]
    cases hC : t.1.committed with
    | false =>
      simp only [hC, Bool.false_eq_true, ↓reduceIte, List.nil_append]
      exact ih
    | true =>
      simp only [hC, ↓reduceIte]
      have hApp : ∀ l1 l2 : List (solana_pubkey.Pubkey × NullifierWords),
          projMaster master (l1 ++ l2) = projMaster master l1 ++ projMaster master l2 := by
        intro l1 l2; simp [projMaster, List.filterMap_append]
      rw [hApp, ← rootsNullifiers_forMaster_eq_proj, ih]

theorem committedMasterNullifiers_nodup_iff
    (pool : solana_pubkey.Pubkey) (ts : List ObservedTransaction13) :
    (committedMasterNullifiers pool ts).Nodup ↔
      ∀ m, (committedNullifiersForMaster pool m ts).Nodup := by
  rw [nodup_iff_forall_projMaster]
  constructor <;> intro h m
  · rw [committedNullifiersForMaster_eq_proj]; exact h m
  · rw [← committedNullifiersForMaster_eq_proj]; exact h m

theorem txMasterNullifiers_nodup_iff
    (pool : solana_pubkey.Pubkey) (t : ObservedTransaction13) :
    (txMasterNullifiers pool t).Nodup ↔
      ∀ m, (txNullifiersForMaster pool m t).Nodup := by
  rw [nodup_iff_forall_projMaster]
  constructor <;> intro h m
  · rw [txNullifiersForMaster_eq_proj]; exact h m
  · rw [← txNullifiersForMaster_eq_proj]; exact h m

theorem mem_committedNullifiersForMaster_iff
    {pool master : solana_pubkey.Pubkey} {n : NullifierWords}
    {ts : List ObservedTransaction13} :
    n ∈ committedNullifiersForMaster pool master ts ↔
      (master, n) ∈ committedMasterNullifiers pool ts := by
  rw [committedNullifiersForMaster_eq_proj, mem_projMaster_iff]

theorem deposit_rootNullifier_none
    {pool : solana_pubkey.Pubkey}
    {ix : solana_instruction.Instruction} {infos : Slice solana_account_info.AccountInfo}
    {sg : List solana_pubkey.Pubkey} {b a : PhysicalAccountState} {s : Bool} {body : Execution21}
    {rent : solana_rent.Rent} {rt rtOut : processor.SolanaPoolCpiRuntimeV1}
    (hProc : pair_forest.process_pair_forest_deposit_with_runtime_v1 solana pool infos
      ix.data.slice rent rt = .ok (.Ok (), rtOut)) :
    rootNullifier pool (.call ix infos sg b a s body) = none := by
  have h5 := process_deposit_byte5_zero solana pool infos ix.data.slice rent rt rtOut hProc
  unfold rootNullifier
  by_cases hProg : ix.program_id = pool
  · simp only [hProg, ↓reduceIte]
    have hNo : ¬ ∃ (inputs : pair_forest.TerminalInputsV1) (n : NullifierWords),
        pair_forest.load_terminal_inputs_v1 pool infos ix.data.slice = .ok (.Ok inputs) ∧
        aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier
          inputs.request.public = .ok n := by
      rintro ⟨inputs, _, hLoad, _⟩
      exact load_terminal_inputs_ne_of_byte5_zero pool infos ix.data.slice h5 inputs hLoad
    simp only [hNo, ↓reduceDIte]
  · simp only [hProg, ↓reduceIte]

theorem initialize_rootNullifier_none
    {pool : solana_pubkey.Pubkey}
    {ix : solana_instruction.Instruction} {infos : Slice solana_account_info.AccountInfo}
    {sg : List solana_pubkey.Pubkey} {b a : PhysicalAccountState} {s : Bool} {body : Execution21}
    {rent : solana_rent.Rent} {rt rtOut : processor.SolanaPoolCpiRuntimeV1}
    (hProc : pair_forest.process_pair_forest_initialize_with_runtime_v1 solana pool infos
      ix.data.slice rent rt = .ok (.Ok (), rtOut)) :
    rootNullifier pool (.call ix infos sg b a s body) = none := by
  unfold rootNullifier
  by_cases hProg : ix.program_id = pool
  · simp only [hProg, ↓reduceIte]
    have hNo : ¬ ∃ (inputs : pair_forest.TerminalInputsV1) (n : NullifierWords),
        pair_forest.load_terminal_inputs_v1 pool infos ix.data.slice = .ok (.Ok inputs) ∧
        aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier
          inputs.request.public = .ok n := by
      rintro ⟨inputs, _, hLoad, _⟩
      exact initialize_load_terminal_ne solana pool infos ix.data.slice rent rt rtOut hProc inputs hLoad
    simp only [hNo, ↓reduceDIte]
  · simp only [hProg, ↓reduceIte]

/-! ### Checkpoint vs Terminal Disjointness (accounts[1] length 768 vs 192, zero new rows) -/

private theorem from_residual_ne_ok4 {T E F : Type}
    (inst : core.convert.From F E) (err : E) (v : T) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T inst
      (core.result.Result.Err err) ≠ .ok (.Ok v) := by
  intro h
  unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  cases Result.ok_injective h

private theorem lane_bytes_const_eq4 :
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

private theorem decode_checkpoint_len_192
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

private theorem load_terminal_account1_len_192
    (cellBytes : PoolCellBytes)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (pool : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (inputs : pair_forest.TerminalInputsV1)
    (h : pair_forest.load_terminal_inputs_v1 pool accounts data = .ok (.Ok inputs)) :
    ∃ a1, Slice.index_usize accounts 1#usize = .ok a1 ∧
      (cellBytes a1.data).val.length = 192 := by
  unfold pair_forest.load_terminal_inputs_v1 at h
  obtain ⟨r, _, h⟩ := bind_ok_inv _ _ _ h
  cases r with
  | Err _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    exact absurd h (from_residual_ne_ok4 _ _ _)
  | Ok p =>
    rcases p with ⟨reqBytes, hints⟩
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    obtain ⟨r1, _, h⟩ := bind_ok_inv _ _ _ h
    cases r1 with
    | Err _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
      exact absurd h (from_residual_ne_ok4 _ _ _)
    | Ok req =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
      obtain ⟨b0, _, h⟩ := bind_ok_inv _ _ _ h
      cases b0 with
      | true => simp only [↓reduceIte, Result.ok.injEq, reduceCtorEq] at h
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨a0, _, h⟩ := bind_ok_inv _ _ _ h
        split at h
        · simp only [Result.ok.injEq, reduceCtorEq] at h
        · obtain ⟨a1, ha1, h⟩ := bind_ok_inv _ _ _ h
          split at h
          · simp only [Result.ok.injEq, reduceCtorEq] at h
          · obtain ⟨a2, _, h⟩ := bind_ok_inv _ _ _ h
            obtain ⟨rm, _, h⟩ := bind_ok_inv _ _ _ h
            cases rm with
            | Err _ =>
              simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
              exact absurd h (from_residual_ne_ok4 _ _ _)
            | Ok master =>
              simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
              obtain ⟨rc, hrc, h⟩ := bind_ok_inv _ _ _ h
              cases rc with
              | Err _ =>
                simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
                exact absurd h (from_residual_ne_ok4 _ _ _)
              | Ok ck =>
                unfold pair_forest.decode_terminal_checkpoint_box_v1 at hrc
                obtain ⟨rd, hrd, hrc⟩ := bind_ok_inv _ _ _ hrc
                cases rd with
                | Err _ =>
                  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hrc
                  exact absurd hrc (from_residual_ne_ok4 _ _ _)
                | Ok ck' =>
                  unfold pair_forest.decode_retained_pair_forest_checkpoint_account_v1 at hrd
                  obtain ⟨rp, _, hrd⟩ := bind_ok_inv _ _ _ hrd
                  cases rp with
                  | Err _ =>
                    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hrd
                    exact absurd hrd (from_residual_ne_ok4 _ _ _)
                  | Ok _ =>
                    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hrd
                    cases hSig : a1.is_signer with
                    | true => rw [hSig] at hrd; simp only [ite_true] at hrd; cases (Result.ok_injective hrd)
                    | false =>
                      rw [hSig] at hrd; simp only [Bool.false_eq_true, ite_false] at hrd
                      obtain ⟨⟨rb, back⟩, hBorr, hrd⟩ := bind_ok_inv _ _ _ hrd
                      cases rb with
                      | Err _ => cases Result.ok_injective hrd
                      | Ok refData =>
                        obtain ⟨s, hDeref, hrd⟩ := bind_ok_inv _ _ _ hrd
                        obtain ⟨rDec, hDec, hrd⟩ := bind_ok_inv _ _ _ hrd
                        cases rDec with
                        | Err _ =>
                          obtain ⟨rmap, hmap, hrd⟩ := bind_ok_inv _ _ _ hrd
                          unfold core.result.Result.map_err at hmap
                          obtain ⟨_, _, hmap⟩ := bind_ok_inv _ _ _ hmap
                          cases Result.ok_injective hmap
                          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hrd
                          exact absurd hrd (from_residual_ne_ok4 _ _ _)
                        | Ok ckVal =>
                          have hBytes := carried a1 refData back s hBorr hDeref
                          have hLen := decode_checkpoint_len_192 s ckVal hDec
                          rw [hBytes] at hLen
                          exact ⟨a1, ha1, hLen⟩

private theorem decode_lane_bytes_len_768
    (s : Slice U8) (master : solana_pubkey.Pubkey) (laneId bump : U8)
    (st : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1)
    (h : pair_forest.decode_lane_bytes_from_program_invariant_v1 s master laneId bump = .ok (.Ok st)) :
    s.val.length = 768 := by
  unfold pair_forest.decode_lane_bytes_from_program_invariant_v1 at h
  dsimp only at h
  rw [lane_bytes_const_eq4, bind_ok] at h
  by_cases hEq : Slice.len s = 768#usize
  · have hVal := congrArg UScalar.val hEq
    simpa [Slice.len] using hVal
  · have hNe : (Slice.len s != 768#usize) = true := bne_iff_ne.mpr hEq
    rw [hNe] at h
    simp only [↓reduceIte] at h
    obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
    simp only [Result.ok.injEq, reduceCtorEq] at h

private theorem decode_lane_account_len_768
    (cellBytes : PoolCellBytes)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (pool master : solana_pubkey.Pubkey) (laneId : U8)
    (acc : solana_account_info.AccountInfo) (writable : Bool)
    (st : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1)
    (h : pair_forest.decode_lane_account_from_program_invariant_v1 pool master laneId acc writable =
      .ok (.Ok st)) :
    (cellBytes acc.data).val.length = 768 := by
  unfold pair_forest.decode_lane_account_from_program_invariant_v1 at h
  trace_steps h
  all_goals
    have hBytes := carried acc _ _ _ (by assumption) (by assumption)
    have hLen := decode_lane_bytes_len_768 _ _ _ _ _ (by assumption)
    rw [hBytes] at hLen
    exact hLen

private theorem checkpoint_err_ne_ok {R : Type} {e : solana_program_error.ProgramError} {rt rtOut : R} :
    (do
      let r ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit
        (core.convert.FromSame solana_program_error.ProgramError) (core.result.Result.Err e)
      Result.ok (r, rt)) ≠ Result.ok (core.result.Result.Ok (), rtOut) := by
  intro h
  obtain ⟨r, hr, h⟩ := bind_ok_inv _ _ _ h
  have h1 : r = .Ok () := congrArg Prod.fst (Result.ok_injective h)
  subst h1
  exact from_residual_ne_ok4 _ _ _ hr

private theorem checkpoint_account1_len_768
    (cellBytes : PoolCellBytes)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (pool : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (rent : solana_rent.Rent)
    (rt rtOut : processor.SolanaPoolCpiRuntimeV1)
    (h : pair_forest.process_pair_forest_checkpoint_with_runtime_v1 solana pool accounts data rent rt =
      .ok (.Ok (), rtOut)) :
    ∃ a1, Slice.index_usize accounts 1#usize = .ok a1 ∧
      (cellBytes a1.data).val.length = 768 := by
  unfold pair_forest.process_pair_forest_checkpoint_with_runtime_v1 at h
  obtain ⟨r0, _, h⟩ := bind_ok_inv _ _ _ h
  cases r0 with
  | Err _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    exact absurd h checkpoint_err_ne_ok
  | Ok _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    obtain ⟨r1, _, h⟩ := bind_ok_inv _ _ _ h
    cases r1 with
    | Err _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
      exact absurd h checkpoint_err_ne_ok
    | Ok _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
      obtain ⟨r2, _, h⟩ := bind_ok_inv _ _ _ h
      cases r2 with
      | Err _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
        exact absurd h checkpoint_err_ne_ok
      | Ok _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
        obtain ⟨masterAcc, _, h⟩ := bind_ok_inv _ _ _ h
        obtain ⟨iEnd, hiEnd, h⟩ := bind_ok_inv _ _ _ h
        obtain ⟨lanes, hLanes, h⟩ := bind_ok_inv _ _ _ h
        obtain ⟨ckAcc, _, h⟩ := bind_ok_inv _ _ _ h
        obtain ⟨payerAcc, _, h⟩ := bind_ok_inv _ _ _ h
        obtain ⟨sysAcc, _, h⟩ := bind_ok_inv _ _ _ h
        obtain ⟨r3, _, h⟩ := bind_ok_inv _ _ _ h
        cases r3 with
        | Err _ =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
          exact absurd h checkpoint_err_ne_ok
        | Ok _ =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
          obtain ⟨r4, hr4, h⟩ := bind_ok_inv _ _ _ h
          cases r4 with
          | Err _ =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
            exact absurd h checkpoint_err_ne_ok
          | Ok planned =>
            unfold pair_forest.plan_pair_forest_checkpoint_accounts_v1 at hr4
            dsimp only at hr4
            split at hr4
            · split at hr4 <;> simp only [Result.ok.injEq, reduceCtorEq] at hr4
            · obtain ⟨ra, _, hr4⟩ := bind_ok_inv _ _ _ hr4
              cases ra with
              | Err _ =>
                simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hr4
                exact absurd hr4 (from_residual_ne_ok4 _ _ _)
              | Ok _ =>
                simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hr4
                obtain ⟨rm, _, hr4⟩ := bind_ok_inv _ _ _ hr4
                cases rm with
                | Err _ =>
                  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hr4
                  exact absurd hr4 (from_residual_ne_ok4 _ _ _)
                | Ok _ =>
                  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hr4
                  obtain ⟨rl, hrl, hr4⟩ := bind_ok_inv _ _ _ hr4
                  cases rl with
                  | Err _ =>
                    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hr4
                    exact absurd hr4 (from_residual_ne_ok4 _ _ _)
                  | Ok _ =>
                    unfold pair_forest.decode_checkpoint_lanes_box_v1 at hrl
                    obtain ⟨l0, hl0, hrl⟩ := bind_ok_inv _ _ _ hrl
                    obtain ⟨rd0, hrd0, hrl⟩ := bind_ok_inv _ _ _ hrl
                    cases rd0 with
                    | Err _ => simp only [Result.ok.injEq, reduceCtorEq] at hrl
                    | Ok st0 =>
                      have h768 := decode_lane_account_len_768 cellBytes carried pool masterAcc.key 0#u8 l0 false st0 hrd0
                      have hIdx1 : Slice.index_usize accounts 1#usize = .ok l0 := by
                        have hSub : lanes.val = (accounts.val.drop 1).take (iEnd.val - 1) := by
                          dsimp only [core.slice.index.Slice.index,
                            core.slice.index.SliceIndexRangeUsizeSlice,
                            core.slice.index.SliceIndexRangeUsizeSlice.index] at hLanes
                          unfold pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX at hLanes
                          split at hLanes
                          · have heq := Result.ok_injective hLanes
                            simpa [List.slice, Slice.from_val] using congrArg Slice.val heq.symm
                          · simp at hLanes
                        have hGet0 : lanes.val[0]? = some l0 := by
                          simp only [Slice.index_usize] at hl0
                          cases hg : lanes.val[0]? with
                          | none =>
                            have hg' : lanes[(0#usize)]? = none := hg
                            rw [hg'] at hl0
                            simp at hl0
                          | some v =>
                            have hg' : lanes[(0#usize)]? = some v := hg
                            rw [hg'] at hl0
                            exact congrArg some (Result.ok_injective hl0)
                        rw [hSub] at hGet0
                        have hPos : 0 < iEnd.val - 1 := by
                          by_contra hLe
                          have hZ : iEnd.val - 1 = 0 := by omega
                          rw [hZ] at hGet0
                          simp at hGet0
                        have hGet1 : accounts.val[1]? = some l0 := by
                          rw [List.getElem?_take_of_lt hPos, List.getElem?_drop] at hGet0
                          simpa using hGet0
                        have hGet1' : accounts[(1#usize)]? = some l0 := hGet1
                        simp only [Slice.index_usize, hGet1']
                      exact ⟨l0, hIdx1, h768⟩

/-- A successful `AS8C` checkpoint root NEVER decodes as a terminal request:
`accounts[1]` is lane 0 (`768` B) in `checkpoint` vs a retained checkpoint
(`192` B) in `load_terminal_inputs_v1`. Uses only adopted `PoolBorrowCarried`. -/
theorem checkpoint_rootNullifier_none
    {pool : solana_pubkey.Pubkey}
    {ix : solana_instruction.Instruction} {infos : Slice solana_account_info.AccountInfo}
    {sg : List solana_pubkey.Pubkey} {b a : PhysicalAccountState} {s : Bool} {body : Execution21}
    {rent : solana_rent.Rent} {rt rtOut : processor.SolanaPoolCpiRuntimeV1}
    (cellBytes : PoolCellBytes)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (hProc : pair_forest.process_pair_forest_checkpoint_with_runtime_v1 solana pool infos
      ix.data.slice rent rt = .ok (.Ok (), rtOut)) :
    rootNullifier pool (.call ix infos sg b a s body) = none := by
  obtain ⟨a1, ha1, h768⟩ := checkpoint_account1_len_768 cellBytes carried pool infos ix.data.slice rent rt rtOut hProc
  unfold rootNullifier
  by_cases hProg : ix.program_id = pool
  · simp only [hProg, ↓reduceIte]
    have hNo : ¬ ∃ (inputs : pair_forest.TerminalInputsV1) (n : NullifierWords),
        pair_forest.load_terminal_inputs_v1 pool infos ix.data.slice = .ok (.Ok inputs) ∧
        aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier
          inputs.request.public = .ok n := by
      rintro ⟨inputs, _, hLoad, _⟩
      obtain ⟨a1', ha1', h192⟩ := load_terminal_account1_len_192 cellBytes carried pool infos ix.data.slice inputs hLoad
      have hEq : a1' = a1 := Result.ok_injective (ha1'.symm.trans ha1)
      rw [hEq] at h192
      omega
    simp only [hNo, ↓reduceDIte]
  · simp only [hProg, ↓reduceIte]

/-! ## 2. Universal Terminal Root Facts: Marker-Key, S1-Pre, S1-Post (F2 / Goal (b)) -/

private theorem markerKey_eq_of_derive4
    {pool master addr : solana_pubkey.Pubkey} {n : NullifierWords} {seed : Array U8 32#usize}
    (h : deriveMarkerAddressResult pool master n = .ok (.Ok (addr, seed))) :
    markerKey pool master n = addr := by
  unfold markerKey
  have hex : ∃ (addr' : solana_pubkey.Pubkey) (seed' : Array U8 32#usize),
      deriveMarkerAddressResult pool master n = .ok (.Ok (addr', seed')) := ⟨addr, seed, h⟩
  simp only [hex, ↓reduceDIte]
  obtain ⟨seed', hSpec⟩ := Classical.choose_spec hex
  have hPair := core.result.Result.Ok.inj (Result.ok_injective (hSpec.symm.trans h))
  exact congrArg Prod.fst hPair

/-- Marker-key equality directly from `prepare_terminal_marker_v1`, using ONLY
adopted `poolPubkeyEq` and `poolPubkeyBytes` (no `Fixed10` bundle, no injectivity).
Works for ALL 4 terminal variants: PrivateTransfer and Withdrawal, with and without fee. -/
theorem preparation_marker_key_eq_min {R : Type}
    (inst : processor.PoolCpiRuntimeV1 R)
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes)
    (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (inputs : pair_forest.TerminalInputsV1)
    (rent : solana_rent.Rent) (runtime runtimeOut : R)
    (layout : pair_forest.PairForestSpendLayoutV1)
    (ready : nullifier.PlannedPairForestNullifierMarkerV1)
    (plan feePlan : Option pair_forest.TerminalWithdrawalPlanV1) (created : Option Usize)
    (h : pair_forest.prepare_terminal_marker_v1 inst program accounts inputs rent runtime =
      .ok (.Ok (layout, ready, plan, feePlan, created), runtimeOut)) :
    ∃ (masterAcc markerAcc : solana_account_info.AccountInfo) (n : NullifierWords)
      (seed : Array U8 32#usize),
      Slice.index_usize accounts 0#usize = .ok masterAcc ∧
      Slice.index_usize accounts layout.marker_index = .ok markerAcc ∧
      aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier
        inputs.request.public = .ok n ∧
      deriveMarkerAddressResult program masterAcc.key n = .ok (.Ok (markerAcc.key, seed)) ∧
      markerKey program masterAcc.key n = markerAcc.key := by
  unfold pair_forest.prepare_terminal_marker_v1 at h
  simp only [core.convert.FromSame, bind_ok] at h
  layout_steps h
  all_goals
    first
    | (have hp := Result.ok_injective h
       have he := core.result.Result.Ok.inj (congrArg Prod.fst hp)
       cases he
       have hMasterNew := bytesRow.1 _ _ (by assumption)
       obtain ⟨seed, hDerive⟩ :=
         planner_marker_key_eq eqRow program _ _ _ _ hMasterNew (by assumption)
       exact ⟨_, _, _, seed, by assumption, by assumption, by assumption, hDerive,
         markerKey_eq_of_derive4 hDerive⟩)
    | (simp only [bind_ok, Result.ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and,
        core.convert.FromSame,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
       obtain ⟨h1, -⟩ := h
       have hb := ‹Aeneas.Std.bind _ (fun v => Result.ok (core.result.Result.Err v)) = _›
       rw [h1] at hb
       obtain ⟨_, _, hb⟩ := bind_ok_inv _ _ _ hb
       exact nomatch (Result.ok_injective hb))

/-- Universal terminal root S1-pre, marker-key, and S1-post (ALL 4 terminal
paths: PrivateTransfer with/without fee, Withdrawal with/without fee; ANY root
position in a multi-root transaction). -/
theorem terminal_root_s1_facts
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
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
    (lamportPost : AspisRefine.NativeSol.TransferLamportsPostState)
    (lamportBoundary : AspisContracts.AccountWriteBoundary.transferLamportsPoolFnV2 lamportPost)
    (cellBytes : PoolCellBytes)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (cellLamports : PoolCellLamports)
    (lamportsCarried : PoolLamportsCarried cellLamports)
    {pool master : solana_pubkey.Pubkey}
    {ix : solana_instruction.Instruction} {infos : Slice solana_account_info.AccountInfo}
    {sg : List solana_pubkey.Pubkey} {b a : PhysicalAccountState} {ok : Bool} {body : Execution21}
    {slot : U64} {rent : solana_rent.Rent}
    {rt rtOut : processor.SolanaPoolCpiRuntimeV1}
    (hProg : ix.program_id = pool)
    (hEO : EntryOwner8 infos (Execution21.call ix infos sg b a ok body).pre)
    (hED : AspisContracts.EntryData cellBytes infos (.call ix infos sg b a ok body))
    (hEL : AspisContracts.EntryLamports cellLamports infos (.call ix infos sg b a ok body))
    (hCreateVis : TerminalCreationCopyVisible createExecute unsigned signed verifier writePost
      (Execution21.call ix infos sg b a ok body).pre pool infos ix.data.slice rent rt)
    (hMaster : ∀ mAcc, Slice.index_usize infos 0#usize = .ok mAcc → mAcc.key = master)
    (hProc : pair_forest.process_pair_forest_terminal_v1 solana pool infos ix.data.slice slot rent rt =
      .ok (.Ok (), rtOut))
    (faithful : AspisContracts.RuntimeFaithful32 solana pool infos ix.data.slice slot rent rt
      unsigned signed verifier writePost lamportPost (.call ix infos sg b a ok body))
    (hSucc : (Execution21.call ix infos sg b a ok body).RootSuccess) :
    ∀ n, rootNullifier pool (.call ix infos sg b a ok body) = some n →
      ¬ OccupiedMarker pool (Execution21.call ix infos sg b a ok body).pre (markerKey pool master n) ∧
      OccupiedMarker pool (Execution21.call ix infos sg b a ok body).post (markerKey pool master n) := by
  let root := Execution21.call ix infos sg b a ok body
  have hEntryOwner : AspisContracts.EntryOwner infos root :=
    fun i acc hi => (hEO i acc hi).symm
  obtain ⟨inputs, layout, ready, plan, feePlan, created, r1, markerAcc, payload, markerImage,
    hLoad, hPrep, hNull, hIdx, hEnc, hPostOwn, hPostData⟩ :=
    terminal_root_marker_post eqRow clone metas createExecute createBoundary unsigned signed
      createMeta allocateMeta assignMeta transferMeta unsignedFrame signedFrame
      createFrame VerifierAccepts response verifier verifierBoundary verifierFrame execute
      boundary frame writePost writeBoundary lamportPost lamportBoundary root cellBytes carried
      cellLamports pool infos (fun _ acc lam _ hlam => lamportsCarried acc lam hlam) hED hEL
      ix.data.slice slot rent rt rtOut hCreateVis hEntryOwner hProc faithful hSucc
  obtain ⟨masterAcc, markerAcc', n', _, hIdx0, hIdx', hNull', _, hKeyEq⟩ :=
    preparation_marker_key_eq_min solana eqRow bytesRow pool infos inputs rent rt r1
      layout ready plan feePlan created hPrep
  obtain ⟨markerAcc'', markerPrep, hIdx'', hClass⟩ :=
    AspisRefine.State.prepare_has_classifier solana pool infos inputs rent rt r1
      layout ready plan feePlan created hPrep
  have hAcc1 : markerAcc = markerAcc' := Result.ok_injective (hIdx.symm.trans hIdx')
  have hAcc2 : markerAcc = markerAcc'' := Result.ok_injective (hIdx.symm.trans hIdx'')
  rw [← hAcc1] at hKeyEq
  rw [← hAcc2] at hClass
  have hRootN : rootNullifier pool root = some payload.nullifier :=
    rootNullifier_of_call hProg hLoad hNull
  have hMasterEq : masterAcc.key = master := hMaster masterAcc hIdx0
  have hNEq : payload.nullifier = n' := Result.ok_injective (hNull.symm.trans hNull')
  intro n hn
  have hnEq : payload.nullifier = n := Option.some.inj (hRootN.symm.trans hn)
  have hKey : markerKey pool master n = markerAcc.key := by
    rw [← hnEq, hNEq, ← hMasterEq]
    exact hKeyEq
  rw [hKey]
  refine ⟨?_, ?_⟩
  · intro hOccM
    exact classifier_excludes_occupied_carried eqRow cellBytes carried root.pre pool markerAcc
      (hEO layout.marker_index markerAcc hIdx) (hED layout.marker_index markerAcc hIdx)
      markerPrep hClass hOccM.1
  · refine ⟨⟨hPostOwn, encoded_marker_nonzero payload markerImage
        (root.post markerAcc.key).copied_data.deref hEnc hPostData⟩, ?_⟩
    rw [hPostData]
    exact markerImage.property

/-! ## 3. Nested Pool CPI Rejection (F5, Option (i)) & Non-Pool Frame -/

/-- Structural endpoint threading of an `Execution21` tree (satisfied by any
`Execution21.Valid` or `Raw6` execution tree). -/
def TreeEndpoints : Execution21 → Prop
  | .atom _ _ => True
  | .call _ _ _ b a _ body =>
      body.pre = b ∧ body.post = a ∧ TreeEndpoints body
  | .seq x y =>
      x.post = y.pre ∧ TreeEndpoints x ∧ TreeEndpoints y

/-- ADOPTED Solana runtime ownership rule (`CandidateRuntimePoolOwnerWrite`,
adopted 8 Dec 2026) at every atom of an `Execution21` tree under enclosing
program `cur`: for any atom `(b, a)` of `cur ≠ pool` and any key `k` with
`(b k).copied_owner = pool`, data is unchanged, owner is unchanged, and
lamports do not decrease. -/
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

/-- Per-invocation nested Pool CPI gate obligation on any subtree strictly below
a top-level root (F4 / F5): at every nested call node addressed to `pool`,
the invocation's own `env : InvocationSyscalls7` observes a non-top stack height
`env.stackHeight = .ok height` with `TRANSACTION_LEVEL_STACK_HEIGHT = .ok top`
and `height ≠ top`, and obeys the per-invocation nested outcome row
`RuntimePoolNestedOutcome15At7 env pool height top` (UNADOPTED — needs owner's
word; per-invocation generalization of `RuntimePoolNestedOutcome15`, which the
owner ADOPTED on 9 Dec 2026). -/
def NestedPoolGate7 (pool : solana_pubkey.Pubkey) : Execution21 → Prop
  | .atom _ _ => True
  | .seq x y => NestedPoolGate7 pool x ∧ NestedPoolGate7 pool y
  | .call ix infos sg b a s body =>
      (ix.program_id = pool →
        ∃ (env : InvocationSyscalls7) (height top : Usize),
          env.stackHeight = .ok height ∧
          solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok top ∧
          height ≠ top ∧
          AspisContracts.RuntimePoolNestedOutcome15At7 env pool height top
            (.call ix infos sg b a s body)) ∧
      NestedPoolGate7 pool body

/-- **F5(i) PROVED**: Any CPI-invoked Pool call below top level aborts
(`nested_outcome_violator7` via frozen `processor.require_transaction_level_invocation_v1`),
so under `AllCallsSucceeded` + `NestedPoolGate7`, NO Pool call can appear anywhere
in `tree` (`NoPool44 pool tree` is PROVED, not assumed). -/
theorem nested_pool_call_aborts
    (pool : solana_pubkey.Pubkey) (tree : Execution21)
    (hAll : AllCallsSucceeded tree)
    (hGate : NestedPoolGate7 pool tree) :
    NoPool44 pool tree := by
  induction tree with
  | atom _ _ => trivial
  | seq x y ihx ihy =>
    exact ⟨ihx hAll.1 hGate.1, ihy hAll.2 hGate.2⟩
  | call ix infos sg b a s body ih =>
    obtain ⟨hs, hBodyAll⟩ := hAll
    subst hs
    refine ⟨?_, ih hBodyAll hGate.2⟩
    intro hProg
    obtain ⟨env, height, top, hStack, hConst, hNe, hRow⟩ := hGate.1 hProg
    exact nested_outcome_violator7 env pool height top hStack hConst hNe
      ix hProg infos sg b a body hRow

/-- Direct preservation of `OccupiedMarker` across any nested execution subtree
under `TreeEndpoints`, adopted `CandidateRuntimePoolOwnerWrite`
(`AtomPoolOwnerWrite`), and `NestedPoolGate7`, WITHOUT requiring
`AllCallsSucceeded` on nested calls:
- A failed nested call (`s = false`, including a rejected nested Pool CPI) has
  `post = pre` by `Execution21.post`, preserving `OccupiedMarker` trivially.
- A succeeding nested call (`s = true`) cannot target `pool` (by
  `NestedPoolGate7` + `nested_outcome_violator7`), so recursion on `body`
  preserves `OccupiedMarker`. -/
theorem tree_preserves_occupiedMarker
    (pool : solana_pubkey.Pubkey) (tree : Execution21) :
    ∀ cur, cur ≠ pool →
      TreeEndpoints tree →
      AtomPoolOwnerWrite pool cur tree →
      NestedPoolGate7 pool tree →
      ∀ k, OccupiedMarker pool tree.pre k → OccupiedMarker pool tree.post k := by
  induction tree with
  | atom b a =>
    intro cur hNe _ hAtom _ k hOcc
    obtain ⟨hData, hOwn, _⟩ := hAtom hNe k hOcc.1.1
    refine ⟨⟨hOwn, ?_⟩, ?_⟩
    · simpa [Execution21.post, Execution21.pre, hData] using hOcc.1.2
    · simpa [Execution21.post, Execution21.pre, hData] using hOcc.2
  | seq x y ihx ihy =>
    intro cur hNe hEp hAtom hGate k hOcc
    have hx := ihx cur hNe hEp.2.1 hAtom.1 hGate.1 k hOcc
    rw [hEp.1] at hx
    exact ihy cur hNe hEp.2.2 hAtom.2 hGate.2 k hx
  | call ix infos sg b a s body ih =>
    intro cur _ hEp hAtom hGate k hOcc
    cases s with
    | false =>
      simpa [Execution21.post, Execution21.pre] using hOcc
    | true =>
      have hNePool : ix.program_id ≠ pool := by
        intro hProg
        obtain ⟨env, height, top, hStack, hConst, hNe, hRow⟩ := hGate.1 hProg
        exact nested_outcome_violator7 env pool height top hStack hConst hNe
          ix hProg infos sg b a body hRow
      have hBodyPre : OccupiedMarker pool body.pre k := by
        rw [hEp.1]; exact hOcc
      have hBodyPost := ih ix.program_id hNePool hEp.2.2 hAtom hGate.2 k hBodyPre
      simpa [Execution21.post, hEp.2.1] using hBodyPost

/-- Non-Pool root S2 preservation (WITHOUT assuming `NoPool44`, `ForeignOnly43`,
or `AllCallsSucceeded` on nested calls): any attempted nested Pool CPI inside
`body` must fail (`s = false`, rolling back its frame), and every other atom
preserves `OccupiedMarker` by adopted `CandidateRuntimePoolOwnerWrite`. -/
theorem nonPool_root_preserves_occupiedMarker
    (pool : solana_pubkey.Pubkey)
    (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
    (sg : List solana_pubkey.Pubkey) (b a : PhysicalAccountState) (s : Bool) (body : Execution21)
    (hNe : ix.program_id ≠ pool)
    (hSucc : (Execution21.call ix infos sg b a s body).RootSuccess)
    (hEp : TreeEndpoints (.call ix infos sg b a s body))
    (hAtom : AtomPoolOwnerWrite pool ix.program_id body)
    (hGate : NestedPoolGate7 pool body) :
    ∀ k, OccupiedMarker pool (Execution21.call ix infos sg b a s body).pre k →
      OccupiedMarker pool (Execution21.call ix infos sg b a s body).post k := by
  intro k hOcc
  have hs : s = true := hSucc
  subst hs
  have hBodyPre : OccupiedMarker pool body.pre k := by
    rw [hEp.1]; exact hOcc
  have hBodyPost := tree_preserves_occupiedMarker pool body ix.program_id hNe
    hEp.2.2 hAtom hGate k hBodyPre
  simpa [Execution21.post, hEp.2.1] using hBodyPost

/-! ## 4. Unified Multi-Root Transaction Class `TxClassDS4` (F1–F6) -/

/-- Per-invocation real entrypoint classification of a single top-level Pool root
(`ix.program_id = pool`, Pass 7):
Carries an explicit per-root dynamic syscall environment `env : InvocationSyscalls7`
(stack height, `Clock`, `Rent`), assumes ONLY that `processAt7 env pool infos ix.data.slice`
succeeded and obeyed unified per-invocation faithfulness `RuntimeFaithfulPool33 env`.
`processAt7_dispatch_faithful` (`PoolInvocationEnv7.lean`) proves that every such
root ran one of the four real handlers (`AS8I` initialize, `AS8C` checkpoint,
`AS8D` deposit, `ASQ8` terminal — SPL Token or Native SOL) and observed
`env.stackHeight = .ok top`, without constraining the global 0-arg syscall
constants for other roots or nested CPIs.

**Master scope (single-master sequences only, Pass 8 `gm-dsinv8`)**:
In `programs/aspis-pool/src/pair_forest.rs:359-367`, the master PDA is derived
from `(program_id, asset_mint)` (`["aspis-pair-forest-master-v1", asset_mint]`),
so a single deployed `aspis-pool` program allows multiple masters (one for
`NATIVE_SOL_ASSET_MINT` plus one per valid SPL Token mint with decimals ≤ 13),
each with its own nullifier-marker namespace `create_with_seed(master, seed, pool)`.
Consequently `hMaster` is intentionally kept, scoping the headlines to
**single-master sequences only** (every terminal Pool root in `ts` addresses `master`). -/
inductive PoolRootEntrypoint7
    (pool master : solana_pubkey.Pubkey)
    (cellBytes : PoolCellBytes)
    (cellLamports : PoolCellLamports)
    (createExecute : SignedCopyOneSemantics)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (lamportPost : AspisRefine.NativeSol.TransferLamportsPostState)
    (e : Execution21) : Prop where
  | mk (ix : solana_instruction.Instruction)
      (infos : Slice solana_account_info.AccountInfo)
      (sg : List solana_pubkey.Pubkey) (b a : PhysicalAccountState) (ok : Bool) (body : Execution21)
      (env : InvocationSyscalls7)
      (hEq : e = .call ix infos sg b a ok body)
      (hProg : ix.program_id = pool)
      (hEO : EntryOwner8 infos e.pre)
      (hED : AspisContracts.EntryData cellBytes infos e)
      (hEL : AspisContracts.EntryLamports cellLamports infos e)
      (hCreateVis : ∀ rent,
        env.rent = .ok (.Ok rent) →
        TerminalCreationCopyVisible createExecute u s v w e.pre pool infos ix.data.slice rent ())
      (hMaster :
        (∃ inputs, pair_forest.load_terminal_inputs_v1 pool infos ix.data.slice = .ok (.Ok inputs)) →
        ∀ mAcc, Slice.index_usize infos 0#usize = .ok mAcc → mAcc.key = master)
      (hProc : processAt7 env pool infos ix.data.slice = .ok (.Ok ()))
      (hFaith : AspisContracts.RuntimeFaithfulPool33 env pool infos ix.data.slice
        u s v w lamportPost e) :
      PoolRootEntrypoint7 pool master cellBytes cellLamports createExecute u s v w lamportPost e

/-- Classification of a single root execution node in a committed transaction:
either a top-level Pool root (`PoolRootEntrypoint7`, dispatched from per-invocation
`processAt7 env` into `initialize`/`checkpoint`/`deposit`/`terminal`, both SPL
and Native SOL) or ANY non-Pool root (foreign, Token, System, or attacker program,
including roots that attempt a nested Pool CPI — ruled out from succeeding by
`NestedPoolGate7`). -/
inductive RootClassDS4
    (pool master : solana_pubkey.Pubkey)
    (cellBytes : PoolCellBytes)
    (cellLamports : PoolCellLamports)
    (createExecute : SignedCopyOneSemantics)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (lamportPost : AspisRefine.NativeSol.TransferLamportsPostState)
    (e : Execution21) : Prop where
  | poolRoot (h : PoolRootEntrypoint7 pool master cellBytes cellLamports createExecute
      u s v w lamportPost e) :
      RootClassDS4 pool master cellBytes cellLamports createExecute u s v w lamportPost e
  | nonPoolRoot (ix : solana_instruction.Instruction)
      (infos : Slice solana_account_info.AccountInfo)
      (sg : List solana_pubkey.Pubkey) (b a : PhysicalAccountState) (ok : Bool) (body : Execution21)
      (hEq : e = .call ix infos sg b a ok body)
      (hNe : ix.program_id ≠ pool)
      (hEp : TreeEndpoints e)
      (hAtom : AtomPoolOwnerWrite pool ix.program_id body)
      (hGate : NestedPoolGate7 pool body) :
      RootClassDS4 pool master cellBytes cellLamports createExecute u s v w lamportPost e

/-- **Unified transaction class `TxClassDS4`** (Passes 4–7):
- `failed`: any uncommitted transaction (`committed = false`) obeying adopted
  `FailedTransactionRow43`.
- `committed`: any committed transaction (`committed = true`) with ANY number
  of root instructions in ANY order, threaded root-by-root by `Thread21`,
  obeying `preprocess13` and per-root `Execution21.RootSuccess`, where every
  root is either a top-level Pool entrypoint call (`PoolRootEntrypoint7`,
  per-invocation `env : InvocationSyscalls7`, covering ALL four handlers:
  `initialize`, `checkpoint`, `deposit`, and `terminal` for BOTH SPL Token and
  Native SOL) or a non-Pool root obeying `CandidateRuntimePoolOwnerWrite` and
  per-invocation `NestedPoolGate7` (which may attempt a nested Pool CPI that
  fails). -/
inductive TxClassDS4
    (pool master : solana_pubkey.Pubkey)
    (cellBytes : PoolCellBytes)
    (cellLamports : PoolCellLamports)
    (createExecute : SignedCopyOneSemantics)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (lamportPost : AspisRefine.NativeSol.TransferLamportsPostState)
    (t : ObservedTransaction13) : Prop where
  | failed (sys : solana_pubkey.Pubkey)
      (hSys : solana_sdk_ids.system_program.id = .ok sys)
      (hFail : t.1.committed = false)
      (hRow : FailedTransactionRow43 sys t.1) :
      TxClassDS4 pool master cellBytes cellLamports createExecute u s v w lamportPost t
  | committed (sys : solana_pubkey.Pubkey)
      (hComm : t.1.committed = true)
      (hPre : AspisContracts.RUNTIME_CUSTODY21.preprocess13 sys t.1)
      (hThread : Thread21 t.1.instructions t.1.entry t.1.tentative)
      (hSucc : ∀ e ∈ t.1.instructions, e.RootSuccess)
      (hRoots : ∀ e ∈ t.1.instructions,
        RootClassDS4 pool master cellBytes cellLamports createExecute u s v w lamportPost e) :
      TxClassDS4 pool master cellBytes cellLamports createExecute u s v w lamportPost t

/-! ### Multi-Master Root & Transaction Classes (`gm-dsinv9`, ZERO `hMaster`) -/

/-- **Multi-master top-level Pool entrypoint class (`PoolRootEntrypoint8`, Pass 9)**:
Identical to `PoolRootEntrypoint7` EXCEPT the single-master scope parameter
`master` and hypothesis `hMaster` are **removed completely**. A sequence may
touch ANY number of masters (SPL Token masters and/or Native SOL master) in
any order, across any number of roots per transaction. -/
inductive PoolRootEntrypoint8
    (pool : solana_pubkey.Pubkey)
    (cellBytes : PoolCellBytes)
    (cellLamports : PoolCellLamports)
    (createExecute : SignedCopyOneSemantics)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (lamportPost : AspisRefine.NativeSol.TransferLamportsPostState)
    (e : Execution21) : Prop where
  | mk (ix : solana_instruction.Instruction)
      (infos : Slice solana_account_info.AccountInfo)
      (sg : List solana_pubkey.Pubkey) (b a : PhysicalAccountState) (ok : Bool) (body : Execution21)
      (env : InvocationSyscalls7)
      (hEq : e = .call ix infos sg b a ok body)
      (hProg : ix.program_id = pool)
      (hEO : EntryOwner8 infos e.pre)
      (hED : AspisContracts.EntryData cellBytes infos e)
      (hEL : AspisContracts.EntryLamports cellLamports infos e)
      (hCreateVis : ∀ rent,
        env.rent = .ok (.Ok rent) →
        TerminalCreationCopyVisible createExecute u s v w e.pre pool infos ix.data.slice rent ())
      (hProc : processAt7 env pool infos ix.data.slice = .ok (.Ok ()))
      (hFaith : AspisContracts.RuntimeFaithfulPool33 env pool infos ix.data.slice
        u s v w lamportPost e) :
      PoolRootEntrypoint8 pool cellBytes cellLamports createExecute u s v w lamportPost e

/-- **Projection bridge (multi-master → single-master)**: any multi-master Pool
root `PoolRootEntrypoint8` whose terminal `accounts[0]` equals `master`
satisfies the single-master premises `PoolRootEntrypoint7 pool master`. -/
theorem PoolRootEntrypoint8.toSingleMaster
    {pool master : solana_pubkey.Pubkey}
    {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    {createExecute : SignedCopyOneSemantics}
    {u : InvocationPostState} {s : SignedInvocationPostState}
    {v : InvocationPostState} {w : WriteDataPostState}
    {lamportPost : AspisRefine.NativeSol.TransferLamportsPostState}
    {e : Execution21}
    (h : PoolRootEntrypoint8 pool cellBytes cellLamports createExecute u s v w lamportPost e)
    (hMaster : ∀ ix infos sg b a ok body,
      e = .call ix infos sg b a ok body →
      (∃ inputs, pair_forest.load_terminal_inputs_v1 pool infos ix.data.slice = .ok (.Ok inputs)) →
      ∀ mAcc, Slice.index_usize infos 0#usize = .ok mAcc → mAcc.key = master) :
    PoolRootEntrypoint7 pool master cellBytes cellLamports createExecute u s v w lamportPost e := by
  cases h with
  | mk ix infos sg b a ok body env hEq hProg hEO hED hEL hCreateVis hProc hFaith =>
    exact PoolRootEntrypoint7.mk ix infos sg b a ok body env hEq hProg hEO hED hEL hCreateVis
      (hMaster ix infos sg b a ok body hEq) hProc hFaith

/-- Every single-master `PoolRootEntrypoint7 pool master` is a multi-master
`PoolRootEntrypoint8 pool` (forgetting `hMaster`). -/
theorem PoolRootEntrypoint7.toMultiMaster
    {pool master : solana_pubkey.Pubkey}
    {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    {createExecute : SignedCopyOneSemantics}
    {u : InvocationPostState} {s : SignedInvocationPostState}
    {v : InvocationPostState} {w : WriteDataPostState}
    {lamportPost : AspisRefine.NativeSol.TransferLamportsPostState}
    {e : Execution21}
    (h : PoolRootEntrypoint7 pool master cellBytes cellLamports createExecute u s v w lamportPost e) :
    PoolRootEntrypoint8 pool cellBytes cellLamports createExecute u s v w lamportPost e := by
  cases h with
  | mk ix infos sg b a ok body env hEq hProg hEO hED hEL hCreateVis _ hProc hFaith =>
    exact PoolRootEntrypoint8.mk ix infos sg b a ok body env hEq hProg hEO hED hEL hCreateVis hProc hFaith

/-- Multi-master root classification (`RootClassDS8`, Pass 9): either a
top-level Pool root (`PoolRootEntrypoint8`, ANY master, ALL four handlers, SPL
or Native SOL) or ANY non-Pool root obeying `CandidateRuntimePoolOwnerWrite`
and per-invocation `NestedPoolGate7`. -/
inductive RootClassDS8
    (pool : solana_pubkey.Pubkey)
    (cellBytes : PoolCellBytes)
    (cellLamports : PoolCellLamports)
    (createExecute : SignedCopyOneSemantics)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (lamportPost : AspisRefine.NativeSol.TransferLamportsPostState)
    (e : Execution21) : Prop where
  | poolRoot (h : PoolRootEntrypoint8 pool cellBytes cellLamports createExecute
      u s v w lamportPost e) :
      RootClassDS8 pool cellBytes cellLamports createExecute u s v w lamportPost e
  | nonPoolRoot (ix : solana_instruction.Instruction)
      (infos : Slice solana_account_info.AccountInfo)
      (sg : List solana_pubkey.Pubkey) (b a : PhysicalAccountState) (ok : Bool) (body : Execution21)
      (hEq : e = .call ix infos sg b a ok body)
      (hNe : ix.program_id ≠ pool)
      (hEp : TreeEndpoints e)
      (hAtom : AtomPoolOwnerWrite pool ix.program_id body)
      (hGate : NestedPoolGate7 pool body) :
      RootClassDS8 pool cellBytes cellLamports createExecute u s v w lamportPost e

theorem RootClassDS4.toMultiMaster
    {pool master : solana_pubkey.Pubkey}
    {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    {createExecute : SignedCopyOneSemantics}
    {u : InvocationPostState} {s : SignedInvocationPostState}
    {v : InvocationPostState} {w : WriteDataPostState}
    {lamportPost : AspisRefine.NativeSol.TransferLamportsPostState}
    {e : Execution21}
    (h : RootClassDS4 pool master cellBytes cellLamports createExecute u s v w lamportPost e) :
    RootClassDS8 pool cellBytes cellLamports createExecute u s v w lamportPost e := by
  cases h with
  | poolRoot hp => exact RootClassDS8.poolRoot hp.toMultiMaster
  | nonPoolRoot ix infos sg b a ok body hEq hNe hEp hAtom hGate =>
    exact RootClassDS8.nonPoolRoot ix infos sg b a ok body hEq hNe hEp hAtom hGate

/-- **Unified multi-master transaction class `TxClassDS8`** (Pass 9):
Identical to `TxClassDS4` EXCEPT `master` and `hMaster` are completely removed.
Covers failed transactions obeying `FailedTransactionRow43` and committed
transactions with ANY number of root instructions touching ANY number of
masters (SPL Token and/or Native SOL) and ANY non-Pool roots. -/
inductive TxClassDS8
    (pool : solana_pubkey.Pubkey)
    (cellBytes : PoolCellBytes)
    (cellLamports : PoolCellLamports)
    (createExecute : SignedCopyOneSemantics)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (lamportPost : AspisRefine.NativeSol.TransferLamportsPostState)
    (t : ObservedTransaction13) : Prop where
  | failed (sys : solana_pubkey.Pubkey)
      (hSys : solana_sdk_ids.system_program.id = .ok sys)
      (hFail : t.1.committed = false)
      (hRow : FailedTransactionRow43 sys t.1) :
      TxClassDS8 pool cellBytes cellLamports createExecute u s v w lamportPost t
  | committed (sys : solana_pubkey.Pubkey)
      (hComm : t.1.committed = true)
      (hPre : AspisContracts.RUNTIME_CUSTODY21.preprocess13 sys t.1)
      (hThread : Thread21 t.1.instructions t.1.entry t.1.tentative)
      (hSucc : ∀ e ∈ t.1.instructions, e.RootSuccess)
      (hRoots : ∀ e ∈ t.1.instructions,
        RootClassDS8 pool cellBytes cellLamports createExecute u s v w lamportPost e) :
      TxClassDS8 pool cellBytes cellLamports createExecute u s v w lamportPost t

theorem TxClassDS4.toMultiMaster
    {pool master : solana_pubkey.Pubkey}
    {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    {createExecute : SignedCopyOneSemantics}
    {u : InvocationPostState} {s : SignedInvocationPostState}
    {v : InvocationPostState} {w : WriteDataPostState}
    {lamportPost : AspisRefine.NativeSol.TransferLamportsPostState}
    {t : ObservedTransaction13}
    (h : TxClassDS4 pool master cellBytes cellLamports createExecute u s v w lamportPost t) :
    TxClassDS8 pool cellBytes cellLamports createExecute u s v w lamportPost t := by
  cases h with
  | failed sys hSys hFail hRow => exact TxClassDS8.failed sys hSys hFail hRow
  | committed sys hComm hPre hThread hSucc hRoots =>
    exact TxClassDS8.committed sys hComm hPre hThread hSucc (fun e he => (hRoots e he).toMultiMaster)

/-! ## 5. Verifier-Nullifier Codec Link for Multi-Root `committedNullifiers` -/

theorem committedNullifiers_verifier_link
    (pool : solana_pubkey.Pubkey)
    (ts : List ObservedTransaction13)
    (hCodecBridge : PoolVerifierCodecBridge)
    (n : NullifierWords)
    (hn : n ∈ committedNullifiers pool ts) :
    ∃ t ∈ ts, t.1.committed = true ∧
      ∃ ix infos sg b a s body, ∃ inputs : pair_forest.TerminalInputsV1,
        Execution21.call ix infos sg b a s body ∈ t.1.instructions ∧
        ix.program_id = pool ∧
        pair_forest.load_terminal_inputs_v1 pool infos ix.data.slice = .ok (.Ok inputs) ∧
        ∀ (reqBytes : Array U8 388#usize) (sReq : Slice U8)
          (rv : AspisX1.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1),
          AspisX2.aspis_statement.pool_v1.pair_forest_terminal.encode_pool_v1_pair_forest_terminal_request_v1
            inputs.request = .ok (.Ok reqBytes) →
          sReq.val = reqBytes.val →
          AspisX1.aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_request_v1
            sReq = .ok (.Ok rv) →
          (match rv.«public» with
           | .PrivateTransfer p => p.nullifier
           | .Withdrawal p => p.nullifier) = n := by
  unfold committedNullifiers committedNullifiersMulti at hn
  obtain ⟨t, ht, hInT⟩ := List.mem_flatMap.mp hn
  by_cases hComm : t.1.committed = true
  · simp only [hComm, ↓reduceIte] at hInT
    obtain ⟨e, he, hRootN⟩ := List.mem_filterMap.mp hInT
    cases e with
    | atom _ _ => cases hRootN
    | seq _ _ => cases hRootN
    | call ix infos sg b a s body =>
      unfold rootNullifier at hRootN
      by_cases hProg : ix.program_id = pool
      · simp only [hProg, ↓reduceIte] at hRootN
        by_cases hex : ∃ (inputs : pair_forest.TerminalInputsV1) (n' : NullifierWords),
            pair_forest.load_terminal_inputs_v1 pool infos ix.data.slice = .ok (.Ok inputs) ∧
            aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier
              inputs.request.public = .ok n'
        · simp only [hex, ↓reduceDIte] at hRootN
          have hChosen : Classical.choose (Classical.choose_spec hex) = n :=
            Option.some.inj hRootN
          have hSpec := Classical.choose_spec (Classical.choose_spec hex)
          rw [hChosen] at hSpec
          refine ⟨t, ht, hComm, ix, infos, sg, b, a, s, body, Classical.choose hex, he, hProg, hSpec.1, ?_⟩
          intro reqBytes sReq rv hEnc hs hDec
          have hLink := verifier_nullifier_eq_pool_nullifier
            (Classical.choose hex).request reqBytes sReq rv hEnc hs hDec
            (hCodecBridge _ reqBytes sReq rv hEnc hs hDec)
          have hMatch : (match (Classical.choose hex).request.«public» with
              | .PrivateTransfer q => q.nullifier | .Withdrawal q => q.nullifier) = n := by
            cases hP : (Classical.choose hex).request.«public» with
            | PrivateTransfer q => rw [hP] at hSpec; exact Result.ok_injective hSpec.2
            | Withdrawal q => rw [hP] at hSpec; exact Result.ok_injective hSpec.2
          exact hLink.trans hMatch
        · simp only [hex, ↓reduceDIte] at hRootN; cases hRootN
      · simp only [hProg, ↓reduceIte] at hRootN; cases hRootN
  · simp only [hComm] at hInT
    cases hInT

/-- Per-master verifier-nullifier codec link: every nullifier listed in
`committedNullifiersForMaster pool master ts` comes from a committed Pool root
call whose `accounts[0].key = master` and whose `load_terminal_inputs_v1`
request has the exact same nullifier as the verifier's decoded request `rv` for
the same 388-byte encoding (under `hCodecBridge`). -/
theorem committedNullifiersForMaster_verifier_link
    (pool master : solana_pubkey.Pubkey)
    (ts : List ObservedTransaction13)
    (hCodecBridge : PoolVerifierCodecBridge)
    (n : NullifierWords)
    (hn : n ∈ committedNullifiersForMaster pool master ts) :
    ∃ t ∈ ts, t.1.committed = true ∧
      ∃ ix infos sg b a s body, ∃ mAcc : solana_account_info.AccountInfo,
      ∃ inputs : pair_forest.TerminalInputsV1,
        Execution21.call ix infos sg b a s body ∈ t.1.instructions ∧
        ix.program_id = pool ∧
        Slice.index_usize infos 0#usize = .ok mAcc ∧
        mAcc.key = master ∧
        pair_forest.load_terminal_inputs_v1 pool infos ix.data.slice = .ok (.Ok inputs) ∧
        ∀ (reqBytes : Array U8 388#usize) (sReq : Slice U8)
          (rv : AspisX1.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1),
          AspisX2.aspis_statement.pool_v1.pair_forest_terminal.encode_pool_v1_pair_forest_terminal_request_v1
            inputs.request = .ok (.Ok reqBytes) →
          sReq.val = reqBytes.val →
          AspisX1.aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_request_v1
            sReq = .ok (.Ok rv) →
          (match rv.«public» with
           | .PrivateTransfer p => p.nullifier
           | .Withdrawal p => p.nullifier) = n := by
  unfold committedNullifiersForMaster committedNullifiersMulti at hn
  obtain ⟨t, ht, hInT⟩ := List.mem_flatMap.mp hn
  by_cases hComm : t.1.committed = true
  · simp only [hComm, ↓reduceIte] at hInT
    obtain ⟨e, he, hRootN⟩ := List.mem_filterMap.mp hInT
    cases e with
    | atom _ _ => cases hRootN
    | seq _ _ => cases hRootN
    | call ix infos sg b a s body =>
      obtain ⟨hProg, ⟨mAcc, inputs, hIdx0, hMKey, hLoad, hNull⟩, _⟩ :=
        rootNullifierForMaster_some_inv hRootN
      refine ⟨t, ht, hComm, ix, infos, sg, b, a, s, body, mAcc, inputs,
        he, hProg, hIdx0, hMKey, hLoad, ?_⟩
      intro reqBytes sReq rv hEnc hs hDec
      have hLink := verifier_nullifier_eq_pool_nullifier
        inputs.request reqBytes sReq rv hEnc hs hDec
        (hCodecBridge _ reqBytes sReq rv hEnc hs hDec)
      have hMatch : (match inputs.request.«public» with
          | .PrivateTransfer q => q.nullifier | .Withdrawal q => q.nullifier) = n := by
        cases hP : inputs.request.«public» with
        | PrivateTransfer q => rw [hP] at hNull; exact Result.ok_injective hNull
        | Withdrawal q => rw [hP] at hNull; exact Result.ok_injective hNull
      exact hLink.trans hMatch
  · simp only [hComm] at hInT
    cases hInT

/-! ## 6. Helper Conversions & ONE Final Headline Theorem (F3 / Goal (d)) -/

private theorem thread21_to_sequence {es : List Execution21} {b a : PhysicalAccountState}
    (h : Thread21 es b a) :
    AspisSequenceInvariants.Multi.Sequence Execution21.pre Execution21.post es b a := by
  induction h with
  | nil _ => rfl
  | cons _ _ _ _ hPre _ ih => exact ⟨hPre, ih⟩

private theorem transactions13_to_sequence_multi
    (ts : List ObservedTransaction13) (before after : PhysicalAccountState)
    (h : Transactions13 ts before after) :
    AspisSequenceInvariants.Multi.Sequence
      (fun t : ObservedTransaction13 => t.1.before)
      (fun t : ObservedTransaction13 => t.1.after) ts before after := by
  induction ts generalizing before with
  | nil => exact h
  | cons t ts ih => exact ⟨h.1, ih t.1.after h.2⟩

/-- Helper discharging S1-pre, S1-post, and S2 for ANY top-level Pool root
`PoolRootEntrypoint7` by dispatching per-invocation `processAt7 env` into all
four real handlers (`initialize`, `checkpoint`, `deposit`, `terminal`) over BOTH
SPL Token and Native SOL. -/
private theorem pool_root_entrypoint_s1_s2
    (pool master token system : solana_pubkey.Pubkey)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
    (hPoolNeTok : pool ≠ token)
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes)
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
    (cellBytes : PoolCellBytes)
    (hBorrowCarried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (cellLamports : PoolCellLamports)
    (hLamportsCarried : PoolLamportsCarried cellLamports)
    (r : Execution21)
    (hSucc : r.RootSuccess)
    (hPR : PoolRootEntrypoint7 pool master cellBytes cellLamports createExecute
      unsigned signed verifier writePost lamportPost r) :
    (∀ n, rootNullifier pool r = some n →
      ¬ OccupiedMarker pool r.pre (markerKey pool master n) ∧
      OccupiedMarker pool r.post (markerKey pool master n)) ∧
    (∀ k, OccupiedMarker pool r.pre k → OccupiedMarker pool r.post k) := by
  cases hPR with
  | mk ix infos sg b a ok body env hEq hProg hEO hED hEL hCreateVis hMaster hProc hFaith =>
    subst hEq
    rcases processAt7_dispatch_faithful env pool infos ix.data.slice
        unsigned signed verifier writePost lamportPost _ hProc hFaith with
      ⟨rent, hInit, hInitFaith⟩ | ⟨rent, hChk, hChkFaith⟩ |
      ⟨rent, hDep, hDepFaith⟩ | ⟨slot, rent, hRent, hTerm, hTermFaith⟩
    · -- Handler 1: initialize (`AS8I`, SPL and Native)
      refine ⟨fun n hn => ?_, fun k hOcc => ?_⟩
      · rw [initialize_rootNullifier_none hInit] at hn; cases hn
      · exact (initialize_root_preserves_occupied_marker pool token system eqRow builders
          unsigned signed verifier writePost ownerRow writeFrame hPoolNeSys hPoolNeTok
          systemId tokenId infos ix.data.slice rent () () _ hEO cellBytes hBorrowCarried hED
          hInitFaith hSucc hInit k hOcc).1
    · -- Handler 2: checkpoint (`AS8C`)
      refine ⟨fun n hn => ?_, fun k hOcc => ?_⟩
      · have hNone := checkpoint_rootNullifier_none (sg := sg) (b := b) (a := a) (s := ok) (body := body)
          cellBytes hBorrowCarried hChk
        rw [hNone] at hn; cases hn
      · exact (checkpoint_root_preserves_occupied_marker pool system eqRow builders
          unsigned signed verifier writePost ownerRow writeFrame hPoolNeSys systemId
          infos ix.data.slice rent () () _ hEO cellBytes hBorrowCarried hED
          hChkFaith hSucc hChk k hOcc).1
    · -- Handler 3: deposit (`AS8D`, SPL and Native)
      refine ⟨fun n hn => ?_, fun k hOcc => ?_⟩
      · rw [deposit_rootNullifier_none hDep] at hn; cases hn
      · exact (deposit_root_preserves_occupied_marker pool token system eqRow builders
          unsigned signed verifier writePost ownerRow writeFrame hPoolNeSys hPoolNeTok
          systemId tokenId infos ix.data.slice rent () () _ hEO cellBytes hBorrowCarried hED
          hDepFaith hSucc hDep k hOcc).1
    · -- Handler 4: terminal (`ASQ8`, PrivateTransfer and Withdrawal, SPL and Native, with/without fee)
      have hMasterTerm : ∀ mAcc, Slice.index_usize infos 0#usize = .ok mAcc → mAcc.key = master := by
        obtain ⟨out32, hRun32⟩ := successful_run32_logged solana pool infos ix.data.slice slot rent () () hTerm
        obtain ⟨inputs, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hLoad, _⟩ :=
          run32_stages solana pool infos ix.data.slice slot rent () () out32 hRun32
        exact hMaster ⟨inputs, hLoad⟩
      refine ⟨fun n hn => ?_, fun k hOcc => ?_⟩
      · exact terminal_root_s1_facts eqRow bytesRow clone metas createExecute createBoundary
          unsigned signed createMeta allocateMeta assignMeta transferMeta
          unsignedFrame signedFrame createFrame VerifierAccepts response verifier
          verifierBoundary verifierFrame execute boundary frame writePost writeBoundary
          lamportPost lamportBoundary cellBytes hBorrowCarried cellLamports hLamportsCarried
          hProg hEO hED hEL (hCreateVis rent hRent) hMasterTerm hTerm hTermFaith hSucc n hn
      · exact terminal_root_preserves_occupied_marker32 pool token system eqRow clone metas
          builders unsigned signed verifier writePost lamportPost
          createExecute createBoundary createMeta allocateMeta assignMeta transferMeta unsignedFrame signedFrame createFrame
          (verifierInvocation VerifierAccepts response) verifierBoundary verifierFrame
          ownerRow writeFrame lamportBoundary hPoolNeSys hPoolNeTok systemId tokenId
          infos ix.data.slice slot rent () () _ hEO cellBytes hBorrowCarried hED
          cellLamports (fun _ acc lam _ hlam => hLamportsCarried acc lam hlam) hEL
          hTermFaith hSucc hTerm k hOcc

/-- **Cross-master marker preservation (ZERO new premises)**: ANY top-level Pool
root `PoolRootEntrypoint8` (regardless of which master `accounts[0]` addresses,
covering ALL four handlers `initialize`, `checkpoint`, `deposit`, `terminal`
over both SPL Token and Native SOL) preserves `OccupiedMarker pool` at EVERY
key `k` (in particular, every occupied nullifier marker of every other master
`m`). Requires NO `hMaster` and NO address-injectivity premise. -/
theorem pool_root_entrypoint8_preserves_occupied_marker
    (pool token system : solana_pubkey.Pubkey)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
    (hPoolNeTok : pool ≠ token)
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
    (writePost : WriteDataPostState)
    (writeFrame : AspisContracts.AccountWriteBoundary.poolFrame12 writePost)
    (lamportPost : AspisRefine.NativeSol.TransferLamportsPostState)
    (lamportBoundary : AspisContracts.AccountWriteBoundary.transferLamportsPoolFnV2 lamportPost)
    (ownerRow : PoolCpiOwnerWriteRow pool unsigned signed verifier)
    (cellBytes : PoolCellBytes)
    (hBorrowCarried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (cellLamports : PoolCellLamports)
    (hLamportsCarried : PoolLamportsCarried cellLamports)
    (r : Execution21)
    (hSucc : r.RootSuccess)
    (hPR : PoolRootEntrypoint8 pool cellBytes cellLamports createExecute
      unsigned signed verifier writePost lamportPost r) :
    ∀ k, OccupiedMarker pool r.pre k → OccupiedMarker pool r.post k := by
  cases hPR with
  | mk ix infos sg b a ok body env hEq hProg hEO hED hEL _ hProc hFaith =>
    subst hEq
    rcases processAt7_dispatch_faithful env pool infos ix.data.slice
        unsigned signed verifier writePost lamportPost _ hProc hFaith with
      ⟨rent, hInit, hInitFaith⟩ | ⟨rent, hChk, hChkFaith⟩ |
      ⟨rent, hDep, hDepFaith⟩ | ⟨slot, rent, _, hTerm, hTermFaith⟩
    · intro k hOcc
      exact (initialize_root_preserves_occupied_marker pool token system eqRow builders
        unsigned signed verifier writePost ownerRow writeFrame hPoolNeSys hPoolNeTok
        systemId tokenId infos ix.data.slice rent () () _ hEO cellBytes hBorrowCarried hED
        hInitFaith hSucc hInit k hOcc).1
    · intro k hOcc
      exact (checkpoint_root_preserves_occupied_marker pool system eqRow builders
        unsigned signed verifier writePost ownerRow writeFrame hPoolNeSys systemId
        infos ix.data.slice rent () () _ hEO cellBytes hBorrowCarried hED
        hChkFaith hSucc hChk k hOcc).1
    · intro k hOcc
      exact (deposit_root_preserves_occupied_marker pool token system eqRow builders
        unsigned signed verifier writePost ownerRow writeFrame hPoolNeSys hPoolNeTok
        systemId tokenId infos ix.data.slice rent () () _ hEO cellBytes hBorrowCarried hED
        hDepFaith hSucc hDep k hOcc).1
    · intro k hOcc
      exact terminal_root_preserves_occupied_marker32 pool token system eqRow clone metas
        builders unsigned signed verifier writePost lamportPost
        createExecute createBoundary createMeta allocateMeta assignMeta transferMeta
        unsignedFrame signedFrame createFrame
        (verifierInvocation VerifierAccepts response) verifierBoundary verifierFrame
        ownerRow writeFrame lamportBoundary hPoolNeSys hPoolNeTok systemId tokenId
        infos ix.data.slice slot rent () () _ hEO cellBytes hBorrowCarried hED
        cellLamports (fun _ acc lam _ hlam => hLamportsCarried acc lam hlam) hEL
        hTermFaith hSucc hTerm k hOcc

/-- **Per-master projection step (`pool_root_entrypoint8_project_master`)**:
Given ANY multi-master Pool root `PoolRootEntrypoint8 pool ... r` and ANY
master `m : solana_pubkey.Pubkey`:
1. If `rootNullifierForMaster pool m r = some n`, then `r` has `accounts[0].key = m`
   and satisfies the single-master `PoolRootEntrypoint7 pool m` premises via
   `PoolRootEntrypoint8.toSingleMaster`, discharging S1-pre and S1-post at
   `markerKey pool m n`.
2. Regardless of which master `r` addresses (whether `m` or any other master
   `m' ≠ m`), `r` preserves `OccupiedMarker pool` at every key `k` (with zero
   new premises). -/
theorem pool_root_entrypoint8_project_master
    (pool m token system : solana_pubkey.Pubkey)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
    (hPoolNeTok : pool ≠ token)
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes)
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
    (cellBytes : PoolCellBytes)
    (hBorrowCarried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (cellLamports : PoolCellLamports)
    (hLamportsCarried : PoolLamportsCarried cellLamports)
    (r : Execution21)
    (hSucc : r.RootSuccess)
    (hPR : PoolRootEntrypoint8 pool cellBytes cellLamports createExecute
      unsigned signed verifier writePost lamportPost r) :
    (∀ n, rootNullifierForMaster pool m r = some n →
      ¬ OccupiedMarker pool r.pre (markerKey pool m n) ∧
      OccupiedMarker pool r.post (markerKey pool m n)) ∧
    (∀ k, OccupiedMarker pool r.pre k → OccupiedMarker pool r.post k) := by
  refine ⟨?_, pool_root_entrypoint8_preserves_occupied_marker pool token system systemId tokenId
    hPoolNeSys hPoolNeTok eqRow clone metas builders createExecute createBoundary unsigned signed
    createMeta allocateMeta assignMeta transferMeta unsignedFrame signedFrame createFrame
    VerifierAccepts response verifier verifierBoundary verifierFrame writePost writeFrame
    lamportPost lamportBoundary ownerRow cellBytes hBorrowCarried cellLamports hLamportsCarried
    r hSucc hPR⟩
  intro n hn
  cases hPR with
  | mk ix infos sg b a ok body env hEq hProg hEO hED hEL hCreateVis hProc hFaith =>
    subst hEq
    obtain ⟨_, ⟨mAcc, _, hIdx0, hMKey, _, _⟩, hRootN⟩ := rootNullifierForMaster_some_inv hn
    have hSingle : PoolRootEntrypoint7 pool m cellBytes cellLamports createExecute
        unsigned signed verifier writePost lamportPost (.call ix infos sg b a ok body) :=
      PoolRootEntrypoint8.toSingleMaster
        (PoolRootEntrypoint8.mk ix infos sg b a ok body env rfl hProg hEO hED hEL hCreateVis hProc hFaith)
        (fun ix' infos' _ _ _ _ _ hCallEq _ mAcc' hIdx0' => by
          injection hCallEq with _ hInfosEq
          subst hInfosEq
          have hAccEq : mAcc' = mAcc := Result.ok_injective (hIdx0'.symm.trans hIdx0)
          rw [hAccEq, hMKey])
    exact (pool_root_entrypoint_s1_s2 pool m token system systemId tokenId
      hPoolNeSys hPoolNeTok eqRow bytesRow clone metas builders createExecute createBoundary
      unsigned signed createMeta allocateMeta assignMeta transferMeta
      unsignedFrame signedFrame createFrame VerifierAccepts response verifier
      verifierBoundary verifierFrame execute boundary frame writePost writeBoundary
      writeFrame lamportPost lamportBoundary ownerRow cellBytes hBorrowCarried
      cellLamports hLamportsCarried _ hSucc hSingle).1 n hRootN

/-- **MULTI-MASTER HEADLINE THEOREM (`pool_sequence_no_double_spend`, Pass 9)**:
Across ANY sequence `ts` of transactions threaded by `Transactions13` under
multi-master `TxClassDS8` (touching ANY number of masters — SPL Token and/or
Native SOL — with **NO `master` parameter and NO `hMaster` premise**):
1. **Per-master no-double-spend (by projection)**: For EVERY master
   `m : solana_pubkey.Pubkey`:
   - `(committedNullifiersForMaster pool m ts).Nodup` — no nullifier repeats
     under `m` across distinct committed transactions OR across multiple roots
     within the same transaction;
   - `SpentOccupied (Occupied pool) (markerKey pool m) (committedNullifiersForMaster pool m ts) after`
     — every nullifier committed under `m` has its marker `markerKey pool m n`
     occupied in `after`;
   - Every listed nullifier equals the verifier's decoded request nullifier for
     the same 388-byte request encoding (under `hCodecBridge`), witnessed by a
     committed Pool root whose `accounts[0].key = m`.
2. **Global `(master, nullifier)` uniqueness**:
   - `(committedMasterNullifiers pool ts).Nodup` — no `(master, nullifier)` pair
     repeats anywhere across `ts`, and every pair's marker `markerKey pool p.1 p.2`
     is occupied in `after`.

**Scope (Pass 9)**: **multi-master sequences** (single-master `hMaster` scope
removed; zero new premises added). No address-derivation
premise is used (marker preservation holds at every key). Supplementary address
disjointness and the cross-master note/asset binding analysis are in
`PoolMultiMasterFrame9.lean`. -/
theorem pool_sequence_no_double_spend
    (pool token system : solana_pubkey.Pubkey)
    (ts : List ObservedTransaction13)
    (before after : PhysicalAccountState)
    (hThread : Transactions13 ts before after)
    -- Deployment identities:
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
    (hPoolNeTok : pool ≠ token)
    -- Cross-program request codec agreement (proved on `archive wip/e2e`, not on `main 61abe449c8f`):
    (hCodecBridge : PoolVerifierCodecBridge)
    -- Adopted SDK / runtime rows:
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes)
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
    (cellBytes : PoolCellBytes)
    (hBorrowCarried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (cellLamports : PoolCellLamports)
    (hLamportsCarried : PoolLamportsCarried cellLamports)
    -- Unified multi-master transaction class (NO `master`, NO `hMaster`; carries
    -- per-root adopted EntryData, EntryLamports, TerminalCreationCopyVisible,
    -- adopted 9 Dec 2026 RuntimeFaithfulPool33 with conditions, adopted 9 Dec 2026
    -- RuntimePoolNestedOutcome15At7, and open premise hProc):
    (hClasses : ∀ t ∈ ts, TxClassDS8 pool cellBytes cellLamports createExecute
      unsigned signed verifier writePost lamportPost t) :
    (∀ m : solana_pubkey.Pubkey,
      (committedNullifiersForMaster pool m ts).Nodup ∧
      AspisSequenceInvariants.Multi.SpentOccupied (Occupied pool) (markerKey pool m)
        (committedNullifiersForMaster pool m ts) after ∧
      (∀ n ∈ committedNullifiersForMaster pool m ts,
        ∃ t ∈ ts, t.1.committed = true ∧
          ∃ ix infos sg b a s body, ∃ mAcc : solana_account_info.AccountInfo,
          ∃ inputs : pair_forest.TerminalInputsV1,
            Execution21.call ix infos sg b a s body ∈ t.1.instructions ∧
            ix.program_id = pool ∧
            Slice.index_usize infos 0#usize = .ok mAcc ∧
            mAcc.key = m ∧
            pair_forest.load_terminal_inputs_v1 pool infos ix.data.slice = .ok (.Ok inputs) ∧
            ∀ (reqBytes : Array U8 388#usize) (sReq : Slice U8)
              (rv : AspisX1.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1),
              AspisX2.aspis_statement.pool_v1.pair_forest_terminal.encode_pool_v1_pair_forest_terminal_request_v1
                inputs.request = .ok (.Ok reqBytes) →
              sReq.val = reqBytes.val →
              AspisX1.aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_request_v1
                sReq = .ok (.Ok rv) →
              (match rv.«public» with
               | .PrivateTransfer p => p.nullifier
               | .Withdrawal p => p.nullifier) = n)) ∧
    (committedMasterNullifiers pool ts).Nodup ∧
    (∀ p ∈ committedMasterNullifiers pool ts, Occupied pool after (markerKey pool p.1 p.2)) := by
  have hPerMaster : ∀ m : solana_pubkey.Pubkey,
      (committedNullifiersForMaster pool m ts).Nodup ∧
      AspisSequenceInvariants.Multi.SpentOccupied (Occupied pool) (markerKey pool m)
        (committedNullifiersForMaster pool m ts) after ∧
      (∀ n ∈ committedNullifiersForMaster pool m ts,
        ∃ t ∈ ts, t.1.committed = true ∧
          ∃ ix infos sg b a s body, ∃ mAcc : solana_account_info.AccountInfo,
          ∃ inputs : pair_forest.TerminalInputsV1,
            Execution21.call ix infos sg b a s body ∈ t.1.instructions ∧
            ix.program_id = pool ∧
            Slice.index_usize infos 0#usize = .ok mAcc ∧
            mAcc.key = m ∧
            pair_forest.load_terminal_inputs_v1 pool infos ix.data.slice = .ok (.Ok inputs) ∧
            ∀ (reqBytes : Array U8 388#usize) (sReq : Slice U8)
              (rv : AspisX1.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1),
              AspisX2.aspis_statement.pool_v1.pair_forest_terminal.encode_pool_v1_pair_forest_terminal_request_v1
                inputs.request = .ok (.Ok reqBytes) →
              sReq.val = reqBytes.val →
              AspisX1.aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_request_v1
                sReq = .ok (.Ok rv) →
              (match rv.«public» with
               | .PrivateTransfer p => p.nullifier
               | .Withdrawal p => p.nullifier) = n) := by
    intro m
    have hMain := no_double_spend_multi
      (fun t : ObservedTransaction13 => t.1.before)
      (fun t : ObservedTransaction13 => t.1.after)
      (fun t : ObservedTransaction13 => t.1.entry)
      (fun t : ObservedTransaction13 => t.1.tentative)
      (fun t : ObservedTransaction13 => t.1.committed)
      (fun t : ObservedTransaction13 => t.1.instructions)
      Execution21.pre Execution21.post
      (rootNullifierForMaster pool m) (OccupiedMarker pool) (markerKey pool m)
      ts before after
      (transactions13_to_sequence_multi ts before after hThread)
      -- Committed after = tentative:
      (fun t _ hComm => by simp [Transaction21.after, hComm])
      -- Committed preprocess preserves OccupiedMarker:
      (by
        intro t ht hComm k hOcc
        cases hClasses t ht with
        | failed _ _ hF _ => rw [hF] at hComm; cases hComm
        | committed sys _ hPre _ _ _ =>
          exact (occupiedMarker_iff_preprocess pool sys t.1 k hPre (hPoolNeSys sys hPre.1)).mp hOcc)
      -- Committed root-by-root Thread21:
      (by
        intro t ht hComm
        cases hClasses t ht with
        | failed _ _ hF _ => rw [hF] at hComm; cases hComm
        | committed _ _ _ hTh _ _ => exact thread21_to_sequence hTh)
      -- Root S1-pre (projected onto master `m`):
      (by
        intro t ht hComm r hr n hn
        cases hClasses t ht with
        | failed _ _ hF _ => rw [hF] at hComm; cases hComm
        | committed _ _ _ _ hAll hRoots =>
          cases hRoots r hr with
          | nonPoolRoot ix infos sg b a ok body hEq hNe _ _ _ =>
            subst hEq
            rw [nonPool_rootNullifierForMaster_none hNe] at hn; cases hn
          | poolRoot hPR =>
            exact ((pool_root_entrypoint8_project_master pool m token system systemId tokenId
              hPoolNeSys hPoolNeTok eqRow bytesRow clone metas builders createExecute createBoundary
              unsigned signed createMeta allocateMeta assignMeta transferMeta
              unsignedFrame signedFrame createFrame VerifierAccepts response verifier
              verifierBoundary verifierFrame execute boundary frame writePost writeBoundary
              writeFrame lamportPost lamportBoundary ownerRow cellBytes hBorrowCarried
              cellLamports hLamportsCarried r (hAll r hr) hPR).1 n hn).1)
      -- Root S1-post (projected onto master `m`):
      (by
        intro t ht hComm r hr n hn
        cases hClasses t ht with
        | failed _ _ hF _ => rw [hF] at hComm; cases hComm
        | committed _ _ _ _ hAll hRoots =>
          cases hRoots r hr with
          | nonPoolRoot ix infos sg b a ok body hEq hNe _ _ _ =>
            subst hEq
            rw [nonPool_rootNullifierForMaster_none hNe] at hn; cases hn
          | poolRoot hPR =>
            exact ((pool_root_entrypoint8_project_master pool m token system systemId tokenId
              hPoolNeSys hPoolNeTok eqRow bytesRow clone metas builders createExecute createBoundary
              unsigned signed createMeta allocateMeta assignMeta transferMeta
              unsignedFrame signedFrame createFrame VerifierAccepts response verifier
              verifierBoundary verifierFrame execute boundary frame writePost writeBoundary
              writeFrame lamportPost lamportBoundary ownerRow cellBytes hBorrowCarried
              cellLamports hLamportsCarried r (hAll r hr) hPR).1 n hn).2)
      -- Root S2 preservation (all masters + non-Pool roots preserve OccupiedMarker):
      (by
        intro t ht hComm r hr k hOcc
        cases hClasses t ht with
        | failed _ _ hF _ => rw [hF] at hComm; cases hComm
        | committed _ _ _ _ hAll hRoots =>
          cases hRoots r hr with
          | nonPoolRoot ix infos sg b a ok body hEq hNe hEp hAtom hGate =>
            subst hEq
            exact nonPool_root_preserves_occupiedMarker pool ix infos sg b a ok body
              hNe (hAll _ hr) hEp hAtom hGate k hOcc
          | poolRoot hPR =>
            exact pool_root_entrypoint8_preserves_occupied_marker pool token system systemId tokenId
              hPoolNeSys hPoolNeTok eqRow clone metas builders createExecute createBoundary
              unsigned signed createMeta allocateMeta assignMeta transferMeta
              unsignedFrame signedFrame createFrame VerifierAccepts response verifier
              verifierBoundary verifierFrame writePost writeFrame lamportPost lamportBoundary
              ownerRow cellBytes hBorrowCarried cellLamports hLamportsCarried
              r (hAll r hr) hPR k hOcc)
      -- S3 uncommitted rollback:
      (by
        intro t ht hFail k hOcc
        cases hClasses t ht with
        | failed sys hSys _ hRow =>
          exact failed_preserves_occupiedMarker pool sys t.1 hRow hFail (hPoolNeSys sys hSys) k hOcc
        | committed _ hC _ _ _ _ => rw [hC] at hFail; cases hFail)
    exact ⟨hMain.1, fun n hn => (hMain.2 n hn).1,
      committedNullifiersForMaster_verifier_link pool m ts hCodecBridge⟩
  refine ⟨hPerMaster, (committedMasterNullifiers_nodup_iff pool ts).mpr (fun m => (hPerMaster m).1), ?_⟩
  rintro ⟨m, n⟩ hMem
  exact (hPerMaster m).2.1 n (mem_committedNullifiersForMaster_iff.mpr hMem)

/-- **MULTI-MASTER F4 HEADLINE (`same_tx_double_spend_aborts`, Pass 9)**:
If a transaction `t` in multi-master `TxClassDS8` (NO `master` parameter, NO
`hMaster` premise) has a duplicate nullifier under ANY master `m`
(`∃ m, ¬ (txNullifiersForMaster pool m t).Nodup`), then by root-by-root
`Thread21` threading (projected onto `m`), root 2 sees the marker root 1
created and cannot succeed; hence `t.1.committed = false` and `t` rolls back
without clearing any occupied marker. -/
theorem same_tx_double_spend_aborts
    (pool token system : solana_pubkey.Pubkey)
    (t : ObservedTransaction13)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
    (hPoolNeTok : pool ≠ token)
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes)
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
    (cellBytes : PoolCellBytes)
    (hBorrowCarried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (cellLamports : PoolCellLamports)
    (hLamportsCarried : PoolLamportsCarried cellLamports)
    (hClass : TxClassDS8 pool cellBytes cellLamports createExecute
      unsigned signed verifier writePost lamportPost t)
    (hDup : ∃ m, ¬ (txNullifiersForMaster pool m t).Nodup) :
    t.1.committed = false ∧
    (∀ k, OccupiedMarker pool t.1.before k → OccupiedMarker pool t.1.after k) := by
  obtain ⟨m, hDupM⟩ := hDup
  have hUncomm : t.1.committed = false := by
    cases hClass with
    | failed _ _ hF _ => exact hF
    | committed _ hComm _ hTh hAll hRoots =>
      exfalso
      have hNodup := (roots_occupied_and_nodup Execution21.pre Execution21.post
        (rootNullifierForMaster pool m) (OccupiedMarker pool) (markerKey pool m)
        t.1.instructions t.1.entry t.1.tentative []
        (thread21_to_sequence hTh) (by intro n hn; cases hn)
        (by
          intro r hr n hn
          cases hRoots r hr with
          | nonPoolRoot ix infos sg b a ok body hEq hNe _ _ _ =>
            subst hEq; rw [nonPool_rootNullifierForMaster_none hNe] at hn; cases hn
          | poolRoot hPR =>
            exact ((pool_root_entrypoint8_project_master pool m token system systemId tokenId
              hPoolNeSys hPoolNeTok eqRow bytesRow clone metas builders createExecute createBoundary
              unsigned signed createMeta allocateMeta assignMeta transferMeta
              unsignedFrame signedFrame createFrame VerifierAccepts response verifier
              verifierBoundary verifierFrame execute boundary frame writePost writeBoundary
              writeFrame lamportPost lamportBoundary ownerRow cellBytes hBorrowCarried
              cellLamports hLamportsCarried r (hAll r hr) hPR).1 n hn).1)
        (by
          intro r hr n hn
          cases hRoots r hr with
          | nonPoolRoot ix infos sg b a ok body hEq hNe _ _ _ =>
            subst hEq; rw [nonPool_rootNullifierForMaster_none hNe] at hn; cases hn
          | poolRoot hPR =>
            exact ((pool_root_entrypoint8_project_master pool m token system systemId tokenId
              hPoolNeSys hPoolNeTok eqRow bytesRow clone metas builders createExecute createBoundary
              unsigned signed createMeta allocateMeta assignMeta transferMeta
              unsignedFrame signedFrame createFrame VerifierAccepts response verifier
              verifierBoundary verifierFrame execute boundary frame writePost writeBoundary
              writeFrame lamportPost lamportBoundary ownerRow cellBytes hBorrowCarried
              cellLamports hLamportsCarried r (hAll r hr) hPR).1 n hn).2)
        (by
          intro r hr k hOcc
          cases hRoots r hr with
          | nonPoolRoot ix infos sg b a ok body hEq hNe hEp hAtom hGate =>
            subst hEq
            exact nonPool_root_preserves_occupiedMarker pool ix infos sg b a ok body
              hNe (hAll _ hr) hEp hAtom hGate k hOcc
          | poolRoot hPR =>
            exact pool_root_entrypoint8_preserves_occupied_marker pool token system systemId tokenId
              hPoolNeSys hPoolNeTok eqRow clone metas builders createExecute createBoundary
              unsigned signed createMeta allocateMeta assignMeta transferMeta
              unsignedFrame signedFrame createFrame VerifierAccepts response verifier
              verifierBoundary verifierFrame writePost writeFrame lamportPost lamportBoundary
              ownerRow cellBytes hBorrowCarried cellLamports hLamportsCarried
              r (hAll r hr) hPR k hOcc)).2.1
      exact hDupM hNodup
  refine ⟨hUncomm, fun k hOcc => ?_⟩
  cases hClass with
  | failed sys hSys _ hRow =>
    exact failed_preserves_occupiedMarker pool sys t.1 hRow hUncomm (hPoolNeSys sys hSys) k hOcc
  | committed _ hC _ _ _ _ => rw [hC] at hUncomm; cases hUncomm

/-- Equivalent form of `same_tx_double_spend_aborts` stated directly on the
transaction's `(master, nullifier)` list `txMasterNullifiers pool t`. -/
theorem same_tx_master_double_spend_aborts
    (pool token system : solana_pubkey.Pubkey)
    (t : ObservedTransaction13)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
    (hPoolNeTok : pool ≠ token)
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes)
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
    (cellBytes : PoolCellBytes)
    (hBorrowCarried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (cellLamports : PoolCellLamports)
    (hLamportsCarried : PoolLamportsCarried cellLamports)
    (hClass : TxClassDS8 pool cellBytes cellLamports createExecute
      unsigned signed verifier writePost lamportPost t)
    (hDup : ¬ (txMasterNullifiers pool t).Nodup) :
    t.1.committed = false ∧
    (∀ k, OccupiedMarker pool t.1.before k → OccupiedMarker pool t.1.after k) := by
  have hEx : ∃ m, ¬ (txNullifiersForMaster pool m t).Nodup := by
    by_contra hAll
    apply hDup
    rw [txMasterNullifiers_nodup_iff]
    intro m
    by_contra hNot
    exact hAll ⟨m, hNot⟩
  exact same_tx_double_spend_aborts pool token system t systemId tokenId hPoolNeSys hPoolNeTok
    eqRow bytesRow clone metas builders createExecute createBoundary unsigned signed
    createMeta allocateMeta assignMeta transferMeta unsignedFrame signedFrame createFrame
    VerifierAccepts response verifier verifierBoundary verifierFrame execute boundary frame
    writePost writeBoundary writeFrame lamportPost lamportBoundary ownerRow cellBytes
    hBorrowCarried cellLamports hLamportsCarried hClass hEx

/-! ### Single-Master Specialization Corollaries (recovering Pass 8 headlines) -/

private theorem rootsNullifiers_single_master_eq
    (pool master : solana_pubkey.Pubkey)
    (cellBytes : PoolCellBytes) (cellLamports : PoolCellLamports)
    (createExecute : SignedCopyOneSemantics)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (lamportPost : AspisRefine.NativeSol.TransferLamportsPostState)
    (rs : List Execution21)
    (hRoots : ∀ e ∈ rs, RootClassDS4 pool master cellBytes cellLamports createExecute
      u s v w lamportPost e) :
    rootsNullifiers (rootNullifierForMaster pool master) rs =
      rootsNullifiers (rootNullifier pool) rs := by
  induction rs with
  | nil => rfl
  | cons r rest ih =>
    simp only [rootsNullifiers, List.filterMap_cons]
    have hHead : rootNullifierForMaster pool master r = rootNullifier pool r := by
      apply rootNullifierForMaster_eq_rootNullifier_of_single_master
      intro ix infos sg b a ok body hEq hProg hLoad mAcc hIdx0
      cases hRoots r List.mem_cons_self with
      | nonPoolRoot ix' _ _ _ _ _ _ hEq' hNe _ _ _ =>
        rw [hEq] at hEq'
        injection hEq' with hIxEq
        rw [← hIxEq] at hNe
        exact False.elim (hNe hProg)
      | poolRoot hPR =>
        cases hPR with
        | mk ix' infos' _ _ _ _ _ _ hEq' _ _ _ _ _ hM _ _ =>
          rw [hEq] at hEq'
          injection hEq' with hIxEq hInfosEq
          subst hIxEq; subst hInfosEq
          exact hM hLoad mAcc hIdx0
    unfold rootsNullifiers at ih
    rw [hHead, ih (fun e he => hRoots e (List.mem_cons_of_mem r he))]

private theorem committedNullifiers_single_master_eq
    (pool master : solana_pubkey.Pubkey)
    (cellBytes : PoolCellBytes) (cellLamports : PoolCellLamports)
    (createExecute : SignedCopyOneSemantics)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (lamportPost : AspisRefine.NativeSol.TransferLamportsPostState)
    (ts : List ObservedTransaction13)
    (hClasses : ∀ t ∈ ts, TxClassDS4 pool master cellBytes cellLamports createExecute
      u s v w lamportPost t) :
    committedNullifiersForMaster pool master ts = committedNullifiers pool ts := by
  induction ts with
  | nil => rfl
  | cons t rest ih =>
    unfold committedNullifiersForMaster committedNullifiers committedNullifiersMulti at ih ⊢
    rw [List.flatMap_cons, List.flatMap_cons]
    cases hC : t.1.committed with
    | false =>
      simp only [hC, Bool.false_eq_true, ↓reduceIte, List.nil_append]
      exact ih (fun u hu => hClasses u (List.mem_cons_of_mem t hu))
    | true =>
      simp only [hC, ↓reduceIte]
      have hHead : rootsNullifiers (rootNullifierForMaster pool master) t.1.instructions =
          rootsNullifiers (rootNullifier pool) t.1.instructions := by
        cases hClasses t List.mem_cons_self with
        | failed _ _ hF _ => rw [hF] at hC; cases hC
        | committed _ _ _ _ _ hRoots =>
          exact rootsNullifiers_single_master_eq pool master cellBytes cellLamports
            createExecute u s v w lamportPost t.1.instructions hRoots
      rw [hHead, ih (fun u hu => hClasses u (List.mem_cons_of_mem t hu))]

/-- Single-master specialization recovering the exact Pass 8 `pool_sequence_no_double_spend`
statement as a corollary of the Pass 9 multi-master headline. -/
theorem pool_sequence_no_double_spend_single_master
    (pool master token system : solana_pubkey.Pubkey)
    (ts : List ObservedTransaction13)
    (before after : PhysicalAccountState)
    (hThread : Transactions13 ts before after)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
    (hPoolNeTok : pool ≠ token)
    (hCodecBridge : PoolVerifierCodecBridge)
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes)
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
    (cellBytes : PoolCellBytes)
    (hBorrowCarried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (cellLamports : PoolCellLamports)
    (hLamportsCarried : PoolLamportsCarried cellLamports)
    (hClasses : ∀ t ∈ ts, TxClassDS4 pool master cellBytes cellLamports createExecute
      unsigned signed verifier writePost lamportPost t) :
    (committedNullifiers pool ts).Nodup ∧
    AspisSequenceInvariants.Multi.SpentOccupied (Occupied pool) (markerKey pool master)
      (committedNullifiers pool ts) after ∧
    (∀ n ∈ committedNullifiers pool ts,
      ∃ t ∈ ts, t.1.committed = true ∧
        ∃ ix infos sg b a s body, ∃ inputs : pair_forest.TerminalInputsV1,
          Execution21.call ix infos sg b a s body ∈ t.1.instructions ∧
          ix.program_id = pool ∧
          pair_forest.load_terminal_inputs_v1 pool infos ix.data.slice = .ok (.Ok inputs) ∧
          ∀ (reqBytes : Array U8 388#usize) (sReq : Slice U8)
            (rv : AspisX1.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1),
            AspisX2.aspis_statement.pool_v1.pair_forest_terminal.encode_pool_v1_pair_forest_terminal_request_v1
              inputs.request = .ok (.Ok reqBytes) →
            sReq.val = reqBytes.val →
            AspisX1.aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_request_v1
              sReq = .ok (.Ok rv) →
            (match rv.«public» with
             | .PrivateTransfer p => p.nullifier
             | .Withdrawal p => p.nullifier) = n) := by
  have hMulti := (pool_sequence_no_double_spend pool token system ts before after hThread
    systemId tokenId hPoolNeSys hPoolNeTok hCodecBridge eqRow bytesRow clone metas builders
    createExecute createBoundary unsigned signed createMeta allocateMeta assignMeta transferMeta
    unsignedFrame signedFrame createFrame VerifierAccepts response verifier verifierBoundary
    verifierFrame execute boundary frame writePost writeBoundary writeFrame lamportPost
    lamportBoundary ownerRow cellBytes hBorrowCarried cellLamports hLamportsCarried
    (fun t ht => (hClasses t ht).toMultiMaster)).1 master
  have hEq := committedNullifiers_single_master_eq pool master cellBytes cellLamports
    createExecute unsigned signed verifier writePost lamportPost ts hClasses
  rw [hEq] at hMulti
  refine ⟨hMulti.1, hMulti.2.1, committedNullifiers_verifier_link pool ts hCodecBridge⟩

/-- Single-master specialization recovering the exact Pass 8 `same_tx_double_spend_aborts`
statement as a corollary of the Pass 9 multi-master headline. -/
theorem same_tx_double_spend_aborts_single_master
    (pool master token system : solana_pubkey.Pubkey)
    (t : ObservedTransaction13)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
    (hPoolNeTok : pool ≠ token)
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes)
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
    (cellBytes : PoolCellBytes)
    (hBorrowCarried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (cellLamports : PoolCellLamports)
    (hLamportsCarried : PoolLamportsCarried cellLamports)
    (hClass : TxClassDS4 pool master cellBytes cellLamports createExecute
      unsigned signed verifier writePost lamportPost t)
    (hDup : ¬ (txNullifiers pool t).Nodup) :
    t.1.committed = false ∧
    (∀ k, OccupiedMarker pool t.1.before k → OccupiedMarker pool t.1.after k) := by
  cases hClass with
  | failed sys hSys hF hRow =>
    exact ⟨hF, fun k hOcc =>
      failed_preserves_occupiedMarker pool sys t.1 hRow hF (hPoolNeSys sys hSys) k hOcc⟩
  | committed sys hComm hPre hTh hSucc hRoots =>
    have hEq : txNullifiersForMaster pool master t = txNullifiers pool t :=
      rootsNullifiers_single_master_eq pool master cellBytes cellLamports
        createExecute unsigned signed verifier writePost lamportPost t.1.instructions hRoots
    have hDupM : ∃ m, ¬ (txNullifiersForMaster pool m t).Nodup := ⟨master, by rw [hEq]; exact hDup⟩
    exact same_tx_double_spend_aborts pool token system t systemId tokenId hPoolNeSys hPoolNeTok
      eqRow bytesRow clone metas builders createExecute createBoundary unsigned signed
      createMeta allocateMeta assignMeta transferMeta unsignedFrame signedFrame createFrame
      VerifierAccepts response verifier verifierBoundary verifierFrame execute boundary frame
      writePost writeBoundary writeFrame lamportPost lamportBoundary ownerRow cellBytes
      hBorrowCarried cellLamports hLamportsCarried
      (TxClassDS4.committed sys hComm hPre hTh hSucc hRoots).toMultiMaster hDupM

#print axioms rootNullifier_of_call
#print axioms load_terminal_has_master_account
#print axioms rootMasterNullifier_of_call
#print axioms rootNullifierForMaster_of_call
#print axioms rootNullifierForMaster_none_of_other_master
#print axioms committedMasterNullifiers_nodup_iff
#print axioms txMasterNullifiers_nodup_iff
#print axioms initialize_rootNullifier_none
#print axioms deposit_rootNullifier_none
#print axioms checkpoint_rootNullifier_none
#print axioms preparation_marker_key_eq_min
#print axioms terminal_root_s1_facts
#print axioms nested_pool_call_aborts
#print axioms tree_preserves_occupiedMarker
#print axioms nonPool_root_preserves_occupiedMarker
#print axioms committedNullifiers_verifier_link
#print axioms committedNullifiersForMaster_verifier_link
#print axioms PoolRootEntrypoint8.toSingleMaster
#print axioms pool_root_entrypoint8_preserves_occupied_marker
#print axioms pool_root_entrypoint8_project_master
#print axioms pool_sequence_no_double_spend
#print axioms same_tx_double_spend_aborts
#print axioms same_tx_master_double_spend_aborts
#print axioms pool_sequence_no_double_spend_single_master
#print axioms same_tx_double_spend_aborts_single_master

end AspisSequenceInvariants.PoolSeq4
end
