import E2EForestCarriedBorrow
import PoolInvocationEnv7
import PoolNativeLamportBounds32

/-!
# E2EPoolDispatch32 — Per-Invocation `RuntimeFaithfulPool33` Dispatch & `run32 → run30` Data/Owner Bridge

Third pass (`gm-e2ef16c`): replaces the frozen-environment `RuntimeFaithfulPool32` inline port
with the ADOPTED per-invocation `AspisContracts.RuntimeFaithfulPool33` and
`processTraceAt7_logged_writes_and_transfers_ok` from `proofs/sequence-invariants/PoolInvocationEnv7.lean`
(rebased to the 9 Dec 2026 pin from `archive codex/ds-inv-20261208 7f7ddd1594d` /
`archive wip/e2e-exh 019174f4bbc`), together with `PoolCombinedNative32`, `PoolDispatchAndInit6`,
and `PoolNativeLamportBounds32`.

Provides:
1. `WriteLogInBounds`, `WriteLogInBounds32`, and `PoolLamportsCarried` (re-exporting
   `AspisSequenceInvariants.NativeBounds32.PoolLamportsCarried`).
2. `processAt7_dispatch_faithful_f16`: from per-invocation `processAt7 env` and ADOPTED
   `AspisContracts.RuntimeFaithfulPool33 env`, proves exact 4-way dispatch into `initialize`,
   `checkpoint`, `deposit`, or `terminal` (SPL and Native SOL) with per-handler faithfulness
   AND attaches `processTraceAt7_logged_writes_and_transfers_ok` (every logged `.WRITE` and
   `.TRANSFER_LAMPORTS` entry succeeded with `Ok ()`). ZERO 0-argument `runtime_stack_height_v1`,
   `Clock.get`, or `Rent.get` constants!
3. Unconditional incompatibility of `initialize`, `deposit`, and `checkpoint` with
   `load_terminal_inputs_v1` (`initialize_load_terminal_ne`, `deposit_load_terminal_ne`,
   `checkpoint_load_terminal_ne`).
4. `run32_to_run30_data_owner`: lifts a 32-bit terminal execution (`run32`, `RuntimeFaithful32`,
   `WriteLogInBounds32`, adopted lamport/write/CPI-frame contracts) to `Combined30.run`,
   `WriteLogInBounds`, and `DataOwnerFaithfulTerminal` uniformly for SPL and Native SOL.

Zero `sorry`, zero `native_decide`, zero new axioms.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace AspisE2E.PoolDispatch32
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool AspisRefine.Payment
open AspisRefine.NativeSol AspisRefine.State AspisRefine.State.Log5 AspisRefine.State.Runtime6
open AspisRefine.State.MarkerFold33
open AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30 AspisRefine.Pool.Combined32
open AspisRefine.Pool.Faithful31 AspisRefine.Pool.Faithful32
open AspisRefine.Pool.InvocationEnv7
open AspisRefine.Pool.VaultConfig.Write6
open AspisRefine.TagFlag26
open AspisSequenceInvariants.NativeBounds32
open AspisE2E.ForestBase

attribute [local instance] Classical.propDecidable

local notation "solana" =>
  processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-- OPEN NAMED HYPOTHESIS (`WriteLogInBounds`, NOT adopted; per-root):
at every successful `.WRITE a start stop bytes (.Ok ())` in a committed Pool root's `Entry` log,
the target account copy's live byte length at that write step is at least `stop.val`. -/
def WriteLogInBounds {R : Type}
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState) :
    PhysicalAccountState → List (Entry R) → Prop
  | _, [] => True
  | st, e :: rest =>
      (match e with
       | .WRITE a _ stop _ (.Ok ()) => stop.val ≤ (st a.key).copied_data.deref.val.length
       | _ => True) ∧
      WriteLogInBounds u s v w (effect u s v w st e) rest

theorem writeLogInBounds_append {R : Type}
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (st : PhysicalAccountState) (l1 l2 : List (Entry R)) :
    WriteLogInBounds u s v w st (l1 ++ l2) ↔
    WriteLogInBounds u s v w st l1 ∧ WriteLogInBounds u s v w (fold u s v w st l1) l2 := by
  induction l1 generalizing st with
  | nil => simp [WriteLogInBounds, fold]
  | cons e rest ih =>
    simp only [List.cons_append, WriteLogInBounds]
    rw [ih (effect u s v w st e), and_assoc]
    rfl

/-- OPEN NAMED HYPOTHESIS (`WriteLogInBounds32`, NOT adopted; per-root):
extended `WriteLogInBounds` over `Entry32` / `effect32` logs produced by `processTraceAt7`. -/
def WriteLogInBounds32 {R : Type}
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (lp : TransferLamportsPostState) :
    PhysicalAccountState → List (Entry32 R) → Prop
  | _, [] => True
  | st, e :: rest =>
      (match e with
       | .WRITE a _ stop _ (.Ok ()) => stop.val ≤ (st a.key).copied_data.deref.val.length
       | _ => True) ∧
      WriteLogInBounds32 u s v w lp (effect32 u s v w lp st e) rest

theorem writeLogInBounds32_append {R : Type}
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState) (lp : TransferLamportsPostState)
    (st : PhysicalAccountState) (l1 l2 : List (Entry32 R)) :
    WriteLogInBounds32 u s v w lp st (l1 ++ l2) ↔
    WriteLogInBounds32 u s v w lp st l1 ∧ WriteLogInBounds32 u s v w lp (fold32 u s v w lp st l1) l2 := by
  induction l1 generalizing st with
  | nil => simp [WriteLogInBounds32, fold32]
  | cons e rest ih =>
    simp only [List.cons_append, WriteLogInBounds32]
    rw [ih (effect32 u s v w lp st e), and_assoc]
    rfl

theorem writeLogInBounds32_map_liftEntry30 {R : Type}
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState) (lp : TransferLamportsPostState)
    (st : PhysicalAccountState) (log30 : List (Entry R)) :
    WriteLogInBounds32 u s v w lp st (log30.map liftEntry30) ↔
    WriteLogInBounds u s v w st log30 := by
  induction log30 generalizing st with
  | nil => simp [WriteLogInBounds32, WriteLogInBounds]
  | cons e rest ih =>
    cases e with
    | pool c =>
      simp only [List.map_cons, liftEntry30, WriteLogInBounds32, WriteLogInBounds, effect32, effect]
      exact and_congr_right fun _ => ih _
    | verifier c =>
      cases c
      simp only [List.map_cons, liftEntry30, WriteLogInBounds32, WriteLogInBounds, effect32, effect]
      exact and_congr_right fun _ => ih _
    | WRITE a lo hi b ans =>
      cases ans with
      | Ok u0 =>
        cases u0
        simp only [List.map_cons, liftEntry30, WriteLogInBounds32, WriteLogInBounds, effect32, effect]
        exact and_congr_right fun _ => ih _
      | Err err =>
        simp only [List.map_cons, liftEntry30, WriteLogInBounds32, WriteLogInBounds, effect32, effect]
        exact and_congr_right fun _ => ih _

private theorem from_residual_ne_ok_d32 {T E F : Type}
    (inst : core.convert.From F E) (err : E) (v : T) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T inst
      (core.result.Result.Err err) ≠ .ok (.Ok v) := by
  intro h
  unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at h
  obtain ⟨_, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  cases Result.ok_injective h

private theorem proj_trace32_ok {R : Type}
    {t : Trace32 R ((core.result.Result Unit solana_program_error.ProgramError) × R)}
    {m : Result ((core.result.Result Unit solana_program_error.ProgramError) × R)}
    {rOut : R} {log : List (Entry32 R)}
    (hSim : Projects Prod.fst (t []) m)
    (hTr : t [] = .ok ((.Ok (), rOut), log)) :
    m = .ok (.Ok (), rOut) := by
  unfold Projects at hSim
  rw [hTr] at hSim
  simpa only [bind_ok] using hSim.symm

/-- **Per-invocation unified entrypoint dispatch + derived per-handler faithfulness + Ok lemma**:
Given ONLY per-invocation `processAt7 env program accounts data = .ok (.Ok ())` and ADOPTED
`AspisContracts.RuntimeFaithfulPool33 env`, proves that EXACTLY ONE of the four real handlers
(`initialize`, `checkpoint`, `deposit`, `terminal`) succeeded under `env`'s `Clock`/`Rent`,
derives its per-handler faithfulness, and attaches `processTraceAt7_logged_writes_and_transfers_ok`
(confirming every logged `.WRITE` and `.TRANSFER_LAMPORTS` entry succeeded with `Ok ()`).
ZERO 0-argument `runtime_stack_height_v1`, `Clock.get`, or `Rent.get` constants! -/
theorem processAt7_dispatch_faithful_f16
    (env : InvocationSyscalls7)
    (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (lamportPost : AspisRefine.NativeSol.TransferLamportsPostState)
    (root : Execution21)
    (hProc : processAt7 env program accounts data = .ok (.Ok ()))
    (hFaith : AspisContracts.RuntimeFaithfulPool33 env program accounts data u s v w lamportPost root) :
    (∃ rent log30,
      env.rent = .ok (.Ok rent) ∧
      initializeTrace solana program accounts data rent () [] = .ok ((.Ok (), ()), log30) ∧
      processTraceAt7 env program accounts data [] = .ok (.Ok (), log30.map liftEntry30) ∧
      pair_forest.process_pair_forest_initialize_with_runtime_v1 solana program accounts data rent () =
        .ok (.Ok (), ()) ∧
      FaithfulLogs6
        (fun l30 => ∃ outR, initializeTrace solana program accounts data rent () [] = .ok ((.Ok (), outR), l30))
        u s v w root ∧
      (∀ a start stop bytes ans,
        Entry32.WRITE a start stop bytes ans ∈ log30.map liftEntry30 →
        ans = .Ok () ∧ account_write.write_account_data_v1 a start stop bytes = .ok (.Ok ()))) ∨
    (∃ rent log30,
      env.rent = .ok (.Ok rent) ∧
      checkpointTrace solana program accounts data rent () [] = .ok ((.Ok (), ()), log30) ∧
      processTraceAt7 env program accounts data [] = .ok (.Ok (), log30.map liftEntry30) ∧
      pair_forest.process_pair_forest_checkpoint_with_runtime_v1 solana program accounts data rent () =
        .ok (.Ok (), ()) ∧
      FaithfulLogs6
        (fun l30 => ∃ outR, checkpointTrace solana program accounts data rent () [] = .ok ((.Ok (), outR), l30))
        u s v w root ∧
      (∀ a start stop bytes ans,
        Entry32.WRITE a start stop bytes ans ∈ log30.map liftEntry30 →
        ans = .Ok () ∧ account_write.write_account_data_v1 a start stop bytes = .ok (.Ok ()))) ∨
    (∃ rent log30,
      env.rent = .ok (.Ok rent) ∧
      depositTrace solana program accounts data rent () [] = .ok ((.Ok (), ()), log30) ∧
      processTraceAt7 env program accounts data [] = .ok (.Ok (), log30.map liftEntry30) ∧
      pair_forest.process_pair_forest_deposit_with_runtime_v1 solana program accounts data rent () =
        .ok (.Ok (), ()) ∧
      FaithfulLogs6
        (fun l30 => ∃ outR, depositTrace solana program accounts data rent () [] = .ok ((.Ok (), outR), l30))
        u s v w root ∧
      (∀ a start stop bytes ans,
        Entry32.WRITE a start stop bytes ans ∈ log30.map liftEntry30 →
        ans = .Ok () ∧ account_write.write_account_data_v1 a start stop bytes = .ok (.Ok ()))) ∨
    (∃ clock rent log32,
      env.clock = .ok (.Ok clock) ∧
      env.rent = .ok (.Ok rent) ∧
      run32 solana program accounts data clock.slot rent () [] = .ok ((.Ok (), ()), log32) ∧
      processTraceAt7 env program accounts data [] = .ok (.Ok (), log32) ∧
      pair_forest.process_pair_forest_terminal_v1 solana program accounts data clock.slot rent () =
        .ok (.Ok (), ()) ∧
      AspisContracts.RuntimeFaithful32 solana program accounts data clock.slot rent () u s v w lamportPost root ∧
      ((∀ a start stop bytes ans,
          Entry32.WRITE a start stop bytes ans ∈ log32 →
          ans = .Ok () ∧ account_write.write_account_data_v1 a start stop bytes = .ok (.Ok ())) ∧
       (∀ fromAcc toAcc amount ans,
          Entry32.TRANSFER_LAMPORTS fromAcc toAcc amount ans ∈ log32 →
          ans = .Ok () ∧ account_write.transfer_lamports_v1 fromAcc toAcc amount = .ok (.Ok ())))) := by
  obtain ⟨log, hTr⟩ := processAt7_success_logged env program accounts data hProc
  have hOkLog := processTraceAt7_logged_writes_and_transfers_ok env program accounts data log hTr
  cases processTraceAt7_cases env program accounts data log hTr with
  | init rent log30 hRent hInit hLogEq hInitProc =>
    left
    refine ⟨rent, log30, hRent, hInit, hLogEq ▸ hTr, hInitProc,
      fun hSucc log30' ⟨outR, hInit'⟩ => ?_, hLogEq ▸ hOkLog.1⟩
    have hSame : log30' = log30 := congrArg Prod.snd (Result.ok_injective (hInit'.symm.trans hInit))
    rw [hSame]
    have hEnd := hFaith hSucc log hTr
    unfold Endpoint32 at hEnd
    unfold Endpoint
    rw [hEnd, hLogEq, fold32_map_liftEntry30]
  | checkpoint rent log30 hRent hChk hLogEq hChkProc =>
    right; left
    refine ⟨rent, log30, hRent, hChk, hLogEq ▸ hTr, hChkProc,
      fun hSucc log30' ⟨outR, hChk'⟩ => ?_, hLogEq ▸ hOkLog.1⟩
    have hSame : log30' = log30 := congrArg Prod.snd (Result.ok_injective (hChk'.symm.trans hChk))
    rw [hSame]
    have hEnd := hFaith hSucc log hTr
    unfold Endpoint32 at hEnd
    unfold Endpoint
    rw [hEnd, hLogEq, fold32_map_liftEntry30]
  | deposit rent log30 hRent hDep hLogEq hDepProc =>
    right; right; left
    refine ⟨rent, log30, hRent, hDep, hLogEq ▸ hTr, hDepProc,
      fun hSucc log30' ⟨outR, hDep'⟩ => ?_, hLogEq ▸ hOkLog.1⟩
    have hSame : log30' = log30 := congrArg Prod.snd (Result.ok_injective (hDep'.symm.trans hDep))
    rw [hSame]
    have hEnd := hFaith hSucc log hTr
    unfold Endpoint32 at hEnd
    unfold Endpoint
    rw [hEnd, hLogEq, fold32_map_liftEntry30]
  | terminal clock rent hClock hRent hRun hTermProc =>
    right; right; right
    refine ⟨clock, rent, log, hClock, hRent, hRun, hTr, hTermProc,
      fun hSucc after' log' hRun' => ?_, hOkLog⟩
    have hSame : log' = log := congrArg Prod.snd (Result.ok_injective (hRun'.symm.trans hRun))
    rw [hSame]
    exact hFaith hSucc log hTr

/-! ### 3.3 `initialize`, `deposit`, and `checkpoint` Never Satisfy `load_terminal_inputs_v1` -/

private theorem slice_index_usize_5_iff_d32 (s : Slice U8) (v : U8) :
    Slice.index_usize s 5#usize = .ok v ↔ s.val[5]? = some v := by
  simp only [Slice.index_usize]
  cases h : s[(5#usize)]? with
  | none =>
    have h' : s.val[5]? = none := h
    simp [h']
  | some x =>
    have h' : s.val[5]? = some x := h
    simp [h', Result.ok.injEq]

/-- Any byte `b ∉ {1#u8, 2#u8}` fails `transition_kind`. -/
private theorem transition_kind_ok_iff (b : U8)
    (k : aspis_statement.pool_v1.historical_anchor.PoolV1TransitionKind)
    (h : aspis_statement.pool_v1.pair_forest_terminal.transition_kind b = .ok (.Ok k)) :
    b = 1#u8 ∨ b = 2#u8 := by
  unfold aspis_statement.pool_v1.pair_forest_terminal.transition_kind at h
  simp only [Std.U8.wrapping_add, UScalar.cast, lift, bind_ok] at h
  split at h
  · rename_i h1
    left
    exact h1.trans (by decide)
  · split at h
    · rename_i h2
      right
      exact h2.trans (by decide)
    · cases Result.ok_injective h

private theorem terminal_req_bytes_val (i : Usize)
    (h : aspis_statement.pool_v1.pair_forest_terminal.POOL_V1_PAIR_FOREST_TERMINAL_REQUEST_BYTES = .ok i) :
    i.val = 388 := by
  unfold aspis_statement.pool_v1.pair_forest_terminal.POOL_V1_PAIR_FOREST_TERMINAL_REQUEST_BYTES
    aspis_statement.pool_v1.payment_relation.POOL_V1_PAYMENT_STATEMENT_BYTES at h
  obtain ⟨a, ha, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  obtain ⟨b, hb, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  have haV : a.val = 96 := by
    obtain ⟨v, hv, he⟩ := AspisRefine.PoolHash1.spec_result (Usize.mul_spec (x := 3#usize) (y := 32#usize) (by scalar_tac))
    have := Result.ok_injective (ha.symm.trans hv); subst this; simpa using he
  have hbV : b.val = 104 := by
    obtain ⟨v, hv, he⟩ := AspisRefine.PoolHash1.spec_result (Usize.add_spec (x := 8#usize) (y := a) (by scalar_tac))
    have := Result.ok_injective (hb.symm.trans hv); subst this; simpa [haV] using he
  obtain ⟨v, hv, he⟩ := AspisRefine.PoolHash1.spec_result (Usize.add_spec (x := b) (y := 284#usize) (by scalar_tac))
  have := Result.ok_injective (h.symm.trans hv); subst this; simpa [hbV] using he

/-- Every successful `load_terminal_inputs_v1` requires byte 5 of `data` to be `1#u8` or `2#u8`
AND `data.val.length ≥ 388` (zero SDK rows). -/
theorem load_terminal_byte5_and_len
    (pool : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (inputs : pair_forest.TerminalInputsV1)
    (hLoad : pair_forest.load_terminal_inputs_v1 pool accounts data = .ok (.Ok inputs)) :
    (Slice.index_usize data 5#usize = .ok 1#u8 ∨ Slice.index_usize data 5#usize = .ok 2#u8) ∧
    388 ≤ data.val.length := by
  unfold pair_forest.load_terminal_inputs_v1 at hLoad
  obtain ⟨r, hr, hLoad⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hLoad
  cases r with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hLoad
    exact absurd hLoad (from_residual_ne_ok_d32 _ _ _)
  | Ok p =>
    rcases p with ⟨reqBytes, hints⟩
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hLoad
    obtain ⟨r1, hr1, hLoad⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hLoad
    cases r1 with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hLoad
      exact absurd hLoad (from_residual_ne_ok_d32 _ _ _)
    | Ok req =>
      have hDec := box_request26 reqBytes req hr1
      have hPre := split_prefix26 data reqBytes hints hr
      unfold aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_request_v1 at hDec
      obtain ⟨i1, hi1, hDec⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hDec
      have hi1Val : i1.val = 388 := terminal_req_bytes_val i1 hi1
      by_cases h1 : (Slice.len reqBytes != i1) = true
      · simp only [h1, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at hDec
      · simp only [h1, ↓reduceIte] at hDec
        have hReqLen : reqBytes.val.length = 388 := by
          have hEq : Slice.len reqBytes = i1 := by
            by_contra hne; exact h1 (by simp [bne_iff_ne, hne])
          have hv := congrArg UScalar.val hEq
          rw [hi1Val] at hv
          simpa [Slice.len] using hv
        have hDataGe : 388 ≤ data.val.length := by
          have hLe : reqBytes.val.length ≤ data.val.length := by
            simpa [List.length_take] using congrArg List.length hPre
          omega
        obtain ⟨s, _, hDec⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hDec
        obtain ⟨sMag, _, hDec⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hDec
        obtain ⟨b, _, hDec⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hDec
        by_cases h2 : b = true
        · simp only [h2, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at hDec
        · simp only [h2, ↓reduceIte] at hDec
          obtain ⟨i2, _, hDec⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hDec
          by_cases h3 : (i2 != aspis_statement.pool_v1.pair_forest_terminal.POOL_V1_PAIR_FOREST_TERMINAL_VERSION) = true
          · simp only [h3, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at hDec
          · simp only [h3, ↓reduceIte] at hDec
            obtain ⟨b5, hb5, hDec⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hDec
            obtain ⟨rk, hrk, hDec⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hDec
            cases rk with
            | Err e =>
              simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hDec
              exact absurd hDec (from_residual_ne_ok_d32 _ _ _)
            | Ok k =>
              have h12 := transition_kind_ok_iff b5 k hrk
              have hReqGet : reqBytes.val[5]? = some b5 := (slice_index_usize_5_iff_d32 reqBytes b5).mp hb5
              have hDataGet : data.val[5]? = some b5 := by
                rw [hPre, List.getElem?_take_of_lt (by omega)] at hReqGet
                exact hReqGet
              have hData5 : Slice.index_usize data 5#usize = .ok b5 :=
                (slice_index_usize_5_iff_d32 data b5).mpr hDataGet
              refine ⟨?_, hDataGe⟩
              rcases h12 with rfl | rfl
              · exact Or.inl hData5
              · exact Or.inr hData5

/-- A successful `decode_pair_forest_initialize_instruction_v1` requires byte 5 to be `8#u8`. -/
theorem initialize_decode_byte5_eight
    (bytes : Slice U8) (init : state.PoolInitializationV1)
    (h : pair_forest.decode_pair_forest_initialize_instruction_v1 bytes = .ok (.Ok init)) :
    Slice.index_usize bytes 5#usize = .ok 8#u8 := by
  unfold pair_forest.decode_pair_forest_initialize_instruction_v1 at h
  by_cases h1 : (Slice.len bytes != instruction.POOL_V1_INITIALIZE_INSTRUCTION_BYTES) = true
  · simp only [h1, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at h
  · simp only [h1, ↓reduceIte] at h
    obtain ⟨s, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
    obtain ⟨sMag, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
    obtain ⟨b, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
    by_cases h2 : b = true
    · simp only [h2, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at h
    · simp only [h2, ↓reduceIte] at h
      obtain ⟨i1, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
      by_cases h3 : (i1 != instruction.POOL_V1_INSTRUCTION_VERSION) = true
      · simp only [h3, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at h
      · simp only [h3, ↓reduceIte] at h
        obtain ⟨i2, hi2, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
        obtain ⟨i3, hi3, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
        have hi3Eq : i3 = 8#u8 := by
          have hLane : aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_COUNT = 8#usize := by
            unfold aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_COUNT; rfl
          rw [hLane] at hi3
          have hCast : lift (UScalar.cast .U8 8#usize) = .ok 8#u8 := by
            simp only [lift, UScalar.cast, Result.ok.injEq]
            apply UScalar.eq_of_val_eq; simp [UScalar.val]
          exact Result.ok_injective (hi3.symm.trans hCast)
        subst hi3Eq
        by_cases h4 : (i2 != 8#u8) = true
        · simp only [h4, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at h
        · have hEq : i2 = 8#u8 := by
            by_contra hne; exact h4 (by simp [bne_iff_ne, hne])
          rw [hEq] at hi2; exact hi2

/-- A successful `process_pair_forest_initialize_with_runtime_v1` (SPL or Native) cannot satisfy
`load_terminal_inputs_v1` (zero SDK rows). -/
theorem initialize_load_terminal_ne {R : Type}
    (inst : processor.PoolCpiRuntimeV1 R)
    (pool : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (rent : solana_rent.Rent) (rt rtOut : R)
    (hInit : pair_forest.process_pair_forest_initialize_with_runtime_v1 inst pool accounts data rent rt =
      .ok (.Ok (), rtOut))
    (inputs : pair_forest.TerminalInputsV1) :
    pair_forest.load_terminal_inputs_v1 pool accounts data ≠ .ok (.Ok inputs) := by
  have h5 : Slice.index_usize data 5#usize = .ok 8#u8 := by
    unfold pair_forest.process_pair_forest_initialize_with_runtime_v1 at hInit
    obtain ⟨isNat, _, hInit⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hInit
    cases isNat with
    | true =>
      simp only [↓reduceIte] at hInit
      obtain ⟨r, hr, hInit⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hInit
      obtain ⟨cf, hcf, hInit⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hInit
      cases r with
      | Err e =>
        have hcfEq : cf = .Break (.Err e) := Result.ok_injective hcf.symm; subst cf
        obtain ⟨r1, hr1, hInit⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hInit
        have hOk : r1 = .Ok () := congrArg Prod.fst (Result.ok_injective hInit); subst hOk
        exact absurd hr1 (from_residual_ne_ok_d32 _ _ _)
      | Ok _ =>
        unfold pair_forest.decode_forest_initialization_box_v1 at hr
        obtain ⟨r0, hr0, hr⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hr
        obtain ⟨cf0, hcf0, hr⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hr
        cases r0 with
        | Err e =>
          have hcf0Eq : cf0 = .Break (.Err e) := Result.ok_injective hcf0.symm; subst cf0
          exact absurd hr (from_residual_ne_ok_d32 _ _ _)
        | Ok v => exact initialize_decode_byte5_eight data v hr0
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hInit
      obtain ⟨r, _, hInit⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hInit
      obtain ⟨cf, hcf, hInit⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hInit
      cases r with
      | Err e =>
        have hcfEq : cf = .Break (.Err e) := Result.ok_injective hcf.symm; subst cf
        obtain ⟨r1, hr1, hInit⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hInit
        have hOk : r1 = .Ok () := congrArg Prod.fst (Result.ok_injective hInit); subst hOk
        exact absurd hr1 (from_residual_ne_ok_d32 _ _ _)
      | Ok _ =>
        have hcfEq : cf = .Continue () := Result.ok_injective hcf.symm; subst cf
        obtain ⟨r1, _, hInit⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hInit
        obtain ⟨cf1, hcf1, hInit⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hInit
        cases r1 with
        | Err e =>
          have hcf1Eq : cf1 = .Break (.Err e) := Result.ok_injective hcf1.symm; subst cf1
          obtain ⟨r2, hr2, hInit⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hInit
          have hOk : r2 = .Ok () := congrArg Prod.fst (Result.ok_injective hInit); subst hOk
          exact absurd hr2 (from_residual_ne_ok_d32 _ _ _)
        | Ok _ =>
          have hcf1Eq : cf1 = .Continue () := Result.ok_injective hcf1.symm; subst cf1
          obtain ⟨r2, hr2, hInit⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hInit
          obtain ⟨cf2, hcf2, hInit⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hInit
          cases r2 with
          | Err e =>
            have hcf2Eq : cf2 = .Break (.Err e) := Result.ok_injective hcf2.symm; subst cf2
            obtain ⟨r3, hr3, hInit⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hInit
            have hOk : r3 = .Ok () := congrArg Prod.fst (Result.ok_injective hInit); subst hOk
            exact absurd hr3 (from_residual_ne_ok_d32 _ _ _)
          | Ok _ =>
            unfold pair_forest.decode_forest_initialization_box_v1 at hr2
            obtain ⟨r0, hr0, hr2⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hr2
            obtain ⟨cf0, hcf0, hr2⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hr2
            cases r0 with
            | Err e =>
              have hcf0Eq : cf0 = .Break (.Err e) := Result.ok_injective hcf0.symm; subst cf0
              exact absurd hr2 (from_residual_ne_ok_d32 _ _ _)
            | Ok v => exact initialize_decode_byte5_eight data v hr0
  intro hLoad
  obtain ⟨h12, _⟩ := load_terminal_byte5_and_len pool accounts data inputs hLoad
  rcases h12 with h1 | h2
  · have hEq : (8#u8 : U8) = 1#u8 := Result.ok_injective (h5.symm.trans h1)
    exact absurd (congrArg UScalar.val hEq) (by decide)
  · have hEq : (8#u8 : U8) = 2#u8 := Result.ok_injective (h5.symm.trans h2)
    exact absurd (congrArg UScalar.val hEq) (by decide)

/-- A successful `process_pair_forest_deposit_with_runtime_v1` (SPL or Native) has byte 5 = `0#u8`,
so it can NEVER satisfy `load_terminal_inputs_v1` (zero SDK rows). -/
theorem deposit_load_terminal_ne {R : Type}
    (inst : processor.PoolCpiRuntimeV1 R)
    (pool : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (rent : solana_rent.Rent) (rt rtOut : R)
    (hDep : pair_forest.process_pair_forest_deposit_with_runtime_v1 inst pool accounts data rent rt =
      .ok (.Ok (), rtOut))
    (inputs : pair_forest.TerminalInputsV1) :
    pair_forest.load_terminal_inputs_v1 pool accounts data ≠ .ok (.Ok inputs) := by
  have h5 : Slice.index_usize data 5#usize = .ok 0#u8 := by
    unfold pair_forest.process_pair_forest_deposit_with_runtime_v1 at hDep
    obtain ⟨rLoad, hrLoad, hDep⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hDep
    cases rLoad with
    | Err e =>
      have hOk : core.result.Result.Err e = core.result.Result.Ok () :=
        congrArg Prod.fst (Result.ok_injective hDep)
      cases hOk
    | Ok depIn =>
      unfold pair_forest.load_deposit_inputs_v1 at hrLoad
      obtain ⟨r0, hr0, hrLoad⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hrLoad
      obtain ⟨r1, hr1, hrLoad⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hrLoad
      obtain ⟨cf, hcf, hrLoad⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hrLoad
      cases r0 with
      | Err e =>
        have hr1Eq : ∃ e', r1 = core.result.Result.Err e' := by
          unfold core.result.Result.map_err at hr1
          obtain ⟨e', _, hEq⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hr1
          exact ⟨e', Result.ok_injective hEq.symm⟩
        obtain ⟨e', rfl⟩ := hr1Eq
        have hcfEq : cf = .Break (.Err e') := Result.ok_injective hcf.symm; subst cf
        exact absurd hrLoad (from_residual_ne_ok_d32 _ _ _)
      | Ok req =>
        unfold pair_forest.decode_pair_forest_deposit_instruction_v1 at hr0
        unfold deposit_transport.decode_deposit_instruction_with_magic_v1 at hr0
        by_cases hLo : Slice.len data < deposit_transport.POOL_V1_DEPOSIT_INSTRUCTION_HEADER_BYTES
        · simp only [hLo, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at hr0
        · simp only [hLo, ↓reduceIte] at hr0
          obtain ⟨iMax, _, hr0⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hr0
          by_cases hHi : Slice.len data > iMax
          · simp only [hHi, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at hr0
          · simp only [hHi, ↓reduceIte] at hr0
            obtain ⟨s0, _, hr0⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hr0
            obtain ⟨sMag, _, hr0⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hr0
            obtain ⟨b0, _, hr0⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hr0
            by_cases hb0 : b0 = true
            · simp only [hb0, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at hr0
            · simp only [hb0, ↓reduceIte] at hr0
              obtain ⟨i4, _, hr0⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hr0
              by_cases hi4 : (i4 != deposit_transport.POOL_V1_DEPOSIT_INSTRUCTION_VERSION) = true
              · simp only [hi4, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at hr0
              · simp only [hi4, ↓reduceIte] at hr0
                obtain ⟨i5, hi5, hr0⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hr0
                by_cases hi5Ne : (i5 != 0#u8) = true
                · simp only [hi5Ne, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at hr0
                · have hEq0 : i5 = 0#u8 := by
                    by_contra hne; exact hi5Ne (by simp [bne_iff_ne, hne])
                  rw [hEq0] at hi5; exact hi5
  intro hLoad
  obtain ⟨h12, _⟩ := load_terminal_byte5_and_len pool accounts data inputs hLoad
  rcases h12 with h1 | h2
  · have hEq : (0#u8 : U8) = 1#u8 := Result.ok_injective (h5.symm.trans h1)
    exact absurd (congrArg UScalar.val hEq) (by decide)
  · have hEq : (0#u8 : U8) = 2#u8 := Result.ok_injective (h5.symm.trans h2)
    exact absurd (congrArg UScalar.val hEq) (by decide)

/-- A successful `process_pair_forest_checkpoint_with_runtime_v1` requires `data.val.length = 8`,
so it can NEVER satisfy `load_terminal_inputs_v1` (which requires `388 ≤ data.val.length`). -/
theorem checkpoint_load_terminal_ne {R : Type}
    (inst : processor.PoolCpiRuntimeV1 R)
    (pool : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (rent : solana_rent.Rent) (rt rtOut : R)
    (hCk : pair_forest.process_pair_forest_checkpoint_with_runtime_v1 inst pool accounts data rent rt =
      .ok (.Ok (), rtOut))
    (inputs : pair_forest.TerminalInputsV1) :
    pair_forest.load_terminal_inputs_v1 pool accounts data ≠ .ok (.Ok inputs) := by
  have hLen8 : data.val.length = 8 := by
    unfold pair_forest.process_pair_forest_checkpoint_with_runtime_v1 at hCk
    obtain ⟨r0, hr0, hCk⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hCk
    obtain ⟨cf, hcf, hCk⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hCk
    cases r0 with
    | Err e =>
      have hcfEq : cf = .Break (.Err e) := Result.ok_injective hcf.symm; subst cf
      obtain ⟨r1, hr1, hCk⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hCk
      have hOk : r1 = .Ok () := congrArg Prod.fst (Result.ok_injective hCk); subst hOk
      exact absurd hr1 (from_residual_ne_ok_d32 _ _ _)
    | Ok _ =>
      unfold pair_forest.decode_pair_forest_checkpoint_instruction_v1 at hr0
      obtain ⟨arr, harr, hr0⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hr0
      obtain ⟨s, hs, hr0⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hr0
      obtain ⟨b, hb, hr0⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hr0
      by_cases hbt : b = true
      · simp only [hbt, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at hr0
      · have hbf : b = false := Bool.eq_false_iff.mpr hbt
        subst hbf
        change (do let beq ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 data s; Result.ok (!beq)) =
          .ok false at hb
        obtain ⟨beq, hbeq, hnot⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hb
        have hbeqTrue : beq = true := by
          cases beq with
          | true => rfl
          | false => simp at hnot
        subst hbeqTrue
        have hSpec := core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 data s
          (by intro x y; simp)
        rw [hbeq] at hSpec
        have hDataEqS : data = s := (of_decide_eq_true (by simpa using hSpec))
        have hSLen : s.val.length = 8 := by
          have hS : s = Array.to_slice arr := by
            unfold core.array.Array.index core.ops.index.IndexSlice at hs
            simp only [core.slice.index.SliceIndexRangeFullSlice, bind_ok] at hs
            exact (Result.ok_injective hs).symm
          rw [hS]
          have := arr.property
          simpa [Array.to_slice, Slice.val, Slice.from, Data.ListN.ListN.from_to_inverse] using this
        rw [hDataEqS]; exact hSLen
  intro hLoad
  obtain ⟨_, hGe⟩ := load_terminal_byte5_and_len pool accounts data inputs hLoad
  omega

/-! ### 3.4 Exact Bridge: `run32` + `RuntimeFaithful32` + `WriteLogInBounds32` → `run` + `DataOwnerFaithfulTerminal` + `WriteLogInBounds` -/

private theorem usize_wrapping_add_small_val_d32 (a b : Usize) (ha : a.val ≤ 12) (hb : b.val ≤ 2) :
    (Std.Usize.wrapping_add a b).val = a.val + b.val := by
  have hbits : 32 ≤ System.Platform.numBits := by
    rcases System.Platform.numBits_eq with h | h <;> omega
  have hlt : a.val + b.val < 2 ^ System.Platform.numBits := by
    have hpow : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := Nat.pow_le_pow_right (by decide) hbits
    omega
  change (a.val + b.val) % 2 ^ System.Platform.numBits = a.val + b.val
  exact Nat.mod_eq_of_lt hlt

private theorem load_terminal_withdrawal_of_native_plan_d32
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

/-- Every entry emitted by `terminalWrites ... []` is a `.WRITE` entry. -/
private theorem terminalWrites_only_writes {R : Type}
    (accounts : Slice solana_account_info.AccountInfo)
    (layout : pair_forest.PairForestSpendLayoutV1)
    (lane : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1)
    (verified : pair_forest.TerminalVerifiedV1) (image : Array U8 208#usize)
    (created : Option Usize) (wLog : List (Entry R))
    (h : terminalWrites accounts layout lane verified image created [] = .ok (.Ok (), wLog)) :
    ∀ e ∈ wLog, ∃ a start stop bytes, e = .WRITE a start stop bytes (.Ok ()) ∧
      start.val ≤ stop.val ∧ stop.val - start.val = bytes.val.length ∧
      account_write.write_account_data_v1 a start stop bytes = .ok (.Ok ()) := by
  have hRanges := terminal_log_ranges accounts layout lane verified image created [] wLog h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hMemW⟩ := hRanges
  have hAllW : ∀ e ∈ wLog, ∃ a start stop bytes ans, e = .WRITE a start stop bytes ans := by
    have hPage : ∀ (page : solana_account_info.AccountInfo) (pw : pair_forest.RootPageWriteV1)
        (init out : List (Entry R)),
        rootWrites page pw init = .ok (.Ok (), out) →
        ∀ e ∈ out, e ∈ init ∨ ∃ a start stop bytes ans, e = .WRITE a start stop bytes ans := by
      intro page pw init out hp
      cases pw <;> unfold rootWrites write emit at hp
      all_goals simp only [Aeneas.Std.lift, bind_ok] at hp
      all_goals trace_steps hp
      all_goals
        try casesm* Unit
        have he := Result.ok_injective hp
        cases he
        simp only [List.append_assoc] at *
        intro e hm
        simp only [List.mem_append, List.mem_singleton] at hm
        rcases hm with hOld | hNew
        · exact Or.inl hOld
        · right
          first
          | exact ⟨_, _, _, _, _, hNew⟩
          | (rcases hNew with h1 | h2
             · exact ⟨_, _, _, _, _, h1⟩
             · exact ⟨_, _, _, _, _, h2⟩)
    unfold terminalWrites write emit at h
    simp only [bind_ok, pair_forest_dispatch.AuthenticatedPairForestResultV1.impl.value] at h
    trace_steps h
    all_goals
      have he := Result.ok_injective h
      try casesm* _ × _
      cases he
      try casesm* Unit
      intro e hm
      simp only [List.mem_append, List.mem_singleton] at hm
      rcases hm with hPrior | hMk
      · rcases hPage _ _ _ _ (by assumption) e hPrior with hBefore | hPw
        · simp only [List.mem_append, List.mem_singleton, List.not_mem_nil, false_or] at hBefore
          exact ⟨_, _, _, _, _, hBefore⟩
        · exact hPw
      · exact ⟨_, _, _, _, _, hMk⟩
  intro e he
  obtain ⟨a, start, stop, bytes, ans, rfl⟩ := hAllW e he
  rcases hMemW a start stop bytes ans he with hNil | ⟨hChk, rfl, hWr⟩
  · cases hNil
  · rcases hChk with ⟨_, h1, h2, _⟩ | ⟨_, h1, h2, _⟩ | ⟨_, h1, h2, _⟩
    · exact ⟨a, start, stop, bytes, rfl, h1, h2, hWr⟩
    · exact ⟨a, start, stop, bytes, rfl, h1, h2, hWr⟩
    · exact ⟨a, start, stop, bytes, rfl, h1, h2, hWr⟩

/-- Two states with identical `(copied_owner, copied_data)` at every key preserve that agreement
AND `WriteLogInBounds` across any sequence of valid `.WRITE` entries (via adopted `poolWriteData`). -/
private theorem write_only_log_preserves_data_owner_eq {R : Type}
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (writeData : AspisContracts.AccountWriteBoundary.poolWriteData w)
    (wLog : List (Entry R))
    (hValid : ∀ e ∈ wLog, ∃ a start stop bytes, e = .WRITE a start stop bytes (.Ok ()) ∧
      start.val ≤ stop.val ∧ stop.val - start.val = bytes.val.length ∧
      account_write.write_account_data_v1 a start stop bytes = .ok (.Ok ())) :
    ∀ stA stB : PhysicalAccountState,
      (∀ k, (stA k).copied_owner = (stB k).copied_owner ∧ (stA k).copied_data = (stB k).copied_data) →
      WriteLogInBounds u s v w stA wLog →
      WriteLogInBounds u s v w stB wLog ∧
      (∀ k, (fold u s v w stA wLog k).copied_owner = (fold u s v w stB wLog k).copied_owner ∧
            (fold u s v w stA wLog k).copied_data = (fold u s v w stB wLog k).copied_data) := by
  induction wLog with
  | nil =>
    intro stA stB hEq _
    exact ⟨trivial, hEq⟩
  | cons e rest ih =>
    intro stA stB hEq hBndA
    obtain ⟨a, start, stop, bytes, rfl, hLo, hSub, hWr⟩ := hValid e (by simp)
    have hRestValid : ∀ e' ∈ rest, ∃ a start stop bytes, e' = .WRITE a start stop bytes (.Ok ()) ∧
        start.val ≤ stop.val ∧ stop.val - start.val = bytes.val.length ∧
        account_write.write_account_data_v1 a start stop bytes = .ok (.Ok ()) :=
      fun e' he' => hValid e' (List.mem_cons_of_mem _ he')
    have hStopA : stop.val ≤ (stA a.key).copied_data.deref.val.length := hBndA.1
    have hStopB : stop.val ≤ (stB a.key).copied_data.deref.val.length := by
      rw [← (hEq a.key).2]; exact hStopA
    have hwdA := writeData a start stop bytes stA hLo hSub hStopA hWr
    have hwdB := writeData a start stop bytes stB hLo hSub hStopB hWr
    have hNextEq : ∀ k, (effect (R := R) u s v w stA (.WRITE a start stop bytes (.Ok ())) k).copied_owner =
          (effect (R := R) u s v w stB (.WRITE a start stop bytes (.Ok ())) k).copied_owner ∧
        (effect (R := R) u s v w stA (.WRITE a start stop bytes (.Ok ())) k).copied_data =
          (effect (R := R) u s v w stB (.WRITE a start stop bytes (.Ok ())) k).copied_data := by
      intro k
      by_cases hk : k = a.key
      · subst hk
        refine ⟨?_, ?_⟩
        · change (w a start stop bytes stA a.key).copied_owner = (w a start stop bytes stB a.key).copied_owner
          rw [hwdA.1, hwdB.1, (hEq a.key).1]
        · change (w a start stop bytes stA a.key).copied_data = (w a start stop bytes stB a.key).copied_data
          apply alloc.vec.Vec.ext
          have hvA : (w a start stop bytes stA a.key).copied_data.val =
              (w a start stop bytes stA a.key).copied_data.deref.val := by
            simp [alloc.vec.Vec.deref, Slice.val, Slice.from, Data.ListN.ListN.from_to_inverse]
          have hvB : (w a start stop bytes stB a.key).copied_data.val =
              (w a start stop bytes stB a.key).copied_data.deref.val := by
            simp [alloc.vec.Vec.deref, Slice.val, Slice.from, Data.ListN.ListN.from_to_inverse]
          rw [hvA, hvB, hwdA.2.2.1, hwdB.2.2.1, (hEq a.key).2]
      · change (w a start stop bytes stA k).copied_owner = (w a start stop bytes stB k).copied_owner ∧
               (w a start stop bytes stA k).copied_data = (w a start stop bytes stB k).copied_data
        rw [hwdA.2.2.2 k hk, hwdB.2.2.2 k hk]
        exact hEq k
    obtain ⟨hBndRest, hFoldEq⟩ := ih hRestValid _ _ hNextEq hBndA.2
    exact ⟨⟨hStopB, hBndRest⟩, hFoldEq⟩

/-- Native-arm `settleTrace` emits an empty log in `Combined30`. -/
private theorem settleTrace_native_empty {R : Type}
    (inst : processor.PoolCpiRuntimeV1 R) (r s : R)
    (accounts : Slice solana_account_info.AccountInfo)
    (master : solana_account_info.AccountInfo) (start : Usize)
    (np : vault.NativeWithdrawalTransferPlanV1) (init out : List (Entry R))
    (h : settleTrace inst r accounts master start (some (.Native np)) init = .ok ((.Ok (), s), out)) :
    s = r ∧ out = init := by
  unfold settleTrace collect at h
  obtain ⟨⟨ans, s', calls⟩, hSet, hEq⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  have hp := Result.ok_injective hEq
  have hS : s' = s := congrArg (fun x => x.1.2) hp
  have hO : init ++ calls.map Entry.pool = out := congrArg Prod.snd hp
  subst s'; subst out
  unfold pair_forest.settle_terminal_withdrawal_v1 at hSet
  obtain ⟨_, _, hSet⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hSet
  obtain ⟨_, _, hSet⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hSet
  obtain ⟨_, _, hSet⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hSet
  obtain ⟨_, _, hSet⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hSet
  have hp2 := Result.ok_injective hSet
  have h1 := congrArg (fun x => x.2.1) hp2
  have h2 := congrArg (fun x => x.2.2) hp2
  dsimp only at h1 h2
  subst h1; subst h2
  exact ⟨rfl, by simp⟩

/-- Native-arm `feeTrace` emits an empty log in `Combined30`. -/
private theorem feeTrace_native_empty {R : Type}
    (inst : processor.PoolCpiRuntimeV1 R) (r s : R)
    (accounts : Slice solana_account_info.AccountInfo)
    (master : solana_account_info.AccountInfo) (start : Usize) (withdrawal : Bool)
    (np : vault.NativeWithdrawalTransferPlanV1) (init out : List (Entry R))
    (h : feeTrace inst r accounts master start withdrawal (.Native np) init = .ok ((.Ok (), s), out)) :
    s = r ∧ out = init := by
  unfold feeTrace collect at h
  obtain ⟨⟨ans, s', calls⟩, hSet, hEq⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  have hp := Result.ok_injective hEq
  have hAns : ans = .Ok () := congrArg (fun x => x.1.1) hp
  have hS : s' = s := congrArg (fun x => x.1.2) hp
  have hO : init ++ calls.map Entry.pool = out := congrArg Prod.snd hp
  subst ans; subst s'; subst out
  have hN := fee_settlement_native_log inst r s [] calls accounts master start withdrawal np hSet
  have h1 := congrArg Prod.fst hN
  have h2 := congrArg Prod.snd hN
  dsimp only at h1 h2
  subst h1; subst h2
  exact ⟨rfl, by simp⟩

/-- `terminal_source_stages` retaining `Slice.index_usize accounts 0#usize = .ok master` and
`encoded_marker marker = .ok image`. -/
private theorem terminal_source_stages_exact {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent) (r s : R)
    (hostOut : Unit) (out : List (Entry R))
    (h : terminalTrace inst program accounts data slot rent r () [] = .ok ((.Ok (), s, hostOut), out)) :
    ∃ inputs layout marker plan feePlan created r1 r2 verified host1 master image l1 l2 l3 l4,
      pair_forest.load_terminal_inputs_v1 program accounts data = .ok (.Ok inputs) ∧
      prepareTrace inst program accounts inputs rent r [] = .ok ((.Ok (layout, marker, plan, feePlan, created), r1), l1) ∧
      verifyTrace program accounts inputs layout slot () l1 = .ok ((.Ok verified, host1), l2) ∧
      Slice.index_usize accounts 0#usize = .ok master ∧
      settleTrace inst r1 accounts master layout.token_start plan l2 = .ok ((.Ok (), r2), l3) ∧
      (match feePlan with
       | none => r2 = s ∧ l4 = l3
       | some p => feeTrace inst r2 accounts master layout.token_start inputs.withdrawal p l3 =
           .ok ((.Ok (), s), l4)) ∧
      nullifier.PlannedPairForestNullifierMarkerV1.impl.encoded_marker marker = .ok image ∧
      terminalWrites accounts layout inputs.lane verified image created l4 = .ok (.Ok (), out) := by
  unfold terminalTrace at h
  repeat' (trace_steps h; casesm _ × _)
  all_goals trace_steps h
  all_goals
    have he := Result.ok_injective h
    try casesm* _ × _
    cases he
    try casesm* Unit
    refine ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      by assumption, by assumption, by assumption, by assumption, by assumption, ?_, by assumption, by assumption⟩
    first
    | exact ⟨rfl, rfl⟩
    | assumption
    | (cases ‹core.result.Result Unit solana_program_error.ProgramError› with
       | Ok u => assumption
       | Err e =>
         dsimp only at *
         simp only [Result.ok.injEq, reduceCtorEq] at *)

private theorem write_shift_ok {R : Type}
    (acc : solana_account_info.AccountInfo) (start stop : Usize) (bytes : Slice U8)
    (ans : core.result.Result Unit solana_program_error.ProgramError)
    (d init : List (Entry R))
    (h : AspisRefine.Pool.Combined30.write acc start stop bytes [] = .ok (ans, d)) :
    AspisRefine.Pool.Combined30.write acc start stop bytes init = .ok (ans, init ++ d) := by
  unfold AspisRefine.Pool.Combined30.write emit at h ⊢
  obtain ⟨r, hr, heq⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  have hp := Prod.mk.inj (Result.ok_injective heq)
  rw [hr, bind_ok, ← hp.1, ← hp.2]
  simp

private def TraceShift {R A : Type} (t : Trace R A) : Prop :=
  ∀ (a : A) (init d : List (Entry R)), t init = .ok (a, d) →
    ∃ d0, t [] = .ok (a, d0) ∧ d = init ++ d0 ∧
    ∀ init', t init' = .ok (a, init' ++ d0)

private theorem traceShift_plain {R A : Type} (m : Aeneas.Std.Result A) :
    TraceShift (R := R) (plain m) := by
  intro a init d h
  unfold plain at h ⊢
  obtain ⟨a', hm, heq⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  rcases Prod.mk.inj (Result.ok_injective heq) with ⟨rfl, rfl⟩
  exact ⟨[], by simp [hm, bind_ok], by simp, fun init' => by simp [hm, bind_ok]⟩

private theorem traceShift_emit {R A : Type} (m : Aeneas.Std.Result A) (rec : A → Entry R) :
    TraceShift (emit m rec) := by
  intro a init d h
  unfold emit at h ⊢
  obtain ⟨a', hm, heq⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  rcases Prod.mk.inj (Result.ok_injective heq) with ⟨rfl, rfl⟩
  exact ⟨[rec a'], by simp [hm, bind_ok], rfl, fun init' => by simp [hm, bind_ok]⟩

private theorem traceShift_collect {R A S E : Type}
    (f : Aeneas.Std.Result (A × (S × List E))) (rec : E → Entry R) :
    TraceShift (R := R) (collect f rec) := by
  intro a init d h
  unfold collect at h ⊢
  obtain ⟨⟨a', s', calls⟩, hf, heq⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  rcases Prod.mk.inj (Result.ok_injective heq) with ⟨rfl, rfl⟩
  exact ⟨calls.map rec, by simp [hf, bind_ok], rfl, fun init' => by simp [hf, bind_ok]⟩

private theorem traceShift_bind {R A B : Type} (t : Trace R A) (f : A → Trace R B)
    (ht : TraceShift t) (hf : ∀ a, TraceShift (f a)) :
    TraceShift (StateT.bind t f) := by
  intro b init d h
  unfold StateT.bind at h ⊢
  obtain ⟨⟨a, mid⟩, h1, h2⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  obtain ⟨d1, h10, rfl, h1'⟩ := ht a init mid h1
  obtain ⟨d2, h20, rfl, h2'⟩ := hf a b (init ++ d1) d h2
  refine ⟨d1 ++ d2, ?_, List.append_assoc _ _ _, fun init' => ?_⟩
  · rw [h10]; simp only [bind_tc_eq, bind_ok]; exact h2' d1
  · rw [h1' init']; simp only [bind_tc_eq, bind_ok]; rw [h2' (init' ++ d1), List.append_assoc]

private theorem traceShift_rootWrites {R : Type}
    (page : solana_account_info.AccountInfo) (pw : pair_forest.RootPageWriteV1) :
    TraceShift (R := R) (rootWrites page pw) := by
  cases pw with
  | TwoRootPrefix _ =>
    unfold rootWrites AspisRefine.Pool.Combined30.write
    exact traceShift_bind _ _ (traceShift_plain _) fun _ =>
      traceShift_bind _ _ (traceShift_plain _) fun _ => traceShift_emit _ _
  | OneRootPrefix _ =>
    unfold rootWrites AspisRefine.Pool.Combined30.write
    exact traceShift_bind _ _ (traceShift_plain _) fun _ =>
      traceShift_bind _ _ (traceShift_plain _) fun _ => traceShift_emit _ _
  | AppendOne _ =>
    unfold rootWrites AspisRefine.Pool.Combined30.write
    refine traceShift_bind _ _ (traceShift_plain _) fun _ =>
      traceShift_bind _ _ (traceShift_emit _ _) fun r => ?_
    cases r with
    | Err _ => exact traceShift_plain _
    | Ok _ => exact traceShift_bind _ _ (traceShift_plain _) fun _ => traceShift_emit _ _

private theorem traceShift_terminalWrites {R : Type}
    (accounts : Slice solana_account_info.AccountInfo)
    (layout : pair_forest.PairForestSpendLayoutV1)
    (lane : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1)
    (verified : pair_forest.TerminalVerifiedV1) (image : Array U8 208#usize)
    (created : Option Usize) :
    TraceShift (R := R) (terminalWrites accounts layout lane verified image created) := by
  unfold terminalWrites AspisRefine.Pool.Combined30.write
  refine traceShift_bind _ _ (traceShift_plain _) fun _ =>
    traceShift_bind _ _ (traceShift_plain _) fun _ =>
    traceShift_bind _ _ (traceShift_plain _) fun _ =>
    traceShift_bind _ _ (traceShift_plain _) fun _ =>
    traceShift_bind _ _ (traceShift_plain _) fun _ =>
    traceShift_bind _ _ (traceShift_plain _) fun r => ?_
  cases r with
  | Err _ => exact traceShift_plain _
  | Ok _ =>
    refine traceShift_bind _ _ (traceShift_plain _) fun r1 => ?_
    cases r1 with
    | Err _ => exact traceShift_plain _
    | Ok _ =>
      refine traceShift_bind _ _ (traceShift_plain _) fun r2 => ?_
      cases r2 with
      | Err _ => exact traceShift_plain _
      | Ok _ =>
        refine traceShift_bind _ _ (traceShift_plain _) fun _ =>
          traceShift_bind _ _ (traceShift_plain _) fun _ =>
          traceShift_bind _ _ (traceShift_plain _) fun b => ?_
        cases b with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact traceShift_bind _ _ (traceShift_plain _) fun _ => traceShift_plain _
        | true =>
          simp only [↓reduceIte]
          refine traceShift_bind _ _ (traceShift_plain _) fun b1 => ?_
          cases b1 with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            exact traceShift_bind _ _ (traceShift_plain _) fun _ => traceShift_plain _
          | true =>
            simp only [↓reduceIte]
            refine traceShift_bind _ _ (traceShift_plain _) fun _ =>
              traceShift_bind _ _ (traceShift_plain _) fun b2 => ?_
            cases b2 with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              exact traceShift_bind _ _ (traceShift_plain _) fun _ => traceShift_plain _
            | true =>
              simp only [↓reduceIte]
              refine traceShift_bind _ _ (traceShift_plain _) fun _ =>
                traceShift_bind _ _ (traceShift_emit _ _) fun r3 => ?_
              cases r3 with
              | Err _ => exact traceShift_plain _
              | Ok _ =>
                refine traceShift_bind _ _ (traceShift_rootWrites _ _) fun r4 => ?_
                cases r4 with
                | Err _ => exact traceShift_plain _
                | Ok _ => exact traceShift_bind _ _ (traceShift_plain _) fun _ => traceShift_emit _ _

private theorem terminalWrites_shift_ok {R : Type}
    (accounts : Slice solana_account_info.AccountInfo)
    (layout : pair_forest.PairForestSpendLayoutV1)
    (lane : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1)
    (verified : pair_forest.TerminalVerifiedV1) (image : Array U8 208#usize)
    (created : Option Usize) (d init : List (Entry R))
    (h : terminalWrites accounts layout lane verified image created [] = .ok (.Ok (), d)) :
    terminalWrites accounts layout lane verified image created init = .ok (.Ok (), init ++ d) := by
  obtain ⟨d0, _, hEq, hShift⟩ := traceShift_terminalWrites accounts layout lane verified image created (.Ok ()) [] d h
  simp only [List.nil_append] at hEq
  rw [hEq]; exact hShift init

private def TraceOnly {R A : Type} (P : Entry R → Prop) (t : Trace R A) : Prop :=
  ∀ (a : A) (init d : List (Entry R)), t init = .ok (a, d) →
    (∀ e ∈ init, P e) → ∀ e ∈ d, P e

private theorem traceOnly_plain {R A : Type} (P : Entry R → Prop) (m : Aeneas.Std.Result A) :
    TraceOnly P (plain m) := by
  intro a init d h hInit
  unfold plain at h
  obtain ⟨_, _, heq⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  rcases Prod.mk.inj (Result.ok_injective heq) with ⟨_, rfl⟩
  exact hInit

private theorem traceOnly_collect {R A S E : Type} (P : Entry R → Prop)
    (f : Aeneas.Std.Result (A × (S × List E))) (rec : E → Entry R)
    (hRec : ∀ x, P (rec x)) :
    TraceOnly P (collect f rec) := by
  intro a init d h hInit e he
  unfold collect at h
  obtain ⟨⟨_, _, calls⟩, _, heq⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  rcases Prod.mk.inj (Result.ok_injective heq) with ⟨_, rfl⟩
  rcases List.mem_append.mp he with h1 | h2
  · exact hInit e h1
  · obtain ⟨x, _, rfl⟩ := List.mem_map.mp h2; exact hRec x

private theorem traceOnly_bind {R A B : Type} (P : Entry R → Prop) (t : Trace R A) (f : A → Trace R B)
    (ht : TraceOnly P t) (hf : ∀ a, TraceOnly P (f a)) :
    TraceOnly P (StateT.bind t f) := by
  intro b init d h hInit
  unfold StateT.bind at h
  obtain ⟨⟨a, mid⟩, h1, h2⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  exact hf a b mid d h2 (ht a init mid h1 hInit)

private theorem traceShift_hostVerify {R : Type}
    (host : pair_forest.SolanaPairForestTerminalHostV1) (pool : solana_pubkey.Pubkey)
    (ai ai1 ai2 : solana_account_info.AccountInfo) (pol : aspis_statement.pool_v1.format.VerifierPolicyV1)
    (s : Slice solana_account_info.AccountInfo) (ai3 ai4 : solana_account_info.AccountInfo)
    (s1 : Slice solana_account_info.AccountInfo)
    (req : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1) (slot : U64) :
    TraceShift (R := R) (hostVerify host pool ai ai1 ai2 pol s ai3 ai4 s1 req slot) ∧
    TraceOnly (R := R) (fun e => ∃ c, e = .verifier c) (hostVerify host pool ai ai1 ai2 pol s ai3 ai4 s1 req slot) := by
  unfold hostVerify dispatchTrace verifierStage
  constructor
  · refine traceShift_bind _ _ (traceShift_bind _ _ (traceShift_plain _) fun _ =>
      traceShift_bind _ _ (traceShift_plain _) fun cf => ?_) fun _ => traceShift_plain _
    cases cf with
    | Break _ => exact traceShift_plain _
    | Continue _ => exact traceShift_bind _ _ (traceShift_collect _ _) fun _ => traceShift_plain _
  · refine traceOnly_bind _ _ _ (traceOnly_bind _ _ _ (traceOnly_plain _ _) fun _ =>
      traceOnly_bind _ _ _ (traceOnly_plain _ _) fun cf => ?_) fun _ => traceOnly_plain _ _
    cases cf with
    | Break _ => exact traceOnly_plain _ _
    | Continue _ => exact traceOnly_bind _ _ _ (traceOnly_collect _ _ _ fun c => ⟨c, rfl⟩) fun _ => traceOnly_plain _ _

private theorem verifyTrace_shift_and_only {R : Type}
    (pool : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (inputs : pair_forest.TerminalInputsV1) (layout : pair_forest.PairForestSpendLayoutV1)
    (slot : U64) (verified : pair_forest.TerminalVerifiedV1) (host1 : Unit)
    (d : List (Entry R))
    (h : verifyTrace pool accounts inputs layout slot () [] = .ok ((.Ok verified, host1), d)) :
    (∀ init, verifyTrace pool accounts inputs layout slot () init = .ok ((.Ok verified, host1), init ++ d)) ∧
    (∀ e ∈ d, ∃ c, e = .verifier c) := by
  have hContShift : ∀ (ai ai1 ai2 : solana_account_info.AccountInfo)
      (s : Slice solana_account_info.AccountInfo) (ai3 ai4 : solana_account_info.AccountInfo)
      (s1 : Slice solana_account_info.AccountInfo),
      TraceShift (R := R) (StateT.bind (hostVerify () pool ai ai1 ai2 inputs.master.verifier_policy s ai3 ai4 s1 inputs.request slot) fun p =>
        StateT.bind (plain (core.result.Result.Insts.CoreOpsTry.branch p.1)) fun cf =>
        match cf with
        | .Continue val =>
          StateT.bind (plain (pair_forest_dispatch.AuthenticatedPairForestResultV1.impl.value val)) fun result =>
          StateT.bind (plain (pair_forest.validate_authenticated_terminal_result_v1 ai.key ai1.key ai2.key
            inputs.master inputs.checkpoint inputs.lane inputs.output_lane inputs.request result)) fun r1 =>
          StateT.bind (plain (core.result.Result.Insts.CoreOpsTry.branch r1)) fun cf1 =>
          match cf1 with
          | .Continue _ =>
            StateT.bind (plain (pair_forest.next_lane_image_box_v1 inputs.lane result)) fun r2 =>
            StateT.bind (plain (core.result.Result.Insts.CoreOpsTry.branch r2)) fun cf2 =>
            match cf2 with
            | .Continue val1 =>
              StateT.bind (plain (pair_forest.terminal_result_bytes_box_v1 result)) fun r3 =>
              StateT.bind (plain (core.result.Result.Insts.CoreOpsTry.branch r3)) fun cf3 =>
              match cf3 with
              | .Continue val2 => plain (Result.ok (core.result.Result.Ok { authenticated := val, next_lane_image := val1, result_bytes := val2 }, p.2))
              | .Break res => StateT.bind (plain (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                  pair_forest.TerminalVerifiedV1 (core.convert.FromSame solana_program_error.ProgramError) res)) fun r4 => plain (Result.ok (r4, p.2))
            | .Break res => StateT.bind (plain (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                pair_forest.TerminalVerifiedV1 (core.convert.FromSame solana_program_error.ProgramError) res)) fun r3 => plain (Result.ok (r3, p.2))
          | .Break res => StateT.bind (plain (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              pair_forest.TerminalVerifiedV1 (core.convert.FromSame solana_program_error.ProgramError) res)) fun r2 => plain (Result.ok (r2, p.2))
        | .Break res => StateT.bind (plain (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            pair_forest.TerminalVerifiedV1 (core.convert.FromSame solana_program_error.ProgramError) res)) fun r1 => plain (Result.ok (r1, p.2))) := by
    intro ai ai1 ai2 s ai3 ai4 s1
    refine traceShift_bind _ _ (traceShift_hostVerify () pool ai ai1 ai2 inputs.master.verifier_policy s ai3 ai4 s1 inputs.request slot).1 fun _ =>
      traceShift_bind _ _ (traceShift_plain _) fun cf => ?_
    cases cf with
    | Break _ => exact traceShift_bind _ _ (traceShift_plain _) fun _ => traceShift_plain _
    | Continue _ =>
      refine traceShift_bind _ _ (traceShift_plain _) fun _ =>
        traceShift_bind _ _ (traceShift_plain _) fun _ =>
        traceShift_bind _ _ (traceShift_plain _) fun cf1 => ?_
      cases cf1 with
      | Break _ => exact traceShift_bind _ _ (traceShift_plain _) fun _ => traceShift_plain _
      | Continue _ =>
        refine traceShift_bind _ _ (traceShift_plain _) fun _ =>
          traceShift_bind _ _ (traceShift_plain _) fun cf2 => ?_
        cases cf2 with
        | Break _ => exact traceShift_bind _ _ (traceShift_plain _) fun _ => traceShift_plain _
        | Continue _ =>
          refine traceShift_bind _ _ (traceShift_plain _) fun _ =>
            traceShift_bind _ _ (traceShift_plain _) fun cf3 => ?_
          cases cf3 with
          | Break _ => exact traceShift_bind _ _ (traceShift_plain _) fun _ => traceShift_plain _
          | Continue _ => exact traceShift_plain _
  have hContOnly : ∀ (ai ai1 ai2 : solana_account_info.AccountInfo)
      (s : Slice solana_account_info.AccountInfo) (ai3 ai4 : solana_account_info.AccountInfo)
      (s1 : Slice solana_account_info.AccountInfo),
      TraceOnly (R := R) (fun e => ∃ c, e = .verifier c)
        (StateT.bind (hostVerify () pool ai ai1 ai2 inputs.master.verifier_policy s ai3 ai4 s1 inputs.request slot) fun p =>
        StateT.bind (plain (core.result.Result.Insts.CoreOpsTry.branch p.1)) fun cf =>
        match cf with
        | .Continue val =>
          StateT.bind (plain (pair_forest_dispatch.AuthenticatedPairForestResultV1.impl.value val)) fun result =>
          StateT.bind (plain (pair_forest.validate_authenticated_terminal_result_v1 ai.key ai1.key ai2.key
            inputs.master inputs.checkpoint inputs.lane inputs.output_lane inputs.request result)) fun r1 =>
          StateT.bind (plain (core.result.Result.Insts.CoreOpsTry.branch r1)) fun cf1 =>
          match cf1 with
          | .Continue _ =>
            StateT.bind (plain (pair_forest.next_lane_image_box_v1 inputs.lane result)) fun r2 =>
            StateT.bind (plain (core.result.Result.Insts.CoreOpsTry.branch r2)) fun cf2 =>
            match cf2 with
            | .Continue val1 =>
              StateT.bind (plain (pair_forest.terminal_result_bytes_box_v1 result)) fun r3 =>
              StateT.bind (plain (core.result.Result.Insts.CoreOpsTry.branch r3)) fun cf3 =>
              match cf3 with
              | .Continue val2 => plain (Result.ok (core.result.Result.Ok { authenticated := val, next_lane_image := val1, result_bytes := val2 }, p.2))
              | .Break res => StateT.bind (plain (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                  pair_forest.TerminalVerifiedV1 (core.convert.FromSame solana_program_error.ProgramError) res)) fun r4 => plain (Result.ok (r4, p.2))
            | .Break res => StateT.bind (plain (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                pair_forest.TerminalVerifiedV1 (core.convert.FromSame solana_program_error.ProgramError) res)) fun r3 => plain (Result.ok (r3, p.2))
          | .Break res => StateT.bind (plain (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              pair_forest.TerminalVerifiedV1 (core.convert.FromSame solana_program_error.ProgramError) res)) fun r2 => plain (Result.ok (r2, p.2))
        | .Break res => StateT.bind (plain (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            pair_forest.TerminalVerifiedV1 (core.convert.FromSame solana_program_error.ProgramError) res)) fun r1 => plain (Result.ok (r1, p.2))) := by
    intro ai ai1 ai2 s ai3 ai4 s1
    refine traceOnly_bind _ _ _ (traceShift_hostVerify () pool ai ai1 ai2 inputs.master.verifier_policy s ai3 ai4 s1 inputs.request slot).2 fun _ =>
      traceOnly_bind _ _ _ (traceOnly_plain _ _) fun cf => ?_
    cases cf with
    | Break _ => exact traceOnly_bind _ _ _ (traceOnly_plain _ _) fun _ => traceOnly_plain _ _
    | Continue _ =>
      refine traceOnly_bind _ _ _ (traceOnly_plain _ _) fun _ =>
        traceOnly_bind _ _ _ (traceOnly_plain _ _) fun _ =>
        traceOnly_bind _ _ _ (traceOnly_plain _ _) fun cf1 => ?_
      cases cf1 with
      | Break _ => exact traceOnly_bind _ _ _ (traceOnly_plain _ _) fun _ => traceOnly_plain _ _
      | Continue _ =>
        refine traceOnly_bind _ _ _ (traceOnly_plain _ _) fun _ =>
          traceOnly_bind _ _ _ (traceOnly_plain _ _) fun cf2 => ?_
        cases cf2 with
        | Break _ => exact traceOnly_bind _ _ _ (traceOnly_plain _ _) fun _ => traceOnly_plain _ _
        | Continue _ =>
          refine traceOnly_bind _ _ _ (traceOnly_plain _ _) fun _ =>
            traceOnly_bind _ _ _ (traceOnly_plain _ _) fun cf3 => ?_
          cases cf3 with
          | Break _ => exact traceOnly_bind _ _ _ (traceOnly_plain _ _) fun _ => traceOnly_plain _ _
          | Continue _ => exact traceOnly_plain _ _
  have hShift : TraceShift (R := R) (verifyTrace pool accounts inputs layout slot ()) := by
    unfold verifyTrace
    refine traceShift_bind _ _ (traceShift_plain _) fun ai =>
      traceShift_bind _ _ (traceShift_plain _) fun ai1 =>
      traceShift_bind _ _ (traceShift_plain _) fun ai2 =>
      traceShift_bind _ _ (traceShift_plain _) fun _ =>
      traceShift_bind _ _ (traceShift_plain _) fun s =>
      traceShift_bind _ _ (traceShift_plain _) fun ai3 =>
      traceShift_bind _ _ (traceShift_plain _) fun ai4 => ?_
    cases layout.verifier_checkpoint_index with
    | none => exact traceShift_bind _ _ (traceShift_plain _) fun s1 => hContShift ai ai1 ai2 s ai3 ai4 s1
    | some _ => exact traceShift_bind _ _ (traceShift_plain _) fun _ => traceShift_bind _ _ (traceShift_plain _) fun s1 => hContShift ai ai1 ai2 s ai3 ai4 s1
  have hOnly : TraceOnly (fun e => ∃ c, e = .verifier c) (verifyTrace (R := R) pool accounts inputs layout slot ()) := by
    unfold verifyTrace
    refine traceOnly_bind _ _ _ (traceOnly_plain _ _) fun ai =>
      traceOnly_bind _ _ _ (traceOnly_plain _ _) fun ai1 =>
      traceOnly_bind _ _ _ (traceOnly_plain _ _) fun ai2 =>
      traceOnly_bind _ _ _ (traceOnly_plain _ _) fun _ =>
      traceOnly_bind _ _ _ (traceOnly_plain _ _) fun s =>
      traceOnly_bind _ _ _ (traceOnly_plain _ _) fun ai3 =>
      traceOnly_bind _ _ _ (traceOnly_plain _ _) fun ai4 => ?_
    cases layout.verifier_checkpoint_index with
    | none => exact traceOnly_bind _ _ _ (traceOnly_plain _ _) fun s1 => hContOnly ai ai1 ai2 s ai3 ai4 s1
    | some _ => exact traceOnly_bind _ _ _ (traceOnly_plain _ _) fun _ => traceOnly_bind _ _ _ (traceOnly_plain _ _) fun s1 => hContOnly ai ai1 ai2 s ai3 ai4 s1
  obtain ⟨d0, _, hEq, hSh⟩ := hShift (.Ok verified, host1) [] d h
  simp only [List.nil_append] at hEq
  subst hEq
  exact ⟨hSh, hOnly (.Ok verified, host1) [] d h (fun _ hm => nomatch hm)⟩

/-- **Exact `run32 → run30` data-and-owner bridge** (SPL and Native SOL uniformly):
from a successful `run32`, `RuntimeFaithful32`, `WriteLogInBounds32`, and the adopted
lamport/write/CPI-frame contracts, derives a matching `Combined30.run` log `log30` satisfying
BOTH `WriteLogInBounds` and `DataOwnerFaithfulTerminal`. -/
theorem run32_to_run30_data_owner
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
    (lamportPost : TransferLamportsPostState)
    (unsignedFrame : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame u)
    (signedFrame : AspisContracts.RuntimeCpi.poolInvokeSignedFrame s)
    (createFrame : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneFrame createExecute s)
    (verifierFrame : AspisContracts.RuntimeCpi.poolInvokeFrame invoke v)
    (writeData : AspisContracts.AccountWriteBoundary.poolWriteData w)
    (lamportBoundary : AspisContracts.AccountWriteBoundary.transferLamportsPoolFnV2 lamportPost)
    (cellLamports : PoolCellLamports)
    (lamportsCarried : PoolLamportsCarried cellLamports)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (slot : U64) (rent : solana_rent.Rent)
    (log32 : List (Entry32 Unit))
    (root : Execution21)
    (hEntryLamports : AspisContracts.EntryLamports cellLamports accounts root)
    (hRun32 : run32 solana pool accounts data slot rent () [] = .ok ((.Ok (), ()), log32))
    (hFaith32 : AspisContracts.RuntimeFaithful32 solana pool accounts data slot rent ()
      u s v w lamportPost root)
    (hBounds32 : WriteLogInBounds32 u s v w lamportPost root.pre log32) :
    ∃ log30,
      run solana pool accounts data slot rent () [] = .ok ((.Ok (), ()), log30) ∧
      WriteLogInBounds u s v w root.pre log30 ∧
      DataOwnerFaithfulTerminal solana pool accounts data slot rent () u s v w root := by
  have hProc : pair_forest.process_pair_forest_terminal_v1 solana pool accounts data slot rent () =
      .ok (.Ok (), ()) :=
    proj_trace32_ok (run32_simulation solana pool accounts data slot rent () []) hRun32
  have hSim30 := run_simulation solana pool accounts data slot rent () []
  unfold Projects at hSim30
  rw [hProc] at hSim30
  obtain ⟨⟨ans30, log30⟩, hRun30', hEq30⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hSim30
  have hAns30 : ans30 = (.Ok (), ()) := Result.ok_injective hEq30
  subst hAns30
  obtain ⟨inputs, layout, ready, plan, feePlan, created, r1, r2, verified, host1, settlementMaster, image,
    l1, l2, l3, l4, hload, hp32, hv32, hMasterIdx, hs32, hf32, himg, hw32⟩ :=
    run32_stages solana pool accounts data slot rent () () log32 hRun32
  have hRun30 := hRun30'
  unfold run at hRun30'
  obtain ⟨⟨⟨ansT, sOutT, hostOutT⟩, lOutT⟩, hTerm30, hBind30⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hRun30'
  have hP30 := Prod.mk.inj (Result.ok_injective hBind30)
  have hAnsOk : ansT = .Ok () := (Prod.mk.inj hP30.1).1
  have hLogOut : lOutT = log30 := hP30.2
  subst hAnsOk; subst lOutT
  obtain ⟨inputs', layout', ready', plan', feePlan', created', rt1', rt2', verified', host1', settleMaster', image',
    l1', l2', l3', l4', hload', hp30', hv30', hMasterIdx', hs30', hf30', himg', hw30'⟩ :=
    terminal_source_stages_exact solana pool accounts data slot rent () sOutT hostOutT log30 hTerm30
  have hInEq : inputs' = inputs := core.result.Result.Ok.inj (Result.ok_injective (hload'.symm.trans hload))
  subst inputs'
  obtain ⟨l1_30, hp30, hl1_eq⟩ := liftTrace30_inv _ [] l1 _ hp32
  simp only [List.nil_append] at hl1_eq
  have hPrepUniq := Result.ok_injective (hp30'.symm.trans hp30)
  have hPrepRes := core.result.Result.Ok.inj (Prod.mk.inj (Prod.mk.inj hPrepUniq).1).1
  have hR1Eq : rt1' = r1 := (Prod.mk.inj (Prod.mk.inj hPrepUniq).1).2
  have hL1Eq30 : l1' = l1_30 := (Prod.mk.inj hPrepUniq).2
  cases hPrepRes; subst rt1'; subst l1'
  have hMasterEq0 : settleMaster' = settlementMaster := Result.ok_injective (hMasterIdx'.symm.trans hMasterIdx)
  subst settleMaster'
  have hImgEq0 : image' = image := Result.ok_injective (himg'.symm.trans himg)
  subst image'
  obtain ⟨l2_30, hv30, hl2_eq⟩ := liftTrace30_inv _ l1 l2 _ hv32
  obtain ⟨hVerShiftAll, hVerOnly⟩ :=
    verifyTrace_shift_and_only pool accounts inputs layout slot verified host1 l2_30 hv30
  have hVerShift : verifyTrace pool accounts inputs layout slot () l1_30 =
      .ok ((.Ok verified, host1), l1_30 ++ l2_30) := hVerShiftAll l1_30
  have hVerUniq := Result.ok_injective (hv30'.symm.trans hVerShift)
  have hVerEq : verified' = verified := core.result.Result.Ok.inj (Prod.mk.inj (Prod.mk.inj hVerUniq).1).1
  have hL2Eq30 : l2' = l1_30 ++ l2_30 := (Prod.mk.inj hVerUniq).2
  subst verified'; subst l2'
  unfold prepareTrace at hp30
  obtain ⟨pre, hprep, hl1_30⟩ := collect_inv _ Entry.pool [] l1_30 _ r1 hp30
  simp only [List.nil_append] at hl1_30
  obtain ⟨masterAcc, is_native, ma, payer, systemAccount, planned, hMasterP, _, hma, hpayer,
    hsystem, hPlanW, hmake⟩ :=
    prepare_terminal_creation_exact (logged solana) pool accounts inputs rent ((), []) (r1, pre)
      layout ready plan feePlan created hprep
  obtain ⟨masterAccP, is_native_p, hMasterP', _, hPlanW_p, hPlanF⟩ :=
    prepare_terminal_plans_exact (logged solana) pool accounts inputs rent ((), []) (r1, pre)
      layout ready plan feePlan created hprep
  have hMasterEq : masterAcc = settlementMaster := Result.ok_injective (hMasterP.symm.trans hMasterIdx)
  have hMasterEqP : masterAccP = settlementMaster := Result.ok_injective (hMasterP'.symm.trans hMasterIdx)
  subst masterAcc; subst masterAccP
  obtain ⟨is_native', _, hLayout'⟩ := prepare_layout_call (logged solana) pool accounts inputs rent
    ((), []) (r1, pre) layout ready plan feePlan created hprep
  obtain ⟨hunique', hmk, hpk, htoken, _⟩ :=
    spend_layout_checks pool accounts inputs.lane inputs.withdrawal inputs.has_fee is_native' inputs.hints layout hLayout'
  have unique : ∀ i j a b, Slice.index_usize accounts i = .ok a →
      Slice.index_usize accounts j = .ok b → i.val ≠ j.val → a.key ≠ b.key :=
    fun i j a b ha hb hne => unique_accounts_disjoint eqRow accounts hunique' i j a b
      (fun he => hne (congrArg UScalar.val he)) ha hb
  have hs12 : layout.token_start.val ≤ 12 := by omega
  have creationFrame : ∀ k', k' ≠ payer.key → k' ≠ ma.key →
      fold u s v w root.pre (pre.map Entry.pool) k' = root.pre k' :=
    marker_log_frame clone createMeta allocateMeta assignMeta transferMeta createExecute
      createBoundary s u unsignedFrame signedFrame createFrame v w root.pre
      () r1 pre pool settlementMaster ma payer systemAccount (terminalMarkerSeeds inputs)
      planned ready rent created hmake
  have hL1Eq : fold32 u s v w lamportPost root.pre l1 = fold u s v w root.pre l1_30 := by
    rw [hl1_eq, fold32_map_liftEntry30]
  have hVerEq30 : fold u s v w (fold32 u s v w lamportPost root.pre l1) l2_30 =
      fold32 u s v w lamportPost root.pre l1 :=
    verifier_fold metas invoke verifierBoundary u s v w verifierFrame
      (fold32 u s v w lamportPost root.pre l1) pool accounts inputs layout slot () host1 verified [] l2_30 hv30
  have hL2Eq32 : fold32 u s v w lamportPost root.pre l2 = fold u s v w root.pre (l1_30 ++ l2_30) := by
    rw [hl2_eq, fold32_append, fold32_map_liftEntry30, hL1Eq, ← fold_append]
  have hL2Eq1 : fold32 u s v w lamportPost root.pre l2 = fold u s v w root.pre (pre.map Entry.pool) := by
    rw [hl2_eq, fold32_append, fold32_map_liftEntry30, hVerEq30, hL1Eq, hl1_30]
  have hBeforeAt2 : ∀ i a, layout.token_start.val ≤ i.val → Slice.index_usize accounts i = .ok a →
      fold32 u s v w lamportPost root.pre l2 a.key = root.pre a.key := by
    intro i a hi ha
    rw [hL2Eq1]
    exact creationFrame a.key
      (unique i layout.payer_index a payer ha hpayer (by omega))
      (unique i layout.marker_index a ma ha hma (by omega))
  have hNoW : ∀ (es : List (Entry Unit)) (st : PhysicalAccountState),
      (∀ e ∈ es, match e with | .WRITE _ _ _ _ (.Ok ()) => False | _ => True) →
      WriteLogInBounds u s v w st es := by
    intro es
    induction es with
    | nil => intro _ _; trivial
    | cons e rest ih =>
      intro st hAll
      refine ⟨?_, ih _ (fun e' he' => hAll e' (List.mem_cons_of_mem _ he'))⟩
      have h1 := hAll e (by simp)
      cases e with
      | pool _ => trivial
      | verifier _ => trivial
      | WRITE _ _ _ _ ans => cases ans <;> [exact False.elim h1; trivial]
  obtain ⟨wLog, hw30, hLog32Eq⟩ := liftTrace30_inv _ l4 log32 _ hw32
  have hBnd_l4_w := (writeLogInBounds32_append u s v w lamportPost root.pre l4 (wLog.map liftEntry30)).mp (hLog32Eq ▸ hBounds32)
  have hBndW30 : WriteLogInBounds u s v w (fold32 u s v w lamportPost root.pre l4) wLog :=
    (writeLogInBounds32_map_liftEntry30 u s v w lamportPost _ wLog).mp hBnd_l4_w.2
  have hBnd_l12 : WriteLogInBounds u s v w root.pre (l1_30 ++ l2_30) := by
    refine hNoW (l1_30 ++ l2_30) root.pre ?_
    intro e he
    rcases List.mem_append.mp he with h1 | h2
    · rw [hl1_30] at h1; obtain ⟨c, _, rfl⟩ := List.mem_map.mp h1; trivial
    · obtain ⟨c, rfl⟩ := hVerOnly e h2; trivial
  -- Step 3: Compare `l3` (32) vs `l3'` (30)
  have hStep3 :
      (∀ k, (fold32 u s v w lamportPost root.pre l3 k).copied_owner = (fold u s v w root.pre l3' k).copied_owner ∧
            (fold32 u s v w lamportPost root.pre l3 k).copied_data = (fold u s v w root.pre l3' k).copied_data) ∧
      WriteLogInBounds u s v w root.pre l3' ∧
      (∀ sp, plan = some (.Spl sp) →
        fold32 u s v w lamportPost root.pre l3 = fold u s v w root.pre l3') ∧
      (plan = none →
        fold32 u s v w lamportPost root.pre l3 = fold u s v w root.pre l3') ∧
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
      rw [hpl] at hs32 hs30'
      obtain ⟨_, hl3⟩ := settleTrace32_none_inv solana r1 r2 accounts settlementMaster layout.token_start l2 l3 hs32
      have hl3' : l3' = l1_30 ++ l2_30 := by
        unfold settleTrace collect at hs30'
        simp only [pair_forest.settle_terminal_withdrawal_v1, bind_ok] at hs30'
        have hp := (Prod.mk.inj (Result.ok_injective hs30')).2
        simpa using hp.symm
      rw [hl3, hl3', hL2Eq32]
      exact ⟨fun _ => ⟨rfl, rfl⟩, hBnd_l12, (fun _ h => nomatch h), fun _ => rfl,
        (fun _ h => nomatch h)⟩
    | some wp =>
      cases wp with
      | Spl sp =>
        rw [hpl] at hs32 hs30'
        obtain ⟨l3_30, hs30, hl3_eq⟩ := liftTrace30_inv _ l2 l3 _ hs32
        unfold settleTrace at hs30 hs30'
        obtain ⟨post32, hSet32, hl3_30⟩ := collect_inv _ Entry.pool [] l3_30 _ _ hs30
        simp only [List.nil_append] at hl3_30
        obtain ⟨post30, hSet30, hl3'_eq⟩ := collect_inv _ Entry.pool (l1_30 ++ l2_30) l3' _ _ hs30'
        have hPostEq : post30 = post32 := by
          have := Result.ok_injective (hSet30.symm.trans hSet32)
          exact congrArg (fun x => x.2.2) this
        subst post30
        have hEqState : fold32 u s v w lamportPost root.pre l3 = fold u s v w root.pre l3' := by
          rw [hl3_eq, hl3'_eq, fold32_append, fold32_map_liftEntry30, hL2Eq32, hl3_30, fold_append]
          simp [fold_append]
        have hBnd3 : WriteLogInBounds u s v w root.pre l3' := by
          rw [hl3'_eq, writeLogInBounds_append]
          refine ⟨hBnd_l12, hNoW (post32.map Entry.pool) _ ?_⟩
          intro e he; obtain ⟨c, _, rfl⟩ := List.mem_map.mp he; trivial
        exact ⟨fun k => by rw [hEqState]; exact ⟨rfl, rfl⟩, hBnd3,
          fun _ _ => hEqState, (fun h => nomatch h), (fun _ h => nomatch h)⟩
      | Native np =>
        rw [hpl] at hs32 hs30' hPlanW
        obtain ⟨_, va, da, hva, hda, htr, hl3⟩ :=
          settleTrace32_native_inv solana r1 r2 accounts settlementMaster layout.token_start np l2 l3 hs32
        obtain ⟨_, hl3'⟩ :=
          settleTrace_native_empty solana r1 rt2' accounts settlementMaster layout.token_start np (l1_30 ++ l2_30) l3' hs30'
        obtain ⟨_, va', da', hva', hda', hNe, hVLam, hDLam, hSub, hAdd⟩ :=
          plan_withdrawal_native_bounds eqRow pool accounts settlementMaster inputs.master inputs.request
            layout.token_start inputs.hints is_native rent np hPlanW
        have hVaEq : va' = va := Result.ok_injective (hva'.symm.trans hva)
        have hDaEq : da' = da := Result.ok_injective (hda'.symm.trans hda)
        subst va'; subst da'
        have hI1 : (Std.Usize.wrapping_add layout.token_start 1#usize).val = layout.token_start.val + 1 :=
          usize_wrapping_add_small_val_d32 layout.token_start 1#usize hs12 (by decide)
        have hSt2V : fold32 u s v w lamportPost root.pre l2 va.key = root.pre va.key :=
          hBeforeAt2 layout.token_start va (Nat.le_refl _) hva
        have hSt2D : fold32 u s v w lamportPost root.pre l2 da.key = root.pre da.key :=
          hBeforeAt2 (Std.Usize.wrapping_add layout.token_start 1#usize) da (by omega) hda
        have hVLamEq : np.vault_before = (root.pre va.key).copied_lamports :=
          (lamportsCarried va np.vault_before hVLam).trans (hEntryLamports layout.token_start va hva)
        have hDLamEq : np.destination_before = (root.pre da.key).copied_lamports :=
          (lamportsCarried da np.destination_before hDLam).trans
            (hEntryLamports (Std.Usize.wrapping_add layout.token_start 1#usize) da hda)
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
        refine ⟨fun k => ?_, by rw [hl3']; exact hBnd_l12,
          (fun _ h => nomatch h), (fun h => nomatch h), fun wp' hEq => ?_⟩
        · rw [hFold3, hl3', ← hL2Eq32]; exact hPresAll k
        · have hWpEq : np = wp' := by injection hEq with h1; injection h1
          subst hWpEq
          exact ⟨va, da, hva, hda, by rw [hFold3, hDeb, hSt2V], fun k' hk1 hk2 => by rw [hFold3, hFrame k' hk1 hk2]⟩
  -- Step 4: Compare `l4` (32) vs `l4'` (30)
  have hStep4 :
      (∀ k, (fold32 u s v w lamportPost root.pre l4 k).copied_owner = (fold u s v w root.pre l4' k).copied_owner ∧
            (fold32 u s v w lamportPost root.pre l4 k).copied_data = (fold u s v w root.pre l4' k).copied_data) ∧
      WriteLogInBounds u s v w root.pre l4' := by
    cases hfp : feePlan with
    | none =>
      rw [hfp] at hf32 hf30'
      rw [← hf32.2, hf30'.2]
      exact ⟨hStep3.1, hStep3.2.1⟩
    | some fp =>
      cases fp with
      | Spl sp =>
        rw [hfp] at hf32 hf30' hPlanF
        -- If `feePlan = some (.Spl sp)`, then `plan` cannot be `some (.Native _)` (same `is_native`)
        have hStateEq3 : fold32 u s v w lamportPost root.pre l3 = fold u s v w root.pre l3' := by
          cases hpl : plan with
          | none => exact hStep3.2.2.2.1 hpl
          | some wp =>
            cases wp with
            | Spl spw => exact hStep3.2.2.1 spw hpl
            | Native npw =>
              -- Contradiction: `npw` implies `is_native_p = true`, whereas `sp` implies `is_native_p = false`
              rw [hpl] at hPlanW_p hPlanF
              obtain ⟨hNatT, _⟩ := plan_withdrawal_native_bounds eqRow pool accounts settlementMaster
                inputs.master inputs.request layout.token_start inputs.hints is_native_p rent npw hPlanW_p
              subst hNatT
              exfalso
              unfold pair_forest.plan_terminal_fee_after_withdrawal_v1 at hPlanF
              cases hhf : inputs.has_fee with
              | false => rw [hhf] at hPlanF; simp at hPlanF
              | true =>
                rw [hhf] at hPlanF
                simp only [↓reduceIte] at hPlanF
                obtain ⟨r, hR, hPlanF⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hPlanF
                cases r with
                | Err _ =>
                  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hPlanF
                  exact absurd hPlanF (from_residual_ne_ok_d32 _ _ _)
                | Ok val =>
                  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hPlanF
                  obtain ⟨_, _, _, _, _, _, rawFee, hVal, _⟩ :=
                    plan_terminal_fee_native_spec pool accounts settlementMaster inputs.master
                      inputs.request layout.token_start inputs.hints inputs.withdrawal rent val hR
                  subst hVal
                  obtain ⟨o1, _, hPlanF⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hPlanF
                  cases o1 with
                  | none => obtain ⟨_, _, hE⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hPlanF; cases Result.ok_injective hE
                  | some _ =>
                    obtain ⟨o2, _, hPlanF⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hPlanF
                    cases o2 with
                    | none => obtain ⟨_, _, hE⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hPlanF; cases Result.ok_injective hE
                    | some _ =>
                      obtain ⟨_, _, hPlanF⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hPlanF
                      split at hPlanF
                      · obtain ⟨_, _, hE⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hPlanF; cases Result.ok_injective hE
                      · cases core.result.Result.Ok.inj (Result.ok_injective hPlanF)
        obtain ⟨l4_30, hf30, hl4_eq⟩ := liftTrace30_inv _ l3 l4 _ hf32
        unfold feeTrace at hf30 hf30'
        obtain ⟨post32, hFee32, hl4_30⟩ := collect_inv _ Entry.pool [] l4_30 _ _ hf30
        simp only [List.nil_append] at hl4_30
        obtain ⟨post30, hFee30, hl4'_eq⟩ := collect_inv _ Entry.pool l3' l4' _ _ hf30'
        cases r2; cases rt2'
        have hPostEq : post30 = post32 := by
          have := Result.ok_injective (hFee30.symm.trans hFee32)
          exact congrArg (fun x => x.2.2) this
        subst post30
        have hEq4 : fold32 u s v w lamportPost root.pre l4 = fold u s v w root.pre l4' := by
          rw [hl4_eq, hl4'_eq, fold32_append, fold32_map_liftEntry30, hStateEq3, hl4_30, fold_append]
        have hBnd4 : WriteLogInBounds u s v w root.pre l4' := by
          rw [hl4'_eq, writeLogInBounds_append]
          refine ⟨hStep3.2.1, hNoW (post32.map Entry.pool) _ ?_⟩
          intro e he; obtain ⟨c, _, rfl⟩ := List.mem_map.mp he; trivial
        exact ⟨fun k => by rw [hEq4]; exact ⟨rfl, rfl⟩, hBnd4⟩
      | Native fnp =>
        rw [hfp] at hf32 hf30' hPlanF
        obtain ⟨_, va, pa, hva, hpa, htr, hl4⟩ :=
          feeTrace32_native_inv solana r2 () accounts settlementMaster layout.token_start inputs.withdrawal fnp l3 l4 hf32
        obtain ⟨_, hl4'⟩ :=
          feeTrace_native_empty solana rt2' sOutT accounts settlementMaster layout.token_start inputs.withdrawal fnp l3' l4' hf30'
        obtain ⟨_, _, va', pa', hva', hpa', hNe, hPLam, hAddP, hVMatch⟩ :=
          plan_fee_after_native_bounds eqRow pool accounts settlementMaster inputs.master inputs.request
            layout.token_start inputs.hints inputs.withdrawal inputs.has_fee is_native_p plan fnp rent hPlanW_p hPlanF
        have hVaEq : va' = va := Result.ok_injective (hva'.symm.trans hva)
        have hPaEq : pa' = pa := Result.ok_injective (hpa'.symm.trans hpa)
        subst va'; subst pa'
        let pIdx : Usize := Std.Usize.wrapping_add layout.token_start (if inputs.withdrawal then 2#usize else 1#usize)
        have hPIdxVal : pIdx.val = layout.token_start.val + (if inputs.withdrawal then 2 else 1) := by
          cases hwd : inputs.withdrawal with
          | false =>
            simp only [pIdx, hwd, Bool.false_eq_true, ↓reduceIte]
            exact usize_wrapping_add_small_val_d32 layout.token_start 1#usize hs12 (by decide)
          | true =>
            simp only [pIdx, hwd, ↓reduceIte]
            exact usize_wrapping_add_small_val_d32 layout.token_start 2#usize hs12 (by decide)
        have hPLamEq : fnp.destination_before = (root.pre pa.key).copied_lamports :=
          (lamportsCarried pa fnp.destination_before hPLam).trans (hEntryLamports pIdx pa hpa)
        have hSt3Bounds : fnp.amount.val ≤ (fold32 u s v w lamportPost root.pre l3 va.key).copied_lamports.val ∧
            (fold32 u s v w lamportPost root.pre l3 pa.key).copied_lamports.val + fnp.amount.val < 2 ^ 64 := by
          revert hs32 hStep3 hPlanW_p hVMatch
          cases plan with
          | none =>
            intro hs32 _ _ hVMatch
            obtain ⟨_, hl3⟩ := settleTrace32_none_inv solana r1 r2 accounts settlementMaster layout.token_start l2 l3 hs32
            have hSt3V : fold32 u s v w lamportPost root.pre l3 va.key = root.pre va.key := by
              rw [hl3]; exact hBeforeAt2 layout.token_start va (Nat.le_refl _) hva
            have hSt3P : fold32 u s v w lamportPost root.pre l3 pa.key = root.pre pa.key := by
              rw [hl3]; exact hBeforeAt2 pIdx pa (by cases hwd : inputs.withdrawal <;> simp [hwd] at hPIdxVal <;> omega) hpa
            have hVLamEq : fnp.vault_before = (root.pre va.key).copied_lamports :=
              (lamportsCarried va fnp.vault_before hVMatch.1).trans (hEntryLamports layout.token_start va hva)
            rw [hSt3V, hSt3P, ← hVLamEq, ← hPLamEq]
            exact ⟨hVMatch.2, hAddP⟩
          | some wp =>
            cases wp with
            | Spl _ => intro _ _ _ hVMatch; exact False.elim hVMatch
            | Native nwp =>
              intro _ hPlanW_p hStep3 hVMatch
              obtain ⟨vb, hVbLam, hVbLe⟩ := hVMatch
              obtain ⟨va2, da2, hva2, hda2, hDeb3, hFr3⟩ := hStep3.2.2.2.2 nwp rfl
              have hVa2Eq : va2 = va := Result.ok_injective (hva2.symm.trans hva)
              subst va2
              have hVLamEq : vb = (root.pre va.key).copied_lamports :=
                (lamportsCarried va vb hVbLam).trans (hEntryLamports layout.token_start va hva)
              have hWithTrue : inputs.withdrawal = true :=
                load_terminal_withdrawal_of_native_plan_d32 pool accounts data inputs settlementMaster
                  layout.token_start is_native_p rent nwp hload hPlanW_p
              have hI1 : (Std.Usize.wrapping_add layout.token_start 1#usize).val = layout.token_start.val + 1 :=
                usize_wrapping_add_small_val_d32 layout.token_start 1#usize hs12 (by decide)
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
        refine ⟨fun k => ?_, by rw [hl4']; exact hStep3.2.1⟩
        rw [hFold4, hl4']
        exact ⟨(hPresAll k).1.trans (hStep3.1 k).1, (hPresAll k).2.trans (hStep3.1 k).2⟩
  -- Step 5: Match `terminalWrites` (`wLog`) via `terminalWrites_shift` and `write_only_log_preserves_data_owner_eq`!
  have hLog30Eq : log30 = l4' ++ wLog := by
    have hSh := terminalWrites_shift_ok accounts layout inputs.lane verified image created wLog l4' hw30
    exact (Prod.mk.inj (Result.ok_injective (hw30'.symm.trans hSh))).2
  have hValidW := terminalWrites_only_writes accounts layout inputs.lane verified image created wLog hw30
  obtain ⟨hBndW30', hFoldEq5⟩ :=
    write_only_log_preserves_data_owner_eq u s v w writeData wLog hValidW
      (fold32 u s v w lamportPost root.pre l4) (fold u s v w root.pre l4')
      hStep4.1 hBndW30
  have hBndLog30 : WriteLogInBounds u s v w root.pre log30 := by
    rw [hLog30Eq, writeLogInBounds_append]
    exact ⟨hStep4.2, hBndW30'⟩
  refine ⟨log30, hRun30, hBndLog30, ?_⟩
  intro hSucc l' ⟨st', hRun'⟩ k
  have hSame : l' = log30 := (Prod.mk.inj (Result.ok_injective (hRun'.symm.trans hRun30))).2
  subst hSame
  have hEnd32 := hFaith32 hSucc () log32 hRun32
  unfold Endpoint32 at hEnd32
  rw [hEnd32, hLog32Eq, hLog30Eq, fold32_append, fold32_map_liftEntry30, fold_append]
  exact hFoldEq5 k

#print axioms processAt7_dispatch_faithful_f16
#print axioms initialize_load_terminal_ne
#print axioms deposit_load_terminal_ne
#print axioms checkpoint_load_terminal_ne
#print axioms run32_to_run30_data_owner

end AspisE2E.PoolDispatch32
end
