import E2EPortHM2Tree
import E2EPortH2Tree

/-!
# E2EPortHM2TermShape: the row on the `Entry32` log of a terminal run gives the row on the `Entry` log of `runS`

Copy of `run32_to_run30_data_ownerS` (`E2EPortH2Tree`) with the extra hypotheses `ZeroAssignCpiLog32` on the `Entry32` log
and `Entry32CpiOk`, and the extra conclusions `ZeroAssignCpiLog` and `EntryCpiOk` on the `Entry` log `log30`.  The log shapes
are `l4 = lift l4' ++ Ts` with `Ts` only lamport transfers (native settle and fee); a native settle transfer is never followed by an
SPL fee CPI (`hNoMix`, from the plan lemmas already used by the original).  No `sorry`, no `native_decide`, no new axiom.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace AspisE2E.PortH.M2

open Aeneas Aeneas.Std AspisX2
open AspisRefine.Pool.Combined30 AspisRefine.Pool.Combined32 AspisRefine.Pool.Faithful31 AspisRefine.Pool.Faithful32
open AspisE2E.PortH.G3 AspisE2E.PortH.M1
open AspisRefine AspisRefine.Pool AspisRefine.Pool.Logged28 AspisRefine.NativeSol

theorem zeroAssignCpiLog32_append {R : Type} (pool : solana_pubkey.Pubkey) (u : InvocationPostState)
    (s : SignedInvocationPostState) (v : InvocationPostState) (w : WriteDataPostState)
    (lp : TransferLamportsPostState) :
    ∀ (st : PhysicalAccountState) (a b : List (Entry32 R)),
      ZeroAssignCpiLog32 pool u s v w lp st (a ++ b) ↔
        ZeroAssignCpiLog32 pool u s v w lp st a ∧ ZeroAssignCpiLog32 pool u s v w lp (fold32 u s v w lp st a) b := by
  intro st a
  induction a generalizing st with
  | nil => intro b; exact ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  | cons e rest ih =>
    intro b
    simp only [List.cons_append, ZeroAssignCpiLog32]
    have hf : fold32 u s v w lp st (e :: rest) = fold32 u s v w lp (effect32 u s v w lp st e) rest := rfl
    rw [hf, ih (effect32 u s v w lp st e) b]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩⟩

theorem zeroAssignCpiLog_ofWrites {R : Type} (pool : solana_pubkey.Pubkey) (u : InvocationPostState)
    (s : SignedInvocationPostState) (v : InvocationPostState) (w : WriteDataPostState) :
    ∀ (st : PhysicalAccountState) (ws : List (Entry R)),
      (∀ e ∈ ws, ∃ a lo hi b ans, e = Entry.WRITE a lo hi b ans) → ZeroAssignCpiLog pool u s v w st ws := by
  intro st ws
  induction ws generalizing st with
  | nil => intro _; trivial
  | cons e rest ih =>
    intro h
    refine ⟨?_, ih _ (fun e' he' => h e' (List.mem_cons_of_mem _ he'))⟩
    obtain ⟨a, lo, hi, b, ans, rfl⟩ := h e (List.mem_cons_self ..)
    exact trivial

theorem cpiOk_of_lift {R : Type} {e : Entry R} (h : Entry32CpiOk (liftEntry30 e)) : EntryCpiOk e := by
  cases e <;> exact h

end AspisE2E.PortH.M2

namespace AspisE2E.PortH.M2.TS
open AspisE2E.PoolDispatch32 AspisE2E.ForestBase AspisE2E.CheckpointRoots AspisE2E.PoolDispatch32.PortS AspisE2E.ForestBase.PortS AspisE2E.PortH.G3 AspisE2E.PortH.M1 AspisE2E.PortH.M2
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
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
open AspisE2E.PortH AspisE2E.OracleRow
open AspisRefine.Pool.Combined30.PortS AspisRefine.State.MarkerFold33.PortS AspisRefine.Pool.VaultConfig.Write6.PortS AspisRefine.Pool.Combined32.PortS AspisX2.PortS AspisRefine.Pool.InvocationEnv7.PortS AspisE2E.ForestBase.PortS
variable {sp : TerminalSpec}

-- source proofs/end-to-end/E2EPoolDispatch32.lean:137-144 (AspisE2E.PoolDispatch32.from_residual_ne_ok_d32)
private theorem from_residual_ne_ok_d32 {T E F : Type}
    (inst : core.convert.From F E) (err : E) (v : T) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T inst
      (core.result.Result.Err err) ≠ .ok (.Ok v) := by
  intro h
  unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at h
  obtain ⟨_, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  cases Result.ok_injective h

-- source proofs/end-to-end/E2EPoolDispatch32.lean:146-155 (AspisE2E.PoolDispatch32.proj_trace32_ok)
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

-- source proofs/end-to-end/E2EPoolDispatch32.lean:157-264 (AspisE2E.PoolDispatch32.processAt7_dispatch_faithful_f16)
/-- **Per-invocation unified entrypoint dispatch + derived per-handler faithfulness + Ok lemma**:
Given ONLY per-invocation `processAt7 env program accounts data = .ok (.Ok ())` and ADOPTED
`AspisContracts.RuntimeFaithfulPool33 env`, proves that EXACTLY ONE of the four real handlers
(`initialize`, `checkpoint`, `deposit`, `terminal`) succeeded under `env`'s `Clock`/`Rent`,
derives its per-handler faithfulness, and attaches `processTraceAt7_logged_writes_and_transfers_ok`
(confirming every logged `.WRITE` and `.TRANSFER_LAMPORTS` entry succeeded with `Ok ()`).
ZERO 0-argument `runtime_stack_height_v1`, `Clock.get`, or `Rent.get` constants! -/
theorem processAt7_dispatch_faithful_f16S
    (env : InvocationSyscalls7)
    (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (lamportPost : AspisRefine.NativeSol.TransferLamportsPostState)
    (root : Execution21)
    (hProc : (processAt7V sp.host) env program accounts data = .ok (.Ok ()))
    (hFaith : RuntimeFaithfulPool33S (sp := sp) env program accounts data u s v w lamportPost root) :
    (∃ rent log30,
      env.rent = .ok (.Ok rent) ∧
      initializeTrace solana program accounts data rent () [] = .ok ((.Ok (), ()), log30) ∧
      processTraceAt7S (sp := sp) env program accounts data [] = .ok (.Ok (), log30.map liftEntry30) ∧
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
      processTraceAt7S (sp := sp) env program accounts data [] = .ok (.Ok (), log30.map liftEntry30) ∧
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
      processTraceAt7S (sp := sp) env program accounts data [] = .ok (.Ok (), log30.map liftEntry30) ∧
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
      run32S (sp := sp) solana program accounts data clock.slot rent () [] = .ok ((.Ok (), ()), log32) ∧
      processTraceAt7S (sp := sp) env program accounts data [] = .ok (.Ok (), log32) ∧
      (processTerminalV sp.host) solana program accounts data clock.slot rent () =
        .ok (.Ok (), ()) ∧
      RuntimeFaithful32S (sp := sp) solana program accounts data clock.slot rent () u s v w lamportPost root ∧
      ((∀ a start stop bytes ans,
          Entry32.WRITE a start stop bytes ans ∈ log32 →
          ans = .Ok () ∧ account_write.write_account_data_v1 a start stop bytes = .ok (.Ok ())) ∧
       (∀ fromAcc toAcc amount ans,
          Entry32.TRANSFER_LAMPORTS fromAcc toAcc amount ans ∈ log32 →
          ans = .Ok () ∧ account_write.transfer_lamports_v1 fromAcc toAcc amount = .ok (.Ok ())))) := by
  obtain ⟨log, hTr⟩ := (processAt7_success_loggedS (sp := sp)) env program accounts data hProc
  have hOkLog := (processTraceAt7_logged_writes_and_transfers_okS (sp := sp)) env program accounts data log hTr
  cases (processTraceAt7_casesS (sp := sp)) env program accounts data log hTr with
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

-- source proofs/end-to-end/E2EPoolDispatch32.lean:624-632 (AspisE2E.PoolDispatch32.usize_wrapping_add_small_val_d32)
private theorem usize_wrapping_add_small_val_d32 (a b : Usize) (ha : a.val ≤ 12) (hb : b.val ≤ 2) :
    (Std.Usize.wrapping_add a b).val = a.val + b.val := by
  have hbits : 32 ≤ System.Platform.numBits := by
    rcases System.Platform.numBits_eq with h | h <;> omega
  have hlt : a.val + b.val < 2 ^ System.Platform.numBits := by
    have hpow : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := Nat.pow_le_pow_right (by decide) hbits
    omega
  change (a.val + b.val) % 2 ^ System.Platform.numBits = a.val + b.val
  exact Nat.mod_eq_of_lt hlt

-- source proofs/end-to-end/E2EPoolDispatch32.lean:634-657 (AspisE2E.PoolDispatch32.load_terminal_withdrawal_of_native_plan_d32)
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

-- source proofs/end-to-end/E2EPoolDispatch32.lean:659-719 (AspisE2E.PoolDispatch32.terminalWrites_only_writes)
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

-- source proofs/end-to-end/E2EPoolDispatch32.lean:721-777 (AspisE2E.PoolDispatch32.write_only_log_preserves_data_owner_eq)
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

-- source proofs/end-to-end/E2EPoolDispatch32.lean:779-803 (AspisE2E.PoolDispatch32.settleTrace_native_empty)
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

-- source proofs/end-to-end/E2EPoolDispatch32.lean:805-825 (AspisE2E.PoolDispatch32.feeTrace_native_empty)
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

-- source proofs/end-to-end/E2EPoolDispatch32.lean:827-863 (AspisE2E.PoolDispatch32.terminal_source_stages_exact)
/-- `terminal_source_stages` retaining `Slice.index_usize accounts 0#usize = .ok master` and
`encoded_marker marker = .ok image`. -/
private theorem terminal_source_stages_exactS {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent) (r s : R)
    (hostOut : Unit) (out : List (Entry R))
    (h : terminalTraceS (sp := sp) inst program accounts data slot rent r () [] = .ok ((.Ok (), s, hostOut), out)) :
    ∃ inputs layout marker plan feePlan created r1 r2 verified host1 master image l1 l2 l3 l4,
      pair_forest.load_terminal_inputs_v1 program accounts data = .ok (.Ok inputs) ∧
      prepareTrace inst program accounts inputs rent r [] = .ok ((.Ok (layout, marker, plan, feePlan, created), r1), l1) ∧
      verifyTraceS (sp := sp) program accounts inputs layout slot () l1 = .ok ((.Ok verified, host1), l2) ∧
      Slice.index_usize accounts 0#usize = .ok master ∧
      settleTrace inst r1 accounts master layout.token_start plan l2 = .ok ((.Ok (), r2), l3) ∧
      (match feePlan with
       | none => r2 = s ∧ l4 = l3
       | some p => feeTrace inst r2 accounts master layout.token_start inputs.withdrawal p l3 =
           .ok ((.Ok (), s), l4)) ∧
      nullifier.PlannedPairForestNullifierMarkerV1.impl.encoded_marker marker = .ok image ∧
      terminalWrites accounts layout inputs.lane verified image created l4 = .ok (.Ok (), out) := by
  unfold terminalTraceS at h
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

-- source proofs/end-to-end/E2EPoolDispatch32.lean:877-880 (AspisE2E.PoolDispatch32.TraceShift)
private def TraceShift {R A : Type} (t : Trace R A) : Prop :=
  ∀ (a : A) (init d : List (Entry R)), t init = .ok (a, d) →
    ∃ d0, t [] = .ok (a, d0) ∧ d = init ++ d0 ∧
    ∀ init', t init' = .ok (a, init' ++ d0)

-- source proofs/end-to-end/E2EPoolDispatch32.lean:882-888 (AspisE2E.PoolDispatch32.traceShift_plain)
private theorem traceShift_plain {R A : Type} (m : Aeneas.Std.Result A) :
    TraceShift (R := R) (plain m) := by
  intro a init d h
  unfold plain at h ⊢
  obtain ⟨a', hm, heq⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  rcases Prod.mk.inj (Result.ok_injective heq) with ⟨rfl, rfl⟩
  exact ⟨[], by simp [hm, bind_ok], by simp, fun init' => by simp [hm, bind_ok]⟩

-- source proofs/end-to-end/E2EPoolDispatch32.lean:890-896 (AspisE2E.PoolDispatch32.traceShift_emit)
private theorem traceShift_emit {R A : Type} (m : Aeneas.Std.Result A) (rec : A → Entry R) :
    TraceShift (emit m rec) := by
  intro a init d h
  unfold emit at h ⊢
  obtain ⟨a', hm, heq⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  rcases Prod.mk.inj (Result.ok_injective heq) with ⟨rfl, rfl⟩
  exact ⟨[rec a'], by simp [hm, bind_ok], rfl, fun init' => by simp [hm, bind_ok]⟩

-- source proofs/end-to-end/E2EPoolDispatch32.lean:898-905 (AspisE2E.PoolDispatch32.traceShift_collect)
private theorem traceShift_collect {R A S E : Type}
    (f : Aeneas.Std.Result (A × (S × List E))) (rec : E → Entry R) :
    TraceShift (R := R) (collect f rec) := by
  intro a init d h
  unfold collect at h ⊢
  obtain ⟨⟨a', s', calls⟩, hf, heq⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  rcases Prod.mk.inj (Result.ok_injective heq) with ⟨rfl, rfl⟩
  exact ⟨calls.map rec, by simp [hf, bind_ok], rfl, fun init' => by simp [hf, bind_ok]⟩

-- source proofs/end-to-end/E2EPoolDispatch32.lean:907-917 (AspisE2E.PoolDispatch32.traceShift_bind)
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

-- source proofs/end-to-end/E2EPoolDispatch32.lean:919-937 (AspisE2E.PoolDispatch32.traceShift_rootWrites)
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

-- source proofs/end-to-end/E2EPoolDispatch32.lean:939-996 (AspisE2E.PoolDispatch32.traceShift_terminalWrites)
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

-- source proofs/end-to-end/E2EPoolDispatch32.lean:998-1008 (AspisE2E.PoolDispatch32.terminalWrites_shift_ok)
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

-- source proofs/end-to-end/E2EPoolDispatch32.lean:1010-1012 (AspisE2E.PoolDispatch32.TraceOnly)
private def TraceOnly {R A : Type} (P : Entry R → Prop) (t : Trace R A) : Prop :=
  ∀ (a : A) (init d : List (Entry R)), t init = .ok (a, d) →
    (∀ e ∈ init, P e) → ∀ e ∈ d, P e

-- source proofs/end-to-end/E2EPoolDispatch32.lean:1014-1020 (AspisE2E.PoolDispatch32.traceOnly_plain)
private theorem traceOnly_plain {R A : Type} (P : Entry R → Prop) (m : Aeneas.Std.Result A) :
    TraceOnly P (plain m) := by
  intro a init d h hInit
  unfold plain at h
  obtain ⟨_, _, heq⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  rcases Prod.mk.inj (Result.ok_injective heq) with ⟨_, rfl⟩
  exact hInit

-- source proofs/end-to-end/E2EPoolDispatch32.lean:1022-1032 (AspisE2E.PoolDispatch32.traceOnly_collect)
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

-- source proofs/end-to-end/E2EPoolDispatch32.lean:1034-1040 (AspisE2E.PoolDispatch32.traceOnly_bind)
private theorem traceOnly_bind {R A B : Type} (P : Entry R → Prop) (t : Trace R A) (f : A → Trace R B)
    (ht : TraceOnly P t) (hf : ∀ a, TraceOnly P (f a)) :
    TraceOnly P (StateT.bind t f) := by
  intro b init d h hInit
  unfold StateT.bind at h
  obtain ⟨⟨a, mid⟩, h1, h2⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  exact hf a b mid d h2 (ht a init mid h1 hInit)

-- source proofs/end-to-end/E2EPoolDispatch32.lean:1042-1061 (AspisE2E.PoolDispatch32.traceShift_hostVerify)
private theorem traceShift_hostVerifyS {R : Type}
    (host : pair_forest.SolanaPairForestTerminalHostV1) (pool : solana_pubkey.Pubkey)
    (ai ai1 ai2 : solana_account_info.AccountInfo) (pol : aspis_statement.pool_v1.format.VerifierPolicyV1)
    (s : Slice solana_account_info.AccountInfo) (ai3 ai4 : solana_account_info.AccountInfo)
    (s1 : Slice solana_account_info.AccountInfo)
    (req : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1) (slot : U64) :
    TraceShift (R := R) (hostVerifyS (sp := sp) host pool ai ai1 ai2 pol s ai3 ai4 s1 req slot) ∧
    TraceOnly (R := R) (fun e => ∃ c, e = .verifier c) (hostVerifyS (sp := sp) host pool ai ai1 ai2 pol s ai3 ai4 s1 req slot) := by
  unfold hostVerifyS dispatchTraceS verifierStageS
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

-- source proofs/end-to-end/E2EPoolDispatch32.lean:1063-1201 (AspisE2E.PoolDispatch32.verifyTrace_shift_and_only)
private theorem verifyTrace_shift_and_onlyS {R : Type}
    (pool : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (inputs : pair_forest.TerminalInputsV1) (layout : pair_forest.PairForestSpendLayoutV1)
    (slot : U64) (verified : pair_forest.TerminalVerifiedV1) (host1 : Unit)
    (d : List (Entry R))
    (h : verifyTraceS (sp := sp) pool accounts inputs layout slot () [] = .ok ((.Ok verified, host1), d)) :
    (∀ init, verifyTraceS (sp := sp) pool accounts inputs layout slot () init = .ok ((.Ok verified, host1), init ++ d)) ∧
    (∀ e ∈ d, ∃ c, e = .verifier c) := by
  have hContShift : ∀ (ai ai1 ai2 : solana_account_info.AccountInfo)
      (s : Slice solana_account_info.AccountInfo) (ai3 ai4 : solana_account_info.AccountInfo)
      (s1 : Slice solana_account_info.AccountInfo),
      TraceShift (R := R) (StateT.bind (hostVerifyS (sp := sp) () pool ai ai1 ai2 inputs.master.verifier_policy s ai3 ai4 s1 inputs.request slot) fun p =>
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
    refine traceShift_bind _ _ ((traceShift_hostVerifyS (sp := sp)) () pool ai ai1 ai2 inputs.master.verifier_policy s ai3 ai4 s1 inputs.request slot).1 fun _ =>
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
        (StateT.bind (hostVerifyS (sp := sp) () pool ai ai1 ai2 inputs.master.verifier_policy s ai3 ai4 s1 inputs.request slot) fun p =>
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
    refine traceOnly_bind _ _ _ ((traceShift_hostVerifyS (sp := sp)) () pool ai ai1 ai2 inputs.master.verifier_policy s ai3 ai4 s1 inputs.request slot).2 fun _ =>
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
  have hShift : TraceShift (R := R) (verifyTraceS (sp := sp) pool accounts inputs layout slot ()) := by
    unfold verifyTraceS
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
  have hOnly : TraceOnly (fun e => ∃ c, e = .verifier c) (verifyTraceS (sp := sp) (R := R) pool accounts inputs layout slot ()) := by
    unfold verifyTraceS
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

-- source proofs/end-to-end/E2EPoolDispatch32.lean:1203-1614 (AspisE2E.PoolDispatch32.run32_to_run30_data_owner)
/-- **Exact `run32 → run30` data-and-owner bridge** (SPL and Native SOL uniformly):
from a successful `run32`, `RuntimeFaithful32`, `WriteLogInBounds32`, and the adopted
lamport/write/CPI-frame contracts, derives a matching `Combined30.run` log `log30` satisfying
BOTH `WriteLogInBounds` and `DataOwnerFaithfulTerminal`. -/
theorem run32_to_run30_data_owner_rowS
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
    (verifierBoundary : VRBoundary sp.vr invoke)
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
    (hRun32 : run32S (sp := sp) solana pool accounts data slot rent () [] = .ok ((.Ok (), ()), log32))
    (hFaith32 : RuntimeFaithful32S (sp := sp) solana pool accounts data slot rent ()
      u s v w lamportPost root)
    (hBounds32 : WriteLogInBounds32 u s v w lamportPost root.pre log32)
    (hZ32 : ZeroAssignCpiLog32 pool u s v w lamportPost root.pre log32)
    (hOk32 : ∀ e ∈ log32, Entry32CpiOk e) :
    ∃ log30,
      runS (sp := sp) solana pool accounts data slot rent () [] = .ok ((.Ok (), ()), log30) ∧
      WriteLogInBounds u s v w root.pre log30 ∧
      DataOwnerFaithfulTerminalS (sp := sp) solana pool accounts data slot rent () u s v w root ∧
      ZeroAssignCpiLog pool u s v w root.pre log30 ∧ (∀ e ∈ log30, EntryCpiOk e) := by
  have hProc : (processTerminalV sp.host) solana pool accounts data slot rent () =
      .ok (.Ok (), ()) :=
    proj_trace32_ok ((run32_simulationS (sp := sp)) solana pool accounts data slot rent () []) hRun32
  have hSim30 := (run_simulationS (sp := sp)) solana pool accounts data slot rent () []
  unfold Projects at hSim30
  rw [hProc] at hSim30
  obtain ⟨⟨ans30, log30⟩, hRun30', hEq30⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hSim30
  have hAns30 : ans30 = (.Ok (), ()) := Result.ok_injective hEq30
  subst hAns30
  obtain ⟨inputs, layout, ready, plan, feePlan, created, r1, r2, verified, host1, settlementMaster, image,
    l1, l2, l3, l4, hload, hp32, hv32, hMasterIdx, hs32, hf32, himg, hw32⟩ :=
    (run32_stagesS (sp := sp)) solana pool accounts data slot rent () () log32 hRun32
  have hRun30 := hRun30'
  unfold runS at hRun30'
  obtain ⟨⟨⟨ansT, sOutT, hostOutT⟩, lOutT⟩, hTerm30, hBind30⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hRun30'
  have hP30 := Prod.mk.inj (Result.ok_injective hBind30)
  have hAnsOk : ansT = .Ok () := (Prod.mk.inj hP30.1).1
  have hLogOut : lOutT = log30 := hP30.2
  subst hAnsOk; subst lOutT
  obtain ⟨inputs', layout', ready', plan', feePlan', created', rt1', rt2', verified', host1', settleMaster', image',
    l1', l2', l3', l4', hload', hp30', hv30', hMasterIdx', hs30', hf30', himg', hw30'⟩ :=
    (terminal_source_stages_exactS (sp := sp)) solana pool accounts data slot rent () sOutT hostOutT log30 hTerm30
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
    (verifyTrace_shift_and_onlyS (sp := sp)) pool accounts inputs layout slot verified host1 l2_30 hv30
  have hVerShift : verifyTraceS (sp := sp) pool accounts inputs layout slot () l1_30 =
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
    (verifier_foldS (sp := sp)) metas invoke verifierBoundary u s v w verifierFrame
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
  have hNoMix : ∀ (npw : vault.NativeWithdrawalTransferPlanV1) (spf : vault.LegacyWithdrawalTransferPlanV1),
      plan = some (.Native npw) → feePlan = some (.Spl spf) → False := by
    intro npw spf hpl hfp
    rw [hfp] at hPlanF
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
  have hL2lift : l2 = (l1_30 ++ l2_30).map liftEntry30 := by rw [hl2_eq, hl1_eq, List.map_append]
  have hSh3 : ∃ Ts : List (Entry32 Unit), (∀ e ∈ Ts, ∃ a b c d, e = Entry32.TRANSFER_LAMPORTS a b c d) ∧
      l3 = l3'.map liftEntry30 ++ Ts ∧ ((plan = none ∨ ∃ sp'', plan = some (.Spl sp'')) → Ts = []) := by
    cases hpl : plan with
    | none =>
      rw [hpl] at hs32 hs30'
      obtain ⟨_, hl3⟩ := settleTrace32_none_inv solana r1 r2 accounts settlementMaster layout.token_start l2 l3 hs32
      have hl3' : l3' = l1_30 ++ l2_30 := by
        unfold settleTrace collect at hs30'
        simp only [pair_forest.settle_terminal_withdrawal_v1, bind_ok] at hs30'
        have hp := (Prod.mk.inj (Result.ok_injective hs30')).2
        simpa using hp.symm
      exact ⟨[], fun e h => by simp at h, by rw [hl3, hl3', hL2lift]; simp, fun _ => rfl⟩
    | some wp =>
      cases wp with
      | Spl sp' =>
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
        refine ⟨[], fun e h => by simp at h, ?_, fun _ => rfl⟩
        rw [hl3_eq, hl3'_eq, hl3_30, List.map_append, ← hL2lift]; simp
      | Native np =>
        rw [hpl] at hs32 hs30'
        obtain ⟨_, va, da, _, _, _, hl3⟩ :=
          settleTrace32_native_inv solana r1 r2 accounts settlementMaster layout.token_start np l2 l3 hs32
        obtain ⟨_, hl3'⟩ :=
          settleTrace_native_empty solana r1 rt2' accounts settlementMaster layout.token_start np (l1_30 ++ l2_30) l3' hs30'
        refine ⟨[Entry32.TRANSFER_LAMPORTS va da np.amount (.Ok ())], ?_, ?_, fun h => by rcases h with h | ⟨q, h⟩ <;> simp [hpl] at h⟩
        · intro e he; simp only [List.mem_singleton] at he; exact ⟨_, _, _, _, he⟩
        · rw [hl3, hl3', hL2lift]
  have hShape4 : ∃ Ts : List (Entry32 Unit), (∀ e ∈ Ts, ∃ a b c d, e = Entry32.TRANSFER_LAMPORTS a b c d) ∧
      l4 = l4'.map liftEntry30 ++ Ts := by
    obtain ⟨Ts3, hT3, hl3s, hNat3⟩ := hSh3
    cases hfp : feePlan with
    | none =>
      rw [hfp] at hf32 hf30'
      exact ⟨Ts3, hT3, by rw [← hf32.2, hf30'.2]; exact hl3s⟩
    | some fp =>
      cases fp with
      | Spl spf =>
        rw [hfp] at hf32 hf30'
        have hTs3 : Ts3 = [] := by
          cases hpl : plan with
          | none => exact hNat3 (Or.inl hpl)
          | some wp =>
            cases wp with
            | Spl q => exact hNat3 (Or.inr ⟨q, hpl⟩)
            | Native npw => exact (hNoMix npw spf hpl hfp).elim
        subst hTs3
        obtain ⟨l4_30, hf30, hl4_eq⟩ := liftTrace30_inv _ l3 l4 _ hf32
        unfold feeTrace at hf30 hf30'
        obtain ⟨post32, hFee32, hl4_30⟩ := collect_inv _ Entry.pool [] l4_30 _ _ hf30
        simp only [List.nil_append] at hl4_30
        obtain ⟨post30, hFee30, hl4'_eq⟩ := collect_inv _ Entry.pool l3' l4' _ _ hf30'
        have hPostEq : post30 = post32 := by
          have := Result.ok_injective (hFee30.symm.trans hFee32)
          exact congrArg (fun x => x.2.2) this
        subst post30
        refine ⟨[], fun e h => by simp at h, ?_⟩
        rw [hl4_eq, hl4'_eq, hl4_30, hl3s]; simp
      | Native fnp =>
        rw [hfp] at hf32 hf30'
        obtain ⟨_, va, pa, _, _, _, hl4⟩ :=
          feeTrace32_native_inv solana r2 () accounts settlementMaster layout.token_start inputs.withdrawal fnp l3 l4 hf32
        obtain ⟨_, hl4'⟩ :=
          feeTrace_native_empty solana rt2' sOutT accounts settlementMaster layout.token_start inputs.withdrawal fnp l3' l4' hf30'
        refine ⟨Ts3 ++ [Entry32.TRANSFER_LAMPORTS va pa fnp.amount (.Ok ())], ?_, ?_⟩
        · intro e he
          rcases List.mem_append.mp he with h | h
          · exact hT3 e h
          · simp only [List.mem_singleton] at h; exact ⟨_, _, _, _, h⟩
        · rw [hl4, hl4', hl3s, List.append_assoc]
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
  have hZ30 : ZeroAssignCpiLog pool u s v w root.pre log30 ∧ ∀ e ∈ log30, EntryCpiOk e := by
    obtain ⟨Ts, hTs, hl4s⟩ := hShape4
    have hL32 : log32 = l4'.map liftEntry30 ++ (Ts ++ wLog.map liftEntry30) := by
      rw [hLog32Eq, hl4s, List.append_assoc]
    have hz32 : ZeroAssignCpiLog32 pool u s v w lamportPost root.pre (l4'.map liftEntry30) := by
      rw [hL32] at hZ32
      exact ((zeroAssignCpiLog32_append pool u s v w lamportPost _ _ _).mp hZ32).1
    have hz4 : ZeroAssignCpiLog pool u s v w root.pre l4' :=
      (zeroAssignCpiLog32_map_lift pool u s v w lamportPost l4' root.pre).mp hz32
    have hzW : ZeroAssignCpiLog pool u s v w (fold u s v w root.pre l4') wLog :=
      zeroAssignCpiLog_ofWrites pool u s v w _ wLog (fun e he => by
        obtain ⟨a, lo, hi, b, rfl, _⟩ := hValidW e he; exact ⟨a, lo, hi, b, _, rfl⟩)
    refine ⟨?_, ?_⟩
    · rw [hLog30Eq]; exact (zeroAssignCpiLog_append pool u s v w _ _ _).mpr ⟨hz4, hzW⟩
    · intro e he
      rw [hLog30Eq] at he
      rcases List.mem_append.mp he with h | h
      · have hm : liftEntry30 e ∈ log32 := by
          rw [hL32]; exact List.mem_append_left _ (List.mem_map.mpr ⟨e, h, rfl⟩)
        exact cpiOk_of_lift (hOk32 _ hm)
      · obtain ⟨a, lo, hi, b, rfl, _⟩ := hValidW e h; exact trivial
  refine ⟨log30, hRun30, hBndLog30, ?_, hZ30.1, hZ30.2⟩
  intro hSucc l' ⟨st', hRun'⟩ k
  have hSame : l' = log30 := (Prod.mk.inj (Result.ok_injective (hRun'.symm.trans hRun30))).2
  subst hSame
  have hEnd32 := hFaith32 hSucc () log32 hRun32
  unfold Endpoint32 at hEnd32
  rw [hEnd32, hLog32Eq, hLog30Eq, fold32_append, fold32_map_liftEntry30, fold_append]
  exact hFoldEq5 k

#print axioms run32_to_run30_data_owner_rowS

end AspisE2E.PortH.M2.TS
