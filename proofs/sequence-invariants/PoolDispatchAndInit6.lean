import PoolCombinedNative32
import AspisWithdrawTagFlag26

/-!
Task 3 (`gm-dsinv6`): Real 4-way entrypoint dispatch from
`processor.process_instruction` and `processor.dispatch_pool_instruction_v1`,
covering all four Pool handlers (`initialize` / `AS8I`, `checkpoint` / `AS8C`,
`deposit` / `AS8D`, `terminal` / `ASQ8`), plus proof that `initialize` (`AS8I`,
both SPL and Native) can never satisfy `load_terminal_inputs_v1` (hence emits
no nullifier) and preserves `OccupiedMarker` (via `initialize_root_preserves_occupied_marker`).

Replaces `PoolRootSource4` (which assumed each top-level Pool instruction ran
one of 3 handlers) by a theorem derived directly from the real Pool entrypoint
`processor.process_instruction` and unified faithfulness row `RuntimeFaithfulPool32`.

Zero `sorry`, zero new axioms, zero `native_decide`.
-/

set_option autoImplicit false
noncomputable section

namespace AspisSequenceInvariants.DispatchInit6

open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool AspisRefine.Payment
open AspisRefine.State AspisRefine.State.Log5 AspisRefine.State.Runtime6
open AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30 AspisRefine.Pool.Combined32
open AspisRefine.Pool.Faithful31 AspisRefine.Pool.Faithful32
open AspisRefine.TagFlag26

attribute [local instance] Classical.propDecidable

local notation "solana" =>
  processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-! ## 1. Real 4-Way Entrypoint Dispatch (`process_instruction` / `dispatch_pool_instruction_v1`) -/

private theorem from_residual_ne_ok_d6 {T E F : Type}
    (inst : core.convert.From F E) (err : E) (v : T) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T inst
      (core.result.Result.Err err) ≠ .ok (.Ok v) := by
  intro h
  unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  cases Result.ok_injective h

private theorem bind_plain32_inv {R α β : Type}
    (m : Result α) (f : α → Trace32 R β)
    (s : List (Entry32 R)) (b : β) (sOut : List (Entry32 R))
    (h : StateT.bind (plain32 m) f s = .ok (b, sOut)) :
    ∃ a, m = .ok a ∧ f a s = .ok (b, sOut) := by
  unfold StateT.bind plain32 at h
  obtain ⟨⟨a, s'⟩, hm, hf⟩ := bind_ok_inv _ _ _ h
  obtain ⟨a', hm', heq⟩ := bind_ok_inv _ _ _ hm
  cases Result.ok_injective heq
  exact ⟨a, hm', hf⟩

private theorem bind_trace32_inv {R α β : Type}
    (t : Trace32 R α) (f : α → Trace32 R β)
    (s : List (Entry32 R)) (b : β) (sOut : List (Entry32 R))
    (h : StateT.bind t f s = .ok (b, sOut)) :
    ∃ a s', t s = .ok (a, s') ∧ f a s' = .ok (b, sOut) := by
  unfold StateT.bind at h
  obtain ⟨⟨a, s'⟩, ht, hf⟩ := bind_ok_inv _ _ _ h
  exact ⟨a, s', ht, hf⟩

private theorem plain32_ok_inv {R α : Type} (m : Result α) (s s' : List (Entry32 R)) (a : α)
    (h : plain32 m s = .ok (a, s')) : m = .ok a ∧ s' = s := by
  unfold plain32 at h
  obtain ⟨a', hm, heq⟩ := bind_ok_inv _ _ _ h
  cases Result.ok_injective heq
  exact ⟨hm, rfl⟩

/-- Result of inverting a successful `dispatchTrace32` / `processTrace32` execution:
EXACTLY ONE of the four real Pool handlers ran (`AS8I` initialize, `AS8C` checkpoint,
`AS8D` deposit, or `ASQ8` terminal). -/
inductive DispatchedPoolHandler32
    (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8)
    (log : List (Entry32 processor.SolanaPoolCpiRuntimeV1)) : Prop where
  | init (rent : solana_rent.Rent) (log30 : List (Entry processor.SolanaPoolCpiRuntimeV1))
      (hRent : solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok rent))
      (hTr : initializeTrace solana program accounts data rent () [] = .ok ((.Ok (), ()), log30))
      (hLog : log = log30.map liftEntry30)
      (hProc : pair_forest.process_pair_forest_initialize_with_runtime_v1 solana program accounts
        data rent () = .ok (.Ok (), ())) :
      DispatchedPoolHandler32 program accounts data log
  | checkpoint (rent : solana_rent.Rent) (log30 : List (Entry processor.SolanaPoolCpiRuntimeV1))
      (hRent : solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok rent))
      (hTr : checkpointTrace solana program accounts data rent () [] = .ok ((.Ok (), ()), log30))
      (hLog : log = log30.map liftEntry30)
      (hProc : pair_forest.process_pair_forest_checkpoint_with_runtime_v1 solana program accounts
        data rent () = .ok (.Ok (), ())) :
      DispatchedPoolHandler32 program accounts data log
  | deposit (rent : solana_rent.Rent) (log30 : List (Entry processor.SolanaPoolCpiRuntimeV1))
      (hRent : solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok rent))
      (hTr : depositTrace solana program accounts data rent () [] = .ok ((.Ok (), ()), log30))
      (hLog : log = log30.map liftEntry30)
      (hProc : pair_forest.process_pair_forest_deposit_with_runtime_v1 solana program accounts
        data rent () = .ok (.Ok (), ())) :
      DispatchedPoolHandler32 program accounts data log
  | terminal (clock : solana_clock.Clock) (rent : solana_rent.Rent)
      (hClock : solana_clock.Clock.Insts.Solana_sysvarSysvar.get = .ok (.Ok clock))
      (hRent : solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok rent))
      (hTr : run32 solana program accounts data clock.slot rent () [] = .ok ((.Ok (), ()), log))
      (hProc : pair_forest.process_pair_forest_terminal_v1 solana program accounts
        data clock.slot rent () = .ok (.Ok (), ())) :
      DispatchedPoolHandler32 program accounts data log

private theorem proj_trace30_ok {R : Type}
    {t : Trace R ((core.result.Result Unit solana_program_error.ProgramError) × R)}
    {m : Result ((core.result.Result Unit solana_program_error.ProgramError) × R)}
    {rOut : R} {log30 : List (Entry R)}
    (hSim : Projects Prod.fst (t []) m)
    (hTr : t [] = .ok ((.Ok (), rOut), log30)) :
    m = .ok (.Ok (), rOut) := by
  unfold Projects at hSim
  rw [hTr] at hSim
  simpa only [bind_ok] using hSim.symm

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

/-- Exact 4-way inversion of `dispatchTrace32` on any successful dispatch. -/
theorem dispatchTrace32_cases
    (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8)
    (log : List (Entry32 processor.SolanaPoolCpiRuntimeV1))
    (h : dispatchTrace32 program accounts data [] = .ok (.Ok (.Ok ()), log)) :
    DispatchedPoolHandler32 program accounts data log := by
  unfold dispatchTrace32 at h
  dsimp only [StateT.instMonad, Bind.bind, MonadLift.monadLift, liftM, MonadLiftT.monadLift] at h
  obtain ⟨magic, _, h⟩ := bind_plain32_inv _ _ _ _ _ h
  obtain ⟨s0, _, h⟩ := bind_plain32_inv _ _ _ _ _ h
  obtain ⟨b, _, h⟩ := bind_plain32_inv _ _ _ _ _ h
  cases b with
  | true =>
    simp only [↓reduceIte] at h
    obtain ⟨r, hr, h⟩ := bind_plain32_inv _ _ _ _ _ h
    obtain ⟨cf, hcf, h⟩ := bind_plain32_inv _ _ _ _ _ h
    cases r with
    | Err e =>
      have hcfEq : cf = .Break (.Err e) := Result.ok_injective hcf.symm
      subst cf
      obtain ⟨hBad, _⟩ := plain32_ok_inv _ _ _ _ h
      exact absurd hBad (from_residual_ne_ok_d6 _ _ _)
    | Ok rent =>
      have hcfEq : cf = .Continue rent := Result.ok_injective hcf.symm
      subst cf
      obtain ⟨⟨r1, rtOut⟩, log1, hTr, h⟩ := bind_trace32_inv _ _ _ _ _ h
      obtain ⟨hOk, hLogEq⟩ := plain32_ok_inv _ _ _ _ h
      have hr1 : r1 = .Ok () := core.result.Result.Ok.inj (Result.ok_injective hOk)
      subst hr1; subst hLogEq
      cases rtOut
      obtain ⟨log30, hTr30, hMap⟩ := liftTrace30_inv _ [] log _ hTr
      simp only [List.nil_append] at hMap
      exact .init rent log30 hr hTr30 hMap
        (proj_trace30_ok (initializeTrace_simulation solana program accounts data rent () []) hTr30)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨s1, _, h⟩ := bind_plain32_inv _ _ _ _ _ h
    obtain ⟨b1, _, h⟩ := bind_plain32_inv _ _ _ _ _ h
    cases b1 with
    | true =>
      simp only [↓reduceIte] at h
      obtain ⟨r, hr, h⟩ := bind_plain32_inv _ _ _ _ _ h
      obtain ⟨cf, hcf, h⟩ := bind_plain32_inv _ _ _ _ _ h
      cases r with
      | Err e =>
        have hcfEq : cf = .Break (.Err e) := Result.ok_injective hcf.symm
        subst cf
        obtain ⟨hBad, _⟩ := plain32_ok_inv _ _ _ _ h
        exact absurd hBad (from_residual_ne_ok_d6 _ _ _)
      | Ok rent =>
        have hcfEq : cf = .Continue rent := Result.ok_injective hcf.symm
        subst cf
        obtain ⟨⟨r1, rtOut⟩, log1, hTr, h⟩ := bind_trace32_inv _ _ _ _ _ h
        obtain ⟨hOk, hLogEq⟩ := plain32_ok_inv _ _ _ _ h
        have hr1 : r1 = .Ok () := core.result.Result.Ok.inj (Result.ok_injective hOk)
        subst hr1; subst hLogEq
        cases rtOut
        obtain ⟨log30, hTr30, hMap⟩ := liftTrace30_inv _ [] log _ hTr
        simp only [List.nil_append] at hMap
        exact .checkpoint rent log30 hr hTr30 hMap
          (proj_trace30_ok (checkpointTrace_simulation solana program accounts data rent () []) hTr30)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨s2, _, h⟩ := bind_plain32_inv _ _ _ _ _ h
      obtain ⟨b2, _, h⟩ := bind_plain32_inv _ _ _ _ _ h
      cases b2 with
      | true =>
        simp only [↓reduceIte] at h
        obtain ⟨r, hr, h⟩ := bind_plain32_inv _ _ _ _ _ h
        obtain ⟨cf, hcf, h⟩ := bind_plain32_inv _ _ _ _ _ h
        cases r with
        | Err e =>
          have hcfEq : cf = .Break (.Err e) := Result.ok_injective hcf.symm
          subst cf
          obtain ⟨hBad, _⟩ := plain32_ok_inv _ _ _ _ h
          exact absurd hBad (from_residual_ne_ok_d6 _ _ _)
        | Ok rent =>
          have hcfEq : cf = .Continue rent := Result.ok_injective hcf.symm
          subst cf
          obtain ⟨⟨r1, rtOut⟩, log1, hTr, h⟩ := bind_trace32_inv _ _ _ _ _ h
          obtain ⟨hOk, hLogEq⟩ := plain32_ok_inv _ _ _ _ h
          have hr1 : r1 = .Ok () := core.result.Result.Ok.inj (Result.ok_injective hOk)
          subst hr1; subst hLogEq
          cases rtOut
          obtain ⟨log30, hTr30, hMap⟩ := liftTrace30_inv _ [] log _ hTr
          simp only [List.nil_append] at hMap
          exact .deposit rent log30 hr hTr30 hMap
            (proj_trace30_ok (depositTrace_simulation solana program accounts data rent () []) hTr30)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨s3, _, h⟩ := bind_plain32_inv _ _ _ _ _ h
        obtain ⟨b3, _, h⟩ := bind_plain32_inv _ _ _ _ _ h
        cases b3 with
        | true =>
          simp only [↓reduceIte] at h
          obtain ⟨r, hr, h⟩ := bind_plain32_inv _ _ _ _ _ h
          obtain ⟨cf, hcf, h⟩ := bind_plain32_inv _ _ _ _ _ h
          cases r with
          | Err e =>
            have hcfEq : cf = .Break (.Err e) := Result.ok_injective hcf.symm
            subst cf
            obtain ⟨hBad, _⟩ := plain32_ok_inv _ _ _ _ h
            exact absurd hBad (from_residual_ne_ok_d6 _ _ _)
          | Ok clock =>
            have hcfEq : cf = .Continue clock := Result.ok_injective hcf.symm
            subst cf
            obtain ⟨r1, hr1, h⟩ := bind_plain32_inv _ _ _ _ _ h
            obtain ⟨cf1, hcf1, h⟩ := bind_plain32_inv _ _ _ _ _ h
            cases r1 with
            | Err e =>
              have hcf1Eq : cf1 = .Break (.Err e) := Result.ok_injective hcf1.symm
              subst cf1
              obtain ⟨hBad, _⟩ := plain32_ok_inv _ _ _ _ h
              exact absurd hBad (from_residual_ne_ok_d6 _ _ _)
            | Ok rent =>
              have hcf1Eq : cf1 = .Continue rent := Result.ok_injective hcf1.symm
              subst cf1
              obtain ⟨⟨r2, rtOut⟩, log1, hTr, h⟩ := bind_trace32_inv _ _ _ _ _ h
              obtain ⟨hOk, hLogEq⟩ := plain32_ok_inv _ _ _ _ h
              have hr2 : r2 = .Ok () := core.result.Result.Ok.inj (Result.ok_injective hOk)
              subst hr2; subst hLogEq
              cases rtOut
              exact .terminal clock rent hr hr1 hTr
                (proj_trace32_ok (run32_simulation solana program accounts data clock.slot rent () []) hTr)
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨hBad, _⟩ := plain32_ok_inv _ _ _ _ h
          cases core.result.Result.Ok.inj (Result.ok_injective hBad)

/-- Exact 4-way inversion of `processTrace32` on any successful entrypoint call. -/
theorem processTrace32_cases
    (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8)
    (log : List (Entry32 processor.SolanaPoolCpiRuntimeV1))
    (h : processTrace32 program accounts data [] = .ok (.Ok (), log)) :
    DispatchedPoolHandler32 program accounts data log := by
  unfold processTrace32 at h
  dsimp only [StateT.instMonad, Bind.bind, MonadLift.monadLift, liftM, MonadLiftT.monadLift,
    SeqRight.seqRight] at h
  obtain ⟨_, _, h⟩ := bind_plain32_inv _ _ _ _ _ h
  obtain ⟨_, _, h⟩ := bind_plain32_inv _ _ _ _ _ h
  obtain ⟨_, _, h⟩ := bind_plain32_inv _ _ _ _ _ h
  obtain ⟨r, _, h⟩ := bind_plain32_inv _ _ _ _ _ h
  obtain ⟨cf, hcf, h⟩ := bind_plain32_inv _ _ _ _ _ h
  cases r with
  | Err e =>
    have hcfEq : cf = .Break (.Err e) := Result.ok_injective hcf.symm
    subst cf
    obtain ⟨hBad, _⟩ := plain32_ok_inv _ _ _ _ h
    exact absurd hBad (from_residual_ne_ok_d6 _ _ _)
  | Ok u =>
    have hcfEq : cf = .Continue u := Result.ok_injective hcf.symm
    subst cf
    by_cases hLt : Slice.len data < 4#usize
    · simp only [hLt, ↓reduceIte] at h
      obtain ⟨hBad, _⟩ := plain32_ok_inv _ _ _ _ h
      cases Result.ok_injective hBad
    · simp only [hLt, ↓reduceIte] at h
      obtain ⟨r1, log1, hDisp, h⟩ := bind_trace32_inv _ _ _ _ _ h
      cases r1 with
      | Err e =>
        obtain ⟨hBad, _⟩ := plain32_ok_inv _ _ _ _ h
        cases Result.ok_injective hBad
      | Ok res =>
        cases res with
        | Ok u1 =>
          cases u1
          obtain ⟨_, hLogEq⟩ := plain32_ok_inv _ _ _ _ h
          subst hLogEq
          exact dispatchTrace32_cases program accounts data log hDisp
        | Err e =>
          obtain ⟨_, _, h⟩ := bind_plain32_inv _ _ _ _ _ h
          obtain ⟨_, _, h⟩ := bind_plain32_inv _ _ _ _ _ h
          obtain ⟨hBad, _⟩ := plain32_ok_inv _ _ _ _ h
          cases Result.ok_injective hBad

/-- **Unified entrypoint dispatch + derived per-handler faithfulness**:
Given ONLY `processor.process_instruction program accounts data = .ok (.Ok ())`
and the single unified faithfulness row `RuntimeFaithfulPool32`, proves that
EXACTLY ONE of the four real handlers (`initialize`, `checkpoint`, `deposit`,
`terminal`) succeeded AND derives its per-handler faithfulness (`FaithfulLogs6`
or `RuntimeFaithful32`) from `RuntimeFaithfulPool32`. -/
theorem process_instruction_dispatch_faithful
    (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (lamportPost : AspisRefine.NativeSol.TransferLamportsPostState)
    (root : Execution21)
    (hProc : processor.process_instruction program accounts data = .ok (.Ok ()))
    (hFaith : AspisContracts.RuntimeFaithfulPool32 program accounts data u s v w lamportPost root) :
    (∃ rent,
      pair_forest.process_pair_forest_initialize_with_runtime_v1 solana program accounts data rent () =
        .ok (.Ok (), ()) ∧
      FaithfulLogs6
        (fun log30 => ∃ outR, initializeTrace solana program accounts data rent () [] = .ok ((.Ok (), outR), log30))
        u s v w root) ∨
    (∃ rent,
      pair_forest.process_pair_forest_checkpoint_with_runtime_v1 solana program accounts data rent () =
        .ok (.Ok (), ()) ∧
      FaithfulLogs6
        (fun log30 => ∃ outR, checkpointTrace solana program accounts data rent () [] = .ok ((.Ok (), outR), log30))
        u s v w root) ∨
    (∃ rent,
      pair_forest.process_pair_forest_deposit_with_runtime_v1 solana program accounts data rent () =
        .ok (.Ok (), ()) ∧
      FaithfulLogs6
        (fun log30 => ∃ outR, depositTrace solana program accounts data rent () [] = .ok ((.Ok (), outR), log30))
        u s v w root) ∨
    (∃ slot rent,
      solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok rent) ∧
      pair_forest.process_pair_forest_terminal_v1 solana program accounts data slot rent () =
        .ok (.Ok (), ()) ∧
      AspisContracts.RuntimeFaithful32 solana program accounts data slot rent () u s v w lamportPost root) := by
  obtain ⟨log, hTr⟩ := process32_success_logged program accounts data hProc
  cases processTrace32_cases program accounts data log hTr with
  | init rent log30 _ hInit hLogEq hInitProc =>
    left
    refine ⟨rent, hInitProc, fun hSucc log30' ⟨outR, hInit'⟩ => ?_⟩
    have hSame : log30' = log30 := congrArg Prod.snd (Result.ok_injective (hInit'.symm.trans hInit))
    rw [hSame]
    have hEnd := hFaith hSucc log hTr
    unfold Endpoint32 at hEnd
    unfold Endpoint
    rw [hEnd, hLogEq, fold32_map_liftEntry30]
  | checkpoint rent log30 _ hChk hLogEq hChkProc =>
    right; left
    refine ⟨rent, hChkProc, fun hSucc log30' ⟨outR, hChk'⟩ => ?_⟩
    have hSame : log30' = log30 := congrArg Prod.snd (Result.ok_injective (hChk'.symm.trans hChk))
    rw [hSame]
    have hEnd := hFaith hSucc log hTr
    unfold Endpoint32 at hEnd
    unfold Endpoint
    rw [hEnd, hLogEq, fold32_map_liftEntry30]
  | deposit rent log30 _ hDep hLogEq hDepProc =>
    right; right; left
    refine ⟨rent, hDepProc, fun hSucc log30' ⟨outR, hDep'⟩ => ?_⟩
    have hSame : log30' = log30 := congrArg Prod.snd (Result.ok_injective (hDep'.symm.trans hDep))
    rw [hSame]
    have hEnd := hFaith hSucc log hTr
    unfold Endpoint32 at hEnd
    unfold Endpoint
    rw [hEnd, hLogEq, fold32_map_liftEntry30]
  | terminal clock rent _ hRent hRun hTermProc =>
    right; right; right
    refine ⟨clock.slot, rent, hRent, hTermProc, fun hSucc after' log' hRun' => ?_⟩
    have hSame : log' = log := congrArg Prod.snd (Result.ok_injective (hRun'.symm.trans hRun))
    rw [hSame]
    exact hFaith hSucc log hTr

/-! ## 2. Initialize (`AS8I`, SPL and Native) Cannot Satisfy `load_terminal_inputs_v1` -/

private theorem slice_index_usize_5_iff_d6 (s : Slice U8) (v : U8) :
    Slice.index_usize s 5#usize = .ok v ↔ s.val[5]? = some v := by
  simp only [Slice.index_usize]
  cases h : s[(5#usize)]? with
  | none =>
    have h' : s.val[5]? = none := h
    simp [h']
  | some x =>
    have h' : s.val[5]? = some x := h
    simp [h', Result.ok.injEq]

/-- A successful `decode_pair_forest_initialize_instruction_v1` requires byte 5 to be `8#u8`
(`POOL_V1_PAIR_FOREST_LANE_COUNT`). -/
theorem initialize_decode_byte5_eight
    (bytes : Slice U8) (init : state.PoolInitializationV1)
    (h : pair_forest.decode_pair_forest_initialize_instruction_v1 bytes = .ok (.Ok init)) :
    Slice.index_usize bytes 5#usize = .ok 8#u8 := by
  unfold pair_forest.decode_pair_forest_initialize_instruction_v1 at h
  by_cases h1 : (Slice.len bytes != instruction.POOL_V1_INITIALIZE_INSTRUCTION_BYTES) = true
  · simp only [h1, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at h
  · simp only [h1, ↓reduceIte] at h
    obtain ⟨s, _, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨s', _, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨b, _, h⟩ := bind_ok_inv _ _ _ h
    by_cases h2 : b = true
    · simp only [h2, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at h
    · simp only [h2, ↓reduceIte] at h
      obtain ⟨i1, _, h⟩ := bind_ok_inv _ _ _ h
      by_cases h3 : (i1 != instruction.POOL_V1_INSTRUCTION_VERSION) = true
      · simp only [h3, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at h
      · simp only [h3, ↓reduceIte] at h
        obtain ⟨i2, hi2, h⟩ := bind_ok_inv _ _ _ h
        obtain ⟨i3, hi3, h⟩ := bind_ok_inv _ _ _ h
        have hi3Eq : i3 = 8#u8 := by
          have hLane : aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_COUNT = 8#usize := by
            unfold aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_COUNT; rfl
          rw [hLane] at hi3
          have hCast : lift (UScalar.cast .U8 8#usize) = .ok 8#u8 := by
            simp only [lift, UScalar.cast, Result.ok.injEq]
            apply UScalar.eq_of_val_eq
            simp [UScalar.val]
          exact Result.ok_injective (hi3.symm.trans hCast)
        subst hi3Eq
        by_cases h4 : (i2 != 8#u8) = true
        · simp only [h4, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at h
        · have hEq : i2 = 8#u8 := by
            by_contra hne
            exact h4 (by simp [bne_iff_ne, hne])
          rw [hEq] at hi2
          exact hi2

/-- A successful `process_pair_forest_initialize_with_runtime_v1` (BOTH SPL and Native arms)
requires byte 5 of `instruction_data` to be `8#u8`. -/
theorem process_initialize_byte5_eight {R : Type}
    (inst : processor.PoolCpiRuntimeV1 R)
    (pool : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (rent : solana_rent.Rent) (rt rtOut : R)
    (h : pair_forest.process_pair_forest_initialize_with_runtime_v1 inst pool accounts data rent rt =
      .ok (.Ok (), rtOut)) :
    Slice.index_usize data 5#usize = .ok 8#u8 := by
  unfold pair_forest.process_pair_forest_initialize_with_runtime_v1 at h
  obtain ⟨isNat, _, h⟩ := bind_ok_inv _ _ _ h
  cases isNat with
  | true =>
    simp only [↓reduceIte] at h
    obtain ⟨r, hr, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨cf, hcf, h⟩ := bind_ok_inv _ _ _ h
    cases r with
    | Err e =>
      have hcfEq : cf = .Break (.Err e) := Result.ok_injective hcf.symm
      subst cf
      obtain ⟨r1, hr1, h⟩ := bind_ok_inv _ _ _ h
      have hOk : r1 = .Ok () := congrArg Prod.fst (Result.ok_injective h)
      subst hOk
      exact absurd hr1 (from_residual_ne_ok_d6 _ _ _)
    | Ok init =>
      unfold pair_forest.decode_forest_initialization_box_v1 at hr
      obtain ⟨r0, hr0, hr⟩ := bind_ok_inv _ _ _ hr
      obtain ⟨cf0, hcf0, hr⟩ := bind_ok_inv _ _ _ hr
      cases r0 with
      | Err e =>
        have hcf0Eq : cf0 = .Break (.Err e) := Result.ok_injective hcf0.symm
        subst cf0
        exact absurd hr (from_residual_ne_ok_d6 _ _ _)
      | Ok v => exact initialize_decode_byte5_eight data v hr0
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨r, _, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨cf, hcf, h⟩ := bind_ok_inv _ _ _ h
    cases r with
    | Err e =>
      have hcfEq : cf = .Break (.Err e) := Result.ok_injective hcf.symm
      subst cf
      obtain ⟨r1, hr1, h⟩ := bind_ok_inv _ _ _ h
      have hOk : r1 = .Ok () := congrArg Prod.fst (Result.ok_injective h)
      subst hOk
      exact absurd hr1 (from_residual_ne_ok_d6 _ _ _)
    | Ok _ =>
      have hcfEq : cf = .Continue () := Result.ok_injective hcf.symm
      subst cf
      obtain ⟨r1, _, h⟩ := bind_ok_inv _ _ _ h
      obtain ⟨cf1, hcf1, h⟩ := bind_ok_inv _ _ _ h
      cases r1 with
      | Err e =>
        have hcf1Eq : cf1 = .Break (.Err e) := Result.ok_injective hcf1.symm
        subst cf1
        obtain ⟨r2, hr2, h⟩ := bind_ok_inv _ _ _ h
        have hOk : r2 = .Ok () := congrArg Prod.fst (Result.ok_injective h)
        subst hOk
        exact absurd hr2 (from_residual_ne_ok_d6 _ _ _)
      | Ok _ =>
        have hcf1Eq : cf1 = .Continue () := Result.ok_injective hcf1.symm
        subst cf1
        obtain ⟨r2, hr2, h⟩ := bind_ok_inv _ _ _ h
        obtain ⟨cf2, hcf2, h⟩ := bind_ok_inv _ _ _ h
        cases r2 with
        | Err e =>
          have hcf2Eq : cf2 = .Break (.Err e) := Result.ok_injective hcf2.symm
          subst cf2
          obtain ⟨r3, hr3, h⟩ := bind_ok_inv _ _ _ h
          have hOk : r3 = .Ok () := congrArg Prod.fst (Result.ok_injective h)
          subst hOk
          exact absurd hr3 (from_residual_ne_ok_d6 _ _ _)
        | Ok init =>
          unfold pair_forest.decode_forest_initialization_box_v1 at hr2
          obtain ⟨r0, hr0, hr2⟩ := bind_ok_inv _ _ _ hr2
          obtain ⟨cf0, hcf0, hr2⟩ := bind_ok_inv _ _ _ hr2
          cases r0 with
          | Err e =>
            have hcf0Eq : cf0 = .Break (.Err e) := Result.ok_injective hcf0.symm
            subst cf0
            exact absurd hr2 (from_residual_ne_ok_d6 _ _ _)
          | Ok v => exact initialize_decode_byte5_eight data v hr0

/-- `transition_kind 8#u8` always returns `Err InvalidTransitionKind`. -/
private theorem transition_kind_eight :
    aspis_statement.pool_v1.pair_forest_terminal.transition_kind 8#u8 =
      .ok (.Err .InvalidTransitionKind) := by
  unfold aspis_statement.pool_v1.pair_forest_terminal.transition_kind
  simp only [Std.U8.wrapping_add, UScalar.cast, lift, bind_ok]
  split
  · exfalso; revert ‹_›; decide
  · split
    · exfalso; revert ‹_›; decide
    · rfl

/-- `decode_pool_v1_pair_forest_terminal_request_v1` rejects any slice whose byte 5 is `8#u8`. -/
theorem terminal_decode_byte5_ne_eight
    (bytes : Slice U8)
    (req : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
    (h : aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_request_v1
      bytes = .ok (.Ok req)) :
    Slice.index_usize bytes 5#usize ≠ .ok 8#u8 := by
  intro h5
  unfold aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_request_v1 at h
  obtain ⟨i1, _, h⟩ := bind_ok_inv _ _ _ h
  by_cases h1 : (Slice.len bytes != i1) = true
  · simp only [h1, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at h
  · simp only [h1, ↓reduceIte] at h
    obtain ⟨s, _, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨s', _, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨b, _, h⟩ := bind_ok_inv _ _ _ h
    by_cases h2 : b = true
    · simp only [h2, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at h
    · simp only [h2, ↓reduceIte] at h
      obtain ⟨i2, _, h⟩ := bind_ok_inv _ _ _ h
      by_cases h3 : (i2 != aspis_statement.pool_v1.pair_forest_terminal.POOL_V1_PAIR_FOREST_TERMINAL_VERSION) = true
      · simp only [h3, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at h
      · simp only [h3, ↓reduceIte] at h
        rw [h5, bind_ok, transition_kind_eight, bind_ok] at h
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
        exact absurd h (from_residual_ne_ok_d6 _ _ _)

/-- A successful `initialize` (`AS8I`, SPL or Native) instruction can NEVER satisfy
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
  have h5 := process_initialize_byte5_eight inst pool accounts data rent rt rtOut hInit
  intro hLoad
  unfold pair_forest.load_terminal_inputs_v1 at hLoad
  obtain ⟨r, hr, hLoad⟩ := bind_ok_inv _ _ _ hLoad
  cases r with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hLoad
    exact absurd hLoad (from_residual_ne_ok_d6 _ _ _)
  | Ok p =>
    rcases p with ⟨reqBytes, hints⟩
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hLoad
    obtain ⟨r1, hr1, hLoad⟩ := bind_ok_inv _ _ _ hLoad
    cases r1 with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hLoad
      exact absurd hLoad (from_residual_ne_ok_d6 _ _ _)
    | Ok req =>
      have hDec := box_request26 reqBytes req hr1
      have hPre := split_prefix26 data reqBytes hints hr
      have hInBounds : 5 < reqBytes.val.length := by
        unfold aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_request_v1 at hDec
        obtain ⟨i1, _, hDec⟩ := bind_ok_inv _ _ _ hDec
        by_cases h1 : (Slice.len reqBytes != i1) = true
        · simp only [h1, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at hDec
        · simp only [h1, ↓reduceIte] at hDec
          obtain ⟨s, _, hDec⟩ := bind_ok_inv _ _ _ hDec
          obtain ⟨s', _, hDec⟩ := bind_ok_inv _ _ _ hDec
          obtain ⟨b, _, hDec⟩ := bind_ok_inv _ _ _ hDec
          by_cases h2 : b = true
          · simp only [h2, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at hDec
          · simp only [h2, ↓reduceIte] at hDec
            obtain ⟨i2, _, hDec⟩ := bind_ok_inv _ _ _ hDec
            by_cases h3 : (i2 != aspis_statement.pool_v1.pair_forest_terminal.POOL_V1_PAIR_FOREST_TERMINAL_VERSION) = true
            · simp only [h3, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at hDec
            · simp only [h3, ↓reduceIte] at hDec
              obtain ⟨i3, hi3, _⟩ := bind_ok_inv _ _ _ hDec
              have hget := (slice_index_usize_5_iff_d6 reqBytes i3).mp hi3
              exact (List.getElem?_eq_some_iff.mp hget).1
      have hData5 : data.val[5]? = some 8#u8 := (slice_index_usize_5_iff_d6 data 8#u8).mp h5
      have hReq5 : Slice.index_usize reqBytes 5#usize = .ok 8#u8 :=
        (slice_index_usize_5_iff_d6 reqBytes 8#u8).mpr (by rw [hPre, List.getElem?_take_of_lt hInBounds, hData5])
      exact terminal_decode_byte5_ne_eight reqBytes req hDec hReq5

#print axioms dispatchTrace32_cases
#print axioms processTrace32_cases
#print axioms process_instruction_dispatch_faithful
#print axioms initialize_load_terminal_ne

end AspisSequenceInvariants.DispatchInit6
end
