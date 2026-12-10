import AspisCombinedTerminal30
import AspisStateDispatcherLogs5
import contracts.RuntimeFaithful31
import contracts.NativeSolRuntimeBoundaryV2
import contracts.EntryLamports

/-! Extended logged runtime (`Combined32`) and restated endpoint faithfulness
(`RuntimeFaithful32` / `RuntimeFaithfulPool32`) covering direct native-SOL
lamport writes (`account_write.transfer_lamports_v1`).

Leaves every file in `SELECTION-RELEASE-20261208.tsv` untouched.

1. `Entry32 R` extends `Combined30.Entry R` with `.TRANSFER_LAMPORTS fromAcc toAcc amount answer`.
2. `settleTrace32` and `feeTrace32` log `account_write.transfer_lamports_v1` on the
   `TerminalWithdrawalPlanV1.Native` arms of `pair_forest.settle_terminal_withdrawal_v1`
   and `pair_forest.settle_terminal_fee_v1`, while lifting SPL CPIs via `liftEntry30`.
3. `terminalTrace32`, `run32`, `dispatchTrace32`, and `processTrace32` simulate the exact
   emitted `AspisX2` handlers and entrypoint `processor.process_instruction`.
4. `Faithful32.fold32` interprets `.TRANSFER_LAMPORTS` using a `TransferLamportsPostState`
   governed by the ALREADY ADOPTED `AspisContracts.AccountWriteBoundary.transferLamportsPoolFnV2`
   (`contracts/NativeSolRuntimeBoundaryV2.lean`).
5. `native_terminal_withdrawal_run32_has_lamport_entry` and
   `native_terminal_fee_run32_has_lamport_entry` prove that every successful native terminal
   run emits the exact `.TRANSFER_LAMPORTS` entry in its `run32` log, so `RuntimeFaithful32`
   is no longer false on native-SOL withdrawals or native fees. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace AspisRefine.Pool.Combined32
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.Result
open AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30
open AspisRefine.State.Log5

inductive Entry32 (R : Type) where
  | pool (call : CallRecord R)
  | verifier (call : VerifierRecord Unit)
  | WRITE (account : solana_account_info.AccountInfo) (start stop : Usize) (bytes : Slice U8)
      (answer : core.result.Result Unit solana_program_error.ProgramError)
  | TRANSFER_LAMPORTS (fromAcc toAcc : solana_account_info.AccountInfo) (amount : U64)
      (answer : core.result.Result Unit solana_program_error.ProgramError)

def liftEntry30 {R : Type} : Entry R → Entry32 R
  | .pool c => .pool c
  | .verifier c => .verifier c
  | .WRITE a s e b ans => .WRITE a s e b ans

abbrev Trace32 (R A : Type) := StateT (List (Entry32 R)) Result A

def plain32 {R A : Type} (x : Result A) : Trace32 R A := fun log => do
  let a ← x
  ok (a, log)

instance {R : Type} : MonadLift Result (Trace32 R) where monadLift := plain32

def emit32 {R A : Type} (x : Result A) (record : A → Entry32 R) : Trace32 R A := fun log => do
  let a ← x
  ok (a, log ++ [record a])

def transferLamports32 {R : Type}
    (fromAcc toAcc : solana_account_info.AccountInfo) (amount : U64) :
    Trace32 R (core.result.Result Unit solana_program_error.ProgramError) :=
  emit32 (account_write.transfer_lamports_v1 fromAcc toAcc amount)
    (.TRANSFER_LAMPORTS fromAcc toAcc amount)

def liftTrace30 {R A : Type} (t : Trace R A) : Trace32 R A := fun log => do
  let (a, log30) ← t []
  ok (a, log ++ log30.map liftEntry30)

theorem plain32_projects {R A : Type} (x : Result A) (log : List (Entry32 R)) :
    Projects Prod.fst (plain32 x log) x := by
  simp only [Projects, plain32, Aeneas.Std.bind_assoc, bind_ok, Aeneas.Std.bind_pure]

theorem emit32_projects {R A : Type} (x : Result A) (record : A → Entry32 R)
    (log : List (Entry32 R)) :
    Projects Prod.fst (emit32 x record log) x := by
  simp only [Projects, emit32, Aeneas.Std.bind_assoc, bind_ok, Aeneas.Std.bind_pure]

theorem liftTrace30_projects {R A : Type} (t : Trace R A) (orig : Result A)
    (log : List (Entry32 R)) (h : Projects Prod.fst (t []) orig) :
    Projects Prod.fst (liftTrace30 t log) orig := by
  unfold Projects liftTrace30 at *
  simp only [Aeneas.Std.bind_assoc, Aeneas.Std.uncurry, bind_ok]
  simpa only [Aeneas.Std.bind_assoc, Aeneas.Std.uncurry, bind_ok] using h

theorem liftTrace30_inv {R A : Type} (t : Trace R A) (initial out : List (Entry32 R)) (a : A)
    (h : liftTrace30 t initial = .ok (a, out)) :
    ∃ log30, t [] = .ok (a, log30) ∧ out = initial ++ log30.map liftEntry30 := by
  unfold liftTrace30 at h
  obtain ⟨⟨a', log30⟩, ht, he⟩ := bind_ok_inv _ _ _ h
  dsimp only [Aeneas.Std.uncurry] at he
  have he := Result.ok_injective he
  cases he
  exact ⟨log30, ht, rfl⟩

macro "trace32_project" : tactic => `(tactic|
  repeat' ((try dsimp only [StateT.instMonad, Bind.bind, StateT.run, StateT.bind, StateT.pure,
      MonadLift.monadLift, liftM, MonadLiftT.monadLift, Aeneas.Std.uncurry, id_eq,
      transferLamports32]); first
    | exact plain32_projects _ _
    | exact emit32_projects _ _ _
    | exact projects_refl _
    | apply projects_return
    | (guard_project_bind; apply projects_bind (erase := id))
    | (guard_project_bind; apply projects_bind (erase := Prod.fst))
    | (rintro ⟨value,log⟩)
    | intro value
    | (casesm _ × _)
    | split))

/-! ### Extended Settlement Traces (`settleTrace32`, `feeTrace32`) -/

def settleTrace32 {R : Type} (inst : processor.PoolCpiRuntimeV1 R) (r : R)
    (accounts : Slice solana_account_info.AccountInfo)
    (master : solana_account_info.AccountInfo)
    (start : Usize) (plan : Option pair_forest.TerminalWithdrawalPlanV1) :
    Trace32 R (core.result.Result Unit solana_program_error.ProgramError × R) :=
  match plan with
  | none => ok (core.result.Result.Ok (), r)
  | some (.Spl p) => liftTrace30 (settleTrace inst r accounts master start (some (.Spl p)))
  | some (.Native p) => do
    let ai ← Slice.index_usize accounts start
    let i ← lift (Std.Usize.wrapping_add start 1#usize)
    let ai1 ← Slice.index_usize accounts i
    let res ← transferLamports32 ai ai1 p.amount
    ok (res, r)

theorem settleTrace32_simulation {R : Type} (inst : processor.PoolCpiRuntimeV1 R) (r : R)
    (accounts : Slice solana_account_info.AccountInfo)
    (master : solana_account_info.AccountInfo)
    (start : Usize) (plan : Option pair_forest.TerminalWithdrawalPlanV1)
    (log : List (Entry32 R)) :
    Projects Prod.fst (settleTrace32 inst r accounts master start plan log)
      (pair_forest.settle_terminal_withdrawal_v1 inst r accounts master start plan) := by
  cases plan with
  | none =>
    simp only [settleTrace32, pair_forest.settle_terminal_withdrawal_v1]
    exact plain32_projects _ _
  | some twpv =>
    cases twpv with
    | Spl p =>
      dsimp only [settleTrace32]
      apply liftTrace30_projects
      unfold settleTrace
      apply collect_projects
      exact settle_simulation inst r [] accounts master start (some (.Spl p))
    | Native p =>
      unfold settleTrace32 pair_forest.settle_terminal_withdrawal_v1
      dsimp only
      trace32_project

def feeTrace32 {R : Type} (inst : processor.PoolCpiRuntimeV1 R) (r : R)
    (accounts : Slice solana_account_info.AccountInfo)
    (master : solana_account_info.AccountInfo)
    (start : Usize) (withdrawal : Bool) (plan : pair_forest.TerminalWithdrawalPlanV1) :
    Trace32 R (core.result.Result Unit solana_program_error.ProgramError × R) :=
  match plan with
  | .Spl p => liftTrace30 (feeTrace inst r accounts master start withdrawal (.Spl p))
  | .Native np => do
    let ai ← Slice.index_usize accounts start
    if withdrawal then
      let i ← lift (Std.Usize.wrapping_add start 2#usize)
      let ai1 ← Slice.index_usize accounts i
      let res ← transferLamports32 ai ai1 np.amount
      ok (res, r)
    else
      let i ← lift (Std.Usize.wrapping_add start 1#usize)
      let ai1 ← Slice.index_usize accounts i
      let res ← transferLamports32 ai ai1 np.amount
      ok (res, r)

theorem feeTrace32_simulation {R : Type} (inst : processor.PoolCpiRuntimeV1 R) (r : R)
    (accounts : Slice solana_account_info.AccountInfo)
    (master : solana_account_info.AccountInfo)
    (start : Usize) (withdrawal : Bool) (plan : pair_forest.TerminalWithdrawalPlanV1)
    (log : List (Entry32 R)) :
    Projects Prod.fst (feeTrace32 inst r accounts master start withdrawal plan log)
      (pair_forest.settle_terminal_fee_v1 inst r accounts master start withdrawal plan) := by
  cases plan with
  | Spl p =>
    dsimp only [feeTrace32]
    apply liftTrace30_projects
    unfold feeTrace
    apply collect_projects
    exact fee_settle_simulation inst r [] accounts master start withdrawal (.Spl p)
  | Native np =>
    unfold feeTrace32 pair_forest.settle_terminal_fee_v1
    dsimp only
    trace32_project

/-! ### Exact Inversion Lemmas for `settleTrace32` and `feeTrace32` -/

theorem settleTrace32_none_inv {R : Type} (inst : processor.PoolCpiRuntimeV1 R) (r s : R)
    (accounts : Slice solana_account_info.AccountInfo)
    (master : solana_account_info.AccountInfo) (start : Usize)
    (init out : List (Entry32 R))
    (h : settleTrace32 inst r accounts master start none init = .ok ((.Ok (), s), out)) :
    s = r ∧ out = init := by
  simp only [settleTrace32, MonadLift.monadLift, liftM, MonadLiftT.monadLift, plain32, bind_ok] at h
  have he := Result.ok_injective h
  cases he
  exact ⟨rfl, rfl⟩

theorem settleTrace32_native_inv {R : Type} (inst : processor.PoolCpiRuntimeV1 R) (r s : R)
    (accounts : Slice solana_account_info.AccountInfo)
    (master : solana_account_info.AccountInfo) (start : Usize)
    (p : vault.NativeWithdrawalTransferPlanV1)
    (init out : List (Entry32 R))
    (h : settleTrace32 inst r accounts master start (some (.Native p)) init =
      .ok ((.Ok (), s), out)) :
    s = r ∧ ∃ va da,
      Slice.index_usize accounts start = .ok va ∧
      Slice.index_usize accounts (Std.Usize.wrapping_add start 1#usize) = .ok da ∧
      account_write.transfer_lamports_v1 va da p.amount = .ok (.Ok ()) ∧
      out = init ++ [.TRANSFER_LAMPORTS va da p.amount (.Ok ())] := by
  unfold settleTrace32 transferLamports32 emit32 at h
  simp only [Bind.bind, StateT.bind, MonadLift.monadLift, liftM, MonadLiftT.monadLift, plain32,
    Aeneas.Std.lift, Aeneas.Std.bind_assoc, bind_ok] at h
  obtain ⟨va, hva, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨da, hda, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨res, htr, h⟩ := bind_ok_inv _ _ _ h
  have he := Result.ok_injective h
  have h1 := congrArg (fun x => x.1.1) he
  have h2 := congrArg (fun x => x.1.2) he
  have h3 := congrArg Prod.snd he
  dsimp only at h1 h2 h3
  subst h1; subst h2
  exact ⟨rfl, va, da, hva, hda, htr, h3.symm⟩

theorem feeTrace32_native_inv {R : Type} (inst : processor.PoolCpiRuntimeV1 R) (r s : R)
    (accounts : Slice solana_account_info.AccountInfo)
    (master : solana_account_info.AccountInfo) (start : Usize) (withdrawal : Bool)
    (np : vault.NativeWithdrawalTransferPlanV1)
    (init out : List (Entry32 R))
    (h : feeTrace32 inst r accounts master start withdrawal (.Native np) init =
      .ok ((.Ok (), s), out)) :
    s = r ∧ ∃ va pa,
      Slice.index_usize accounts start = .ok va ∧
      Slice.index_usize accounts
        (Std.Usize.wrapping_add start (if withdrawal then 2#usize else 1#usize)) = .ok pa ∧
      account_write.transfer_lamports_v1 va pa np.amount = .ok (.Ok ()) ∧
      out = init ++ [.TRANSFER_LAMPORTS va pa np.amount (.Ok ())] := by
  unfold feeTrace32 transferLamports32 emit32 at h
  simp only [Bind.bind, StateT.bind, MonadLift.monadLift, liftM, MonadLiftT.monadLift, plain32,
    Aeneas.Std.lift, Aeneas.Std.bind_assoc, bind_ok] at h
  obtain ⟨va, hva, h⟩ := bind_ok_inv _ _ _ h
  cases withdrawal with
  | true =>
    simp only [↓reduceIte, Bind.bind, StateT.bind, plain32, Aeneas.Std.bind_assoc, bind_ok] at h ⊢
    obtain ⟨pa, hpa, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨res, htr, h⟩ := bind_ok_inv _ _ _ h
    have he := Result.ok_injective h
    have h1 := congrArg (fun x => x.1.1) he
    have h2 := congrArg (fun x => x.1.2) he
    have h3 := congrArg Prod.snd he
    dsimp only at h1 h2 h3
    subst h1; subst h2
    exact ⟨rfl, va, pa, hva, hpa, htr, h3.symm⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Bind.bind, StateT.bind, plain32,
      Aeneas.Std.bind_assoc, bind_ok] at h ⊢
    obtain ⟨pa, hpa, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨res, htr, h⟩ := bind_ok_inv _ _ _ h
    have he := Result.ok_injective h
    have h1 := congrArg (fun x => x.1.1) he
    have h2 := congrArg (fun x => x.1.2) he
    have h3 := congrArg Prod.snd he
    dsimp only at h1 h2 h3
    subst h1; subst h2
    exact ⟨rfl, va, pa, hva, hpa, htr, h3.symm⟩

/-! ### Extended Terminal Trace (`terminalTrace32`, `run32`) and Dispatcher Trace (`processTrace32`) -/

def prepareTrace32 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (inputs : pair_forest.TerminalInputsV1) (rent : solana_rent.Rent) (r : R) :=
  liftTrace30 (prepareTrace inst program accounts inputs rent r)

def verifyTrace32 {R : Type}
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (inputs : pair_forest.TerminalInputsV1) (layout : pair_forest.PairForestSpendLayoutV1)
    (slot : U64) (host : Unit) :=
  liftTrace30 (R := R) (verifyTrace program accounts inputs layout slot host)

def terminalWrites32 {R : Type}
    (accounts : Slice solana_account_info.AccountInfo)
    (layout : pair_forest.PairForestSpendLayoutV1)
    (lane : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1)
    (verified : pair_forest.TerminalVerifiedV1)
    (marker_image : Array U8 208#usize) (created : Option Usize) :=
  liftTrace30 (R := R) (terminalWrites accounts layout lane verified marker_image created)

def terminalTrace32 {R : Type}
    (processorPoolCpiRuntimeV1Inst : processor.PoolCpiRuntimeV1 R)
    (program_id : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (instruction_data : Slice Std.U8) (current_slot : Std.U64)
    (rent : solana_rent.Rent) (runtime : R) (host : Unit) :
    Trace32 R ((core.result.Result Unit solana_program_error.ProgramError) × R × Unit) := do
  let r ← pair_forest.load_terminal_inputs_v1 program_id accounts instruction_data
  match r with
  | core.result.Result.Ok inputs =>
    let (r1, runtime1) ←
      prepareTrace32 processorPoolCpiRuntimeV1Inst program_id accounts inputs rent runtime
    match r1 with
    | core.result.Result.Ok prepared =>
      let (layout, ready_marker, withdrawal_plan, fee_plan, created_marker_data_len) := prepared
      let (r2, host1) ← verifyTrace32 program_id accounts inputs layout current_slot host
      match r2 with
      | core.result.Result.Ok verified =>
        let ai ← Slice.index_usize accounts 0#usize
        let (r3, runtime2) ←
          settleTrace32 processorPoolCpiRuntimeV1Inst runtime1 accounts ai
            layout.token_start withdrawal_plan
        match r3 with
        | core.result.Result.Ok _ =>
          match fee_plan with
          | none =>
            let a ← nullifier.PlannedPairForestNullifierMarkerV1.impl.encoded_marker ready_marker
            let r4 ←
              terminalWrites32 accounts layout inputs.lane verified a created_marker_data_len
            match r4 with
            | core.result.Result.Ok _ =>
              let s ← lift (Array.to_slice verified.result_bytes)
              let host2 ←
                pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1.set_return_data
                  host1 s
              ok (core.result.Result.Ok (), runtime2, host2)
            | core.result.Result.Err _ => ok (r4, runtime2, host1)
          | some plan =>
            let (r4, runtime3) ←
              feeTrace32 processorPoolCpiRuntimeV1Inst runtime2 accounts ai
                layout.token_start inputs.withdrawal plan
            let cf ← core.result.Result.Insts.CoreOpsTry.branch r4
            match cf with
            | core.ops.control_flow.ControlFlow.Continue _ =>
              let a ←
                nullifier.PlannedPairForestNullifierMarkerV1.impl.encoded_marker ready_marker
              let r5 ←
                terminalWrites32 accounts layout inputs.lane verified a created_marker_data_len
              match r5 with
              | core.result.Result.Ok _ =>
                let s ← lift (Array.to_slice verified.result_bytes)
                let host2 ←
                  pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1.set_return_data
                    host1 s
                ok (core.result.Result.Ok (), runtime3, host2)
              | core.result.Result.Err _ => ok (r5, runtime3, host1)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r5 ←
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                  Unit (core.convert.FromSame solana_program_error.ProgramError) residual
              ok (r5, runtime3, host1)
        | core.result.Result.Err _ => ok (r3, runtime2, host1)
      | core.result.Result.Err err => ok (core.result.Result.Err err, runtime1, host1)
    | core.result.Result.Err err => ok (core.result.Result.Err err, runtime1, host)
  | core.result.Result.Err err => ok (core.result.Result.Err err, runtime, host)

theorem terminalTrace32_simulation {R : Type}
    (processorPoolCpiRuntimeV1Inst : processor.PoolCpiRuntimeV1 R)
    (program_id : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (instruction_data : Slice Std.U8) (current_slot : Std.U64)
    (rent : solana_rent.Rent) (runtime : R) (host : Unit) (log : List (Entry32 R)) :
    Projects Prod.fst
      (terminalTrace32 processorPoolCpiRuntimeV1Inst program_id accounts instruction_data
        current_slot rent runtime host log)
      (pair_forest.process_pair_forest_terminal_with_host_v1 processorPoolCpiRuntimeV1Inst
        pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1
        program_id accounts instruction_data current_slot rent runtime host) := by
  unfold terminalTrace32 pair_forest.process_pair_forest_terminal_with_host_v1
  trace32_project
  all_goals first
  | (unfold prepareTrace32; apply liftTrace30_projects; unfold prepareTrace; apply collect_projects;
     exact prepare_simulation _ _ _ _ _ _ _)
  | (unfold verifyTrace32; apply liftTrace30_projects; exact verifyTrace_simulation _ _ _ _ _ _ _)
  | (unfold terminalWrites32; apply liftTrace30_projects; exact terminalWrites_simulation _ _ _ _ _ _ _)
  | exact settleTrace32_simulation _ _ _ _ _ _ _
  | exact feeTrace32_simulation _ _ _ _ _ _ _ _

def run32 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent) (r : R) :
    Trace32 R (core.result.Result Unit solana_program_error.ProgramError × R) := do
  let (answer, s, _) ← terminalTrace32 inst program accounts data slot rent r ()
  pure (answer, s)

theorem run32_simulation {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent) (r : R)
    (log : List (Entry32 R)) :
    Projects Prod.fst (run32 inst program accounts data slot rent r log)
      (pair_forest.process_pair_forest_terminal_v1 inst program accounts data slot rent r) := by
  unfold run32 pair_forest.process_pair_forest_terminal_v1
  trace32_project
  all_goals exact terminalTrace32_simulation _ _ _ _ _ _ _ _ _

theorem successful_run32_logged {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent) (r s : R)
    (h : pair_forest.process_pair_forest_terminal_v1 inst program accounts data slot rent r =
      .ok (.Ok (), s)) :
    ∃ log, run32 inst program accounts data slot rent r [] = .ok ((.Ok (), s), log) := by
  have hp := run32_simulation inst program accounts data slot rent r []
  unfold Projects at hp
  rw [h] at hp
  obtain ⟨⟨answer, log⟩, hc, he⟩ := bind_ok_inv _ _ _ hp
  have ha := Result.ok_injective he
  exact ⟨log, by simpa only [← ha] using hc⟩

/-! ### Stage Decomposition of `terminalTrace32` and `run32` -/

private theorem bind_plain32_inv {R A B : Type} (x : Result A) (f : A → Trace32 R B)
    (init out : List (Entry32 R)) (b : B)
    (h : StateT.bind (plain32 x) f init = .ok (b, out)) :
    ∃ a, x = .ok a ∧ f a init = .ok (b, out) := by
  unfold StateT.bind plain32 at h
  obtain ⟨⟨a, l'⟩, h1, h2⟩ := bind_ok_inv _ _ _ h
  obtain ⟨a', hx, heq⟩ := bind_ok_inv _ _ _ h1
  rcases Prod.mk.inj (Result.ok_injective heq) with ⟨rfl, rfl⟩
  exact ⟨a', hx, h2⟩

private theorem bind_trace32_inv {R A B : Type} (t : Trace32 R A) (f : A → Trace32 R B)
    (init out : List (Entry32 R)) (b : B)
    (h : StateT.bind t f init = .ok (b, out)) :
    ∃ a mid, t init = .ok (a, mid) ∧ f a mid = .ok (b, out) := by
  unfold StateT.bind at h
  obtain ⟨⟨a, mid⟩, ht, hf⟩ := bind_ok_inv _ _ _ h
  exact ⟨a, mid, ht, hf⟩

private theorem plain32_ok_inv {R A : Type} (a b : A) (init out : List (Entry32 R))
    (h : plain32 (ok a) init = .ok (b, out)) : a = b ∧ init = out := by
  unfold plain32 at h
  simp only [bind_ok] at h
  have he := Result.ok_injective h
  exact ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩

theorem terminalTrace32_stages {R : Type}
    (inst : processor.PoolCpiRuntimeV1 R)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent) (r s : R)
    (host hostOut : Unit) (init out : List (Entry32 R))
    (h : terminalTrace32 inst program accounts data slot rent r host init =
      .ok ((.Ok (), s, hostOut), out)) :
    ∃ inputs layout ready plan feePlan created r1 r2 verified host1 master image
      l1 l2 l3 l4,
      pair_forest.load_terminal_inputs_v1 program accounts data = .ok (.Ok inputs) ∧
      prepareTrace32 inst program accounts inputs rent r init =
        .ok ((.Ok (layout, ready, plan, feePlan, created), r1), l1) ∧
      verifyTrace32 program accounts inputs layout slot host l1 =
        .ok ((.Ok verified, host1), l2) ∧
      Slice.index_usize accounts 0#usize = .ok master ∧
      settleTrace32 inst r1 accounts master layout.token_start plan l2 =
        .ok ((.Ok (), r2), l3) ∧
      (match feePlan with
       | none => r2 = s ∧ l3 = l4
       | some fp => feeTrace32 inst r2 accounts master layout.token_start inputs.withdrawal fp l3 =
           .ok ((.Ok (), s), l4)) ∧
      nullifier.PlannedPairForestNullifierMarkerV1.impl.encoded_marker ready = .ok image ∧
      terminalWrites32 accounts layout inputs.lane verified image created l4 =
        .ok (.Ok (), out) := by
  unfold terminalTrace32 at h
  dsimp only [Bind.bind, MonadLift.monadLift, liftM, MonadLiftT.monadLift] at h
  obtain ⟨r0, hr0, h⟩ := bind_plain32_inv _ _ _ _ _ h
  cases r0 with
  | Err err =>
    obtain ⟨h1, _⟩ := plain32_ok_inv _ _ _ _ h
    cases congrArg Prod.fst h1
  | Ok inputs =>
    obtain ⟨⟨r1, rt1⟩, l1, hprep, h⟩ := bind_trace32_inv _ _ _ _ _ h
    cases r1 with
    | Err err =>
      obtain ⟨h1, _⟩ := plain32_ok_inv _ _ _ _ h
      cases congrArg Prod.fst h1
    | Ok prepared =>
      rcases prepared with ⟨layout, ready, plan, feePlan, created⟩
      obtain ⟨⟨r2, h1⟩, l2, hver, h⟩ := bind_trace32_inv _ _ _ _ _ h
      cases r2 with
      | Err err =>
        obtain ⟨h1, _⟩ := plain32_ok_inv _ _ _ _ h
        cases congrArg Prod.fst h1
      | Ok verified =>
        obtain ⟨master, hmaster, h⟩ := bind_plain32_inv _ _ _ _ _ h
        obtain ⟨⟨r3, rt2⟩, l3, hset, h⟩ := bind_trace32_inv _ _ _ _ _ h
        cases r3 with
        | Err err =>
          obtain ⟨h1, _⟩ := plain32_ok_inv _ _ _ _ h
          cases congrArg Prod.fst h1
        | Ok u3 =>
          cases u3
          cases feePlan with
          | none =>
            obtain ⟨image, himg, h⟩ := bind_plain32_inv _ _ _ _ _ h
            obtain ⟨r4, l4, hw, h⟩ := bind_trace32_inv _ _ _ _ _ h
            cases r4 with
            | Err err =>
              obtain ⟨h1, _⟩ := plain32_ok_inv _ _ _ _ h
              cases congrArg Prod.fst h1
            | Ok u4 =>
              cases u4
              obtain ⟨_, _, h⟩ := bind_plain32_inv _ _ _ _ _ h
              obtain ⟨host2, _, h⟩ := bind_plain32_inv _ _ _ _ _ h
              obtain ⟨h1', hl'⟩ := plain32_ok_inv _ _ _ _ h
              have hsEq := congrArg (fun x => x.2.1) h1'
              dsimp only at hsEq
              subst hsEq; subst hl'
              exact ⟨inputs, layout, ready, plan, none, created, rt1, rt2, verified, h1, master,
                image, l1, l2, l3, l3, hr0, hprep, hver, hmaster, hset, ⟨rfl, rfl⟩, himg, hw⟩
          | some fp =>
            obtain ⟨⟨r4, rt3⟩, l4, hfee, h⟩ := bind_trace32_inv _ _ _ _ _ h
            obtain ⟨cf, hcf, h⟩ := bind_plain32_inv _ _ _ _ _ h
            cases r4 with
            | Err err =>
              have hcfEq : cf = core.ops.control_flow.ControlFlow.Break (core.result.Result.Err err) :=
                Result.ok_injective hcf.symm
              subst hcfEq
              obtain ⟨r5, hr5, h⟩ := bind_plain32_inv _ _ _ _ _ h
              obtain ⟨h1', _⟩ := plain32_ok_inv _ _ _ _ h
              have hr5Ok : r5 = core.result.Result.Ok () := congrArg Prod.fst h1'
              subst hr5Ok
              unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at hr5
              obtain ⟨pe, _, hr5⟩ := bind_ok_inv _ _ _ hr5
              cases Result.ok_injective hr5
            | Ok u4 =>
              cases u4
              have hcfEq : cf = core.ops.control_flow.ControlFlow.Continue () :=
                Result.ok_injective hcf.symm
              subst hcfEq
              obtain ⟨image, himg, h⟩ := bind_plain32_inv _ _ _ _ _ h
              obtain ⟨r5, l5, hw, h⟩ := bind_trace32_inv _ _ _ _ _ h
              cases r5 with
              | Err err =>
                obtain ⟨h1, _⟩ := plain32_ok_inv _ _ _ _ h
                cases congrArg Prod.fst h1
              | Ok u5 =>
                cases u5
                obtain ⟨_, _, h⟩ := bind_plain32_inv _ _ _ _ _ h
                obtain ⟨host2, _, h⟩ := bind_plain32_inv _ _ _ _ _ h
                obtain ⟨h1', hl'⟩ := plain32_ok_inv _ _ _ _ h
                have hsEq := congrArg (fun x => x.2.1) h1'
                dsimp only at hsEq
                subst hsEq; subst hl'
                exact ⟨inputs, layout, ready, plan, some fp, created, rt1, rt2, verified, h1, master,
                  image, l1, l2, l3, l4, hr0, hprep, hver, hmaster, hset, hfee, himg, hw⟩

theorem run32_stages {R : Type}
    (inst : processor.PoolCpiRuntimeV1 R)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent) (r s : R)
    (out : List (Entry32 R))
    (h : run32 inst program accounts data slot rent r [] = .ok ((.Ok (), s), out)) :
    ∃ inputs layout ready plan feePlan created r1 r2 verified host1 master image
      l1 l2 l3 l4,
      pair_forest.load_terminal_inputs_v1 program accounts data = .ok (.Ok inputs) ∧
      prepareTrace32 inst program accounts inputs rent r [] =
        .ok ((.Ok (layout, ready, plan, feePlan, created), r1), l1) ∧
      verifyTrace32 program accounts inputs layout slot () l1 =
        .ok ((.Ok verified, host1), l2) ∧
      Slice.index_usize accounts 0#usize = .ok master ∧
      settleTrace32 inst r1 accounts master layout.token_start plan l2 =
        .ok ((.Ok (), r2), l3) ∧
      (match feePlan with
       | none => r2 = s ∧ l3 = l4
       | some fp => feeTrace32 inst r2 accounts master layout.token_start inputs.withdrawal fp l3 =
           .ok ((.Ok (), s), l4)) ∧
      nullifier.PlannedPairForestNullifierMarkerV1.impl.encoded_marker ready = .ok image ∧
      terminalWrites32 accounts layout inputs.lane verified image created l4 =
        .ok (.Ok (), out) := by
  unfold run32 at h
  simp only [Bind.bind, StateT.bind, StateT.pure,
    Aeneas.Std.bind_assoc, bind_ok, Aeneas.Std.uncurry] at h
  obtain ⟨⟨⟨ans, s', hOut⟩, log'⟩, ht, he⟩ := bind_ok_inv _ _ _ h
  have he := Result.ok_injective he
  have h1 := congrArg (fun x => x.1.1) he
  have h2 := congrArg (fun x => x.1.2) he
  have h3 := congrArg Prod.snd he
  dsimp only at h1 h2 h3
  subst ans; subst s'; subst log'
  exact terminalTrace32_stages inst program accounts data slot rent r s () hOut [] out ht

/-! ### Native-SOL Log Membership Lemmas (Task 1) -/

/-- Any successful native terminal withdrawal run emits the direct lamport write
`.TRANSFER_LAMPORTS va da wplan.amount (.Ok ())` in its `run32` log. -/
theorem native_terminal_withdrawal_run32_has_lamport_entry {R : Type}
    (inst : processor.PoolCpiRuntimeV1 R)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent) (r s : R)
    (out : List (Entry32 R))
    (hRun : run32 inst program accounts data slot rent r [] = .ok ((.Ok (), s), out))
    (inputs : pair_forest.TerminalInputsV1)
    (layout : pair_forest.PairForestSpendLayoutV1)
    (ready : nullifier.PlannedPairForestNullifierMarkerV1)
    (wplan : vault.NativeWithdrawalTransferPlanV1)
    (feePlan : Option pair_forest.TerminalWithdrawalPlanV1)
    (created : Option Usize) (r1 : R)
    (hLoad : pair_forest.load_terminal_inputs_v1 program accounts data = .ok (.Ok inputs))
    (hPrep : pair_forest.prepare_terminal_marker_v1 inst program accounts inputs rent r =
      .ok (.Ok (layout, ready, some (.Native wplan), feePlan, created), r1)) :
    ∃ va da,
      Slice.index_usize accounts layout.token_start = .ok va ∧
      Slice.index_usize accounts (Std.Usize.wrapping_add layout.token_start 1#usize) = .ok da ∧
      account_write.transfer_lamports_v1 va da wplan.amount = .ok (.Ok ()) ∧
      Entry32.TRANSFER_LAMPORTS va da wplan.amount (.Ok ()) ∈ out := by
  obtain ⟨inputs', layout', ready', plan', feePlan', created', r1', r2', verified, host1, master,
    image, l1, l2, l3, l4, hLoad', hPrep', _, _, hSet', hFee', _, hW'⟩ :=
    run32_stages inst program accounts data slot rent r s out hRun
  have hInEq : inputs' = inputs := core.result.Result.Ok.inj (Result.ok_injective (hLoad'.symm.trans hLoad))
  subst inputs'
  have hPrepProj := liftTrace30_projects (prepareTrace inst program accounts inputs rent r)
    (pair_forest.prepare_terminal_marker_v1 inst program accounts inputs rent r) []
    (by unfold prepareTrace; apply collect_projects; exact prepare_simulation inst program accounts inputs rent r [])
  unfold Projects at hPrepProj
  unfold prepareTrace32 at hPrep'
  rw [hPrep', bind_ok] at hPrepProj
  have hPrepEq := Result.ok_injective (hPrepProj.trans hPrep)
  have hPrepVal := core.result.Result.Ok.inj (congrArg Prod.fst hPrepEq)
  cases hPrepVal
  obtain ⟨_, va, da, hva, hda, htr, hl3⟩ :=
    settleTrace32_native_inv inst r1' r2' accounts master layout.token_start wplan l2 l3 hSet'
  have hMem3 : Entry32.TRANSFER_LAMPORTS va da wplan.amount (.Ok ()) ∈ l3 := by
    rw [hl3]; simp
  have hMem4 : Entry32.TRANSFER_LAMPORTS va da wplan.amount (.Ok ()) ∈ l4 := by
    cases feePlan with
    | none => rw [← hFee'.2]; exact hMem3
    | some fp =>
      cases fp with
      | Spl sp =>
        obtain ⟨log30, _, hl4⟩ := liftTrace30_inv _ l3 l4 _ hFee'
        rw [hl4]; exact List.mem_append_left _ hMem3
      | Native np =>
        obtain ⟨_, _, _, _, _, _, hl4⟩ := feeTrace32_native_inv inst r2' s accounts master
          layout.token_start inputs.withdrawal np l3 l4 hFee'
        rw [hl4]; exact List.mem_append_left _ hMem3
  obtain ⟨logW, _, hOutEq⟩ := liftTrace30_inv _ l4 out _ hW'
  exact ⟨va, da, hva, hda, htr, by rw [hOutEq]; exact List.mem_append_left _ hMem4⟩

/-- Any successful native terminal fee run emits the direct lamport write
`.TRANSFER_LAMPORTS va pa fplan.amount (.Ok ())` in its `run32` log. -/
theorem native_terminal_fee_run32_has_lamport_entry {R : Type}
    (inst : processor.PoolCpiRuntimeV1 R)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent) (r s : R)
    (out : List (Entry32 R))
    (hRun : run32 inst program accounts data slot rent r [] = .ok ((.Ok (), s), out))
    (inputs : pair_forest.TerminalInputsV1)
    (layout : pair_forest.PairForestSpendLayoutV1)
    (ready : nullifier.PlannedPairForestNullifierMarkerV1)
    (wplan : Option pair_forest.TerminalWithdrawalPlanV1)
    (fplan : vault.NativeWithdrawalTransferPlanV1)
    (created : Option Usize) (r1 : R)
    (hLoad : pair_forest.load_terminal_inputs_v1 program accounts data = .ok (.Ok inputs))
    (hPrep : pair_forest.prepare_terminal_marker_v1 inst program accounts inputs rent r =
      .ok (.Ok (layout, ready, wplan, some (.Native fplan), created), r1)) :
    ∃ va pa,
      Slice.index_usize accounts layout.token_start = .ok va ∧
      Slice.index_usize accounts
        (Std.Usize.wrapping_add layout.token_start (if inputs.withdrawal then 2#usize else 1#usize)) = .ok pa ∧
      account_write.transfer_lamports_v1 va pa fplan.amount = .ok (.Ok ()) ∧
      Entry32.TRANSFER_LAMPORTS va pa fplan.amount (.Ok ()) ∈ out := by
  obtain ⟨inputs', layout', ready', plan', feePlan', created', r1', r2', verified, host1, master,
    image, l1, l2, l3, l4, hLoad', hPrep', _, _, _, hFee', _, hW'⟩ :=
    run32_stages inst program accounts data slot rent r s out hRun
  have hInEq : inputs' = inputs := core.result.Result.Ok.inj (Result.ok_injective (hLoad'.symm.trans hLoad))
  subst inputs'
  have hPrepProj := liftTrace30_projects (prepareTrace inst program accounts inputs rent r)
    (pair_forest.prepare_terminal_marker_v1 inst program accounts inputs rent r) []
    (by unfold prepareTrace; apply collect_projects; exact prepare_simulation inst program accounts inputs rent r [])
  unfold Projects at hPrepProj
  unfold prepareTrace32 at hPrep'
  rw [hPrep', bind_ok] at hPrepProj
  have hPrepEq := Result.ok_injective (hPrepProj.trans hPrep)
  have hPrepVal := core.result.Result.Ok.inj (congrArg Prod.fst hPrepEq)
  cases hPrepVal
  obtain ⟨_, va, pa, hva, hpa, htr, hl4⟩ := feeTrace32_native_inv inst r2' s accounts master
    layout.token_start inputs.withdrawal fplan l3 l4 hFee'
  obtain ⟨logW, _, hOutEq⟩ := liftTrace30_inv _ l4 out _ hW'
  exact ⟨va, pa, hva, hpa, htr, by rw [hOutEq, hl4]; simp⟩

/-! ### Extended Dispatcher Trace (`dispatchTrace32`, `processTrace32`) Covering All 4 Handlers -/

def initializeTrace32 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program_id : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (instruction_data : Slice Std.U8) (rent : solana_rent.Rent) (runtime : R) :=
  liftTrace30 (initializeTrace inst program_id accounts instruction_data rent runtime)

def checkpointTrace32 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program_id : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (instruction_data : Slice Std.U8) (rent : solana_rent.Rent) (runtime : R) :=
  liftTrace30 (checkpointTrace inst program_id accounts instruction_data rent runtime)

def depositTrace32 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program_id : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (instruction_data : Slice Std.U8) (rent : solana_rent.Rent) (runtime : R) :=
  liftTrace30 (depositTrace inst program_id accounts instruction_data rent runtime)

def dispatchTrace32
    (program_id : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (instruction_data : Slice Std.U8) :
    Trace32 processor.SolanaPoolCpiRuntimeV1
      (core.result.Result (core.result.Result Unit solana_program_error.ProgramError)
        solana_program_error.ProgramError) := do
  let magic ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
      instruction_data { «end» := 4#usize }
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8))
      (Array.make 4#usize [ 65#u8, 83#u8, 56#u8, 73#u8 ]) ()
  let b ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 magic s
  if b then
    let r ← solana_rent.Rent.Insts.Solana_sysvarSysvar.get
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (r1, _) ←
        initializeTrace32
          processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
          program_id accounts instruction_data val ()
      ok (core.result.Result.Ok r1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (core.result.Result Unit solana_program_error.ProgramError)
        (core.convert.FromSame solana_program_error.ProgramError) residual
  else
    let s1 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8))
        (Array.make 4#usize [ 65#u8, 83#u8, 56#u8, 67#u8 ]) ()
    let b1 ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 magic s1
    if b1 then
      let r ← solana_rent.Rent.Insts.Solana_sysvarSysvar.get
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let (r1, _) ←
          checkpointTrace32
            processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
            program_id accounts instruction_data val ()
        ok (core.result.Result.Ok r1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (core.result.Result Unit solana_program_error.ProgramError)
          (core.convert.FromSame solana_program_error.ProgramError) residual
    else
      let s2 ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeFullSlice Std.U8))
          (Array.make 4#usize [ 65#u8, 83#u8, 56#u8, 68#u8 ]) ()
      let b2 ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 magic s2
      if b2 then
        let r ← solana_rent.Rent.Insts.Solana_sysvarSysvar.get
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let (r1, _) ←
            depositTrace32
              processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
              program_id accounts instruction_data val ()
          ok (core.result.Result.Ok r1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            (core.result.Result Unit solana_program_error.ProgramError)
            (core.convert.FromSame solana_program_error.ProgramError) residual
      else
        let s3 ←
          core.array.Array.index (core.ops.index.IndexSlice
            (core.slice.index.SliceIndexRangeFullSlice Std.U8))
            (Array.make 4#usize [ 65#u8, 83#u8, 81#u8, 56#u8 ]) ()
        let b3 ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 magic s3
        if b3 then
          let r ← solana_clock.Clock.Insts.Solana_sysvarSysvar.get
          let cf ← core.result.Result.Insts.CoreOpsTry.branch r
          match cf with
          | core.ops.control_flow.ControlFlow.Continue val =>
            let r1 ← solana_rent.Rent.Insts.Solana_sysvarSysvar.get
            let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
            match cf1 with
            | core.ops.control_flow.ControlFlow.Continue val1 =>
              let (r2, _) ←
                run32
                  processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
                  program_id accounts instruction_data val.slot val1 ()
              ok (core.result.Result.Ok r2)
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                (core.result.Result Unit solana_program_error.ProgramError)
                (core.convert.FromSame solana_program_error.ProgramError) residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              (core.result.Result Unit solana_program_error.ProgramError)
              (core.convert.FromSame solana_program_error.ProgramError) residual
        else
          ok (core.result.Result.Ok (core.result.Result.Err
            solana_program_error.ProgramError.InvalidInstructionData))

theorem dispatchTrace32_simulation
    (program_id : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (instruction_data : Slice Std.U8)
    (log : List (Entry32 processor.SolanaPoolCpiRuntimeV1)) :
    Projects Prod.fst (dispatchTrace32 program_id accounts instruction_data log)
      (processor.dispatch_pool_instruction_v1 program_id accounts instruction_data) := by
  unfold dispatchTrace32 processor.dispatch_pool_instruction_v1
  trace32_project
  all_goals first
  | (unfold initializeTrace32; apply liftTrace30_projects; exact initializeTrace_simulation _ _ _ _ _ _ _)
  | (unfold checkpointTrace32; apply liftTrace30_projects; exact checkpointTrace_simulation _ _ _ _ _ _ _)
  | (unfold depositTrace32; apply liftTrace30_projects; exact depositTrace_simulation _ _ _ _ _ _ _)
  | exact run32_simulation _ _ _ _ _ _ _ _

def processTrace32
    (program_id : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (instruction_data : Slice Std.U8) :
    Trace32 processor.SolanaPoolCpiRuntimeV1
      (core.result.Result Unit solana_program_error.ProgramError) := do
  let s ← lift (Array.to_slice (Std.Array.empty Std.U8))
  solana_program.program.set_return_data s
  let i ← processor.runtime_stack_height_v1
  let r ← processor.require_transaction_level_invocation_v1 i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let i1 := Slice.len instruction_data
    if i1 < 4#usize then
      ok (core.result.Result.Err solana_program_error.ProgramError.InvalidInstructionData)
    else
      let r1 ← dispatchTrace32 program_id accounts instruction_data
      match r1 with
      | core.result.Result.Ok result =>
        match result with
        | core.result.Result.Ok _ => ok (core.result.Result.Ok ())
        | core.result.Result.Err _ =>
          let s1 ← lift (Array.to_slice (Std.Array.empty Std.U8))
          solana_program.program.set_return_data s1
          ok result
      | core.result.Result.Err err => ok (core.result.Result.Err err)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      Unit (core.convert.FromSame solana_program_error.ProgramError) residual

theorem processTrace32_simulation
    (program_id : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (instruction_data : Slice Std.U8)
    (log : List (Entry32 processor.SolanaPoolCpiRuntimeV1)) :
    Projects Prod.fst (processTrace32 program_id accounts instruction_data log)
      (processor.process_instruction program_id accounts instruction_data) := by
  unfold processTrace32 processor.process_instruction
  trace32_project
  all_goals exact dispatchTrace32_simulation _ _ _ _

theorem process32_success_logged
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8)
    (success : processor.process_instruction program accounts data = .ok (.Ok ())) :
    ∃ log, processTrace32 program accounts data [] = .ok (.Ok (), log) := by
  have hp := processTrace32_simulation program accounts data []
  unfold Projects at hp
  rw [success] at hp
  obtain ⟨⟨answer, log⟩, hc, he⟩ := bind_ok_inv _ _ _ hp
  have ha := Result.ok_injective he
  exact ⟨log, by simpa only [← ha] using hc⟩

end AspisRefine.Pool.Combined32

/-! ### Extended Fold (`Faithful32`) and Restated Unadopted Rows (`RuntimeFaithful32`, `RuntimeFaithfulPool32`) -/

namespace AspisRefine.Pool.Faithful32
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
open AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30 AspisRefine.Pool.Combined32
open AspisRefine.Pool.Faithful31 AspisRefine.NativeSol

def effect32 {R : Type} (unsigned : InvocationPostState)
    (signed : SignedInvocationPostState) (verifier : InvocationPostState)
    (writePost : WriteDataPostState) (lamportPost : TransferLamportsPostState)
    (before : PhysicalAccountState) : Entry32 R → PhysicalAccountState
  | .pool c => poolEffect unsigned signed before c
  | .verifier (.invoke_for_return_data _ _ ix infos _) => verifier ix infos before
  | .WRITE account start stop bytes _ => writePost account start stop bytes before
  | .TRANSFER_LAMPORTS fromAcc toAcc amount _ => lamportPost fromAcc toAcc amount before

def fold32 {R : Type} (unsigned : InvocationPostState)
    (signed : SignedInvocationPostState) (verifier : InvocationPostState)
    (writePost : WriteDataPostState) (lamportPost : TransferLamportsPostState)
    (entry : PhysicalAccountState) (log : List (Entry32 R)) : PhysicalAccountState :=
  log.foldl (effect32 unsigned signed verifier writePost lamportPost) entry

def Endpoint32 {R : Type} (unsigned : InvocationPostState)
    (signed : SignedInvocationPostState) (verifier : InvocationPostState)
    (writePost : WriteDataPostState) (lamportPost : TransferLamportsPostState)
    (log : List (Entry32 R)) (root : Execution21) : Prop :=
  root.post = fold32 unsigned signed verifier writePost lamportPost root.pre log

theorem fold32_append {R : Type} (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState) (lp : TransferLamportsPostState)
    (entry : PhysicalAccountState) (l1 l2 : List (Entry32 R)) :
    fold32 u s v w lp entry (l1 ++ l2) = fold32 u s v w lp (fold32 u s v w lp entry l1) l2 :=
  List.foldl_append

theorem fold32_map_liftEntry30 {R : Type} (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState) (lp : TransferLamportsPostState)
    (entry : PhysicalAccountState) (log30 : List (Entry R)) :
    fold32 u s v w lp entry (log30.map liftEntry30) = fold u s v w entry log30 := by
  induction log30 generalizing entry with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.map_cons, fold32, fold, List.foldl_cons]
    have hstep : effect32 u s v w lp entry (liftEntry30 e) = effect u s v w entry e := by
      cases e with
      | pool c => rfl
      | verifier c => cases c; rfl
      | WRITE a lo hi b ans => rfl
    rw [hstep]
    exact ih (effect u s v w entry e)

end AspisRefine.Pool.Faithful32

namespace AspisX2
open Aeneas Aeneas.Std AspisRefine.Payment
open AspisRefine.Pool.Combined32 AspisRefine.Pool.Faithful32 AspisRefine.NativeSol

/-- UNADOPTED restated terminal faithfulness row (`RuntimeFaithful32`):
replaces `RuntimeFaithful31` over the extended log `run32` (which logs
`account_write.transfer_lamports_v1` via `Entry32.TRANSFER_LAMPORTS`), interpreting
lamport transfers with the ALREADY ADOPTED `AccountWriteBoundary.transferLamportsPoolFnV2`. -/
def _root_.AspisContracts.RuntimeFaithful32 {R : Type}
    (inst : processor.PoolCpiRuntimeV1 R) (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (slot : U64) (rent : solana_rent.Rent) (runtime : R)
    (unsigned : InvocationPostState) (signed : SignedInvocationPostState)
    (verifier : InvocationPostState) (writePost : WriteDataPostState)
    (lamportPost : TransferLamportsPostState)
    (root : Execution21) : Prop :=
  root.RootSuccess → ∀ after log,
    run32 inst program accounts data slot rent runtime [] = .ok ((.Ok (), after), log) →
    Endpoint32 unsigned signed verifier writePost lamportPost log root

/-- UNADOPTED restated whole-entrypoint faithfulness row (`RuntimeFaithfulPool32`):
replaces `RuntimeFaithfulPool6` over the extended dispatcher trace `processTrace32`,
covering all four handlers (`initialize`, `checkpoint`, `deposit`, `terminal` — SPL and native SOL). -/
def _root_.AspisContracts.RuntimeFaithfulPool32
    (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (unsigned : InvocationPostState) (signed : SignedInvocationPostState)
    (verifier : InvocationPostState) (writePost : WriteDataPostState)
    (lamportPost : TransferLamportsPostState)
    (root : Execution21) : Prop :=
  root.RootSuccess → ∀ log,
    processTrace32 program accounts data [] = .ok (.Ok (), log) →
    Endpoint32 unsigned signed verifier writePost lamportPost log root

end AspisX2

namespace AspisRefine.Pool.Faithful32
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
open AspisRefine.Pool.Combined32 AspisRefine.NativeSol

theorem satisfier32 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent) (r s : R)
    (unsigned : InvocationPostState) (signed : SignedInvocationPostState)
    (verifier : InvocationPostState) (writePost : WriteDataPostState)
    (lamportPost : TransferLamportsPostState)
    (entry : PhysicalAccountState) (log : List (Entry32 R))
    (ix : solana_instruction.Instruction) (signers : List solana_pubkey.Pubkey)
    (h : run32 inst program accounts data slot rent r [] = .ok ((.Ok (), s), log)) :
    AspisContracts.RuntimeFaithful32 inst program accounts data slot rent r
      unsigned signed verifier writePost lamportPost
      (.call ix accounts signers entry
        (fold32 unsigned signed verifier writePost lamportPost entry log)
        true (.atom entry (fold32 unsigned signed verifier writePost lamportPost entry log))) := by
  intro _ s' log' h'
  have he := Result.ok_injective (h.symm.trans h')
  have hl := congrArg Prod.snd he
  dsimp only at hl
  subst log'
  rfl

theorem pool_satisfier32
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8)
    (unsigned : InvocationPostState) (signed : SignedInvocationPostState)
    (verifier : InvocationPostState) (writePost : WriteDataPostState)
    (lamportPost : TransferLamportsPostState)
    (entry : PhysicalAccountState) (log : List (Entry32 processor.SolanaPoolCpiRuntimeV1))
    (ix : solana_instruction.Instruction) (signers : List solana_pubkey.Pubkey)
    (h : processTrace32 program accounts data [] = .ok (.Ok (), log)) :
    AspisContracts.RuntimeFaithfulPool32 program accounts data
      unsigned signed verifier writePost lamportPost
      (.call ix accounts signers entry
        (fold32 unsigned signed verifier writePost lamportPost entry log)
        true (.atom entry (fold32 unsigned signed verifier writePost lamportPost entry log))) := by
  intro _ log' h'
  have he := Result.ok_injective (h.symm.trans h')
  have hl := congrArg Prod.snd he
  dsimp only at hl
  subst log'
  rfl

#print axioms settleTrace32_simulation
#print axioms feeTrace32_simulation
#print axioms terminalTrace32_simulation
#print axioms run32_simulation
#print axioms dispatchTrace32_simulation
#print axioms processTrace32_simulation
#print axioms native_terminal_withdrawal_run32_has_lamport_entry
#print axioms native_terminal_fee_run32_has_lamport_entry
#print axioms fold32_map_liftEntry30
#print axioms satisfier32
#print axioms pool_satisfier32

end AspisRefine.Pool.Faithful32
end
