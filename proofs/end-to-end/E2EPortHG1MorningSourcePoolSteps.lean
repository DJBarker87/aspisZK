import E2EPortHG1MorningDepositOccurrences
import E2EPortHG3
import E2EPortHG1MorningDepositPrefix

/-! Recover Pool steps from the existing concrete committed-root class. -/

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.G1.SourcePoolSteps

open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.State.Log5 AspisRefine.State.Runtime6 AspisRefine.State.Fold8
open AspisRefine.Pool.InvocationEnv7 AspisRefine.Pool.InvocationEnv7.PortS
open AspisRefine.Pool.Combined32.PortS AspisE2E.OracleRow
open AspisE2E.PortH AspisE2E.PortH.G2 AspisE2E.PortH.G3
open AspisE2E.PortH.Night.Cost AspisE2E.PortH.Night.Sha AspisE2E.PortH.Night.AttemptedCalls
open AspisE2E.PortH.G1.DepositOccurrences
open AspisRefine.Pool.VaultConfig.Write6 AspisE2E.ForestBase.PortS

/-- The returned row uses the actual instruction and account slice at the
selected physical root. The full trace is the source run in that row. -/
def MatchesRoot {sp : TerminalSpec} (pool : solana_pubkey.Pubkey)
    (root : Execution21) (row : ReturnedPool sp) : Prop :=
  row.answer = .Ok () ∧ row.instruction.program_id = pool ∧
    ∃ sg before after body, root = .call row.instruction row.infos sg before after true body

private theorem returnedPool_of_root {sp : TerminalSpec} {pool : solana_pubkey.Pubkey}
    {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    {createExecute : SignedCopyOneSemantics} {u : InvocationPostState} {s : SignedInvocationPostState}
    {v : InvocationPostState} {w : WriteDataPostState}
    {lp : AspisRefine.NativeSol.TransferLamportsPostState}
    {root : Execution21}
    (source : RootClassE2ENoG3 sp pool cellBytes cellLamports createExecute u s v w lp root)
    (selected : atProgram pool root = true) :
    ∃ row : ReturnedPool sp, MatchesRoot pool root row := by
  cases source with
  | poolRoot env root success entry _ =>
      cases entry with
      | mk ix infos sg before after ok body rootEq prog run _ _ _ _ =>
          have successBit : ok = true := by
            rw [rootEq] at success
            exact success
          have atPid : processAt7V sp.host env ix.program_id infos ix.data.slice = .ok (.Ok ()) := by
            rw [prog]
            exact run
          obtain ⟨log, trace⟩ := (AspisE2E.PortH.G1.processAt7V_logged_iff sp env
            ix.program_id infos ix.data.slice (.Ok ())).mp atPid
          exact ⟨⟨ix, infos, env, .Ok (), log, trace⟩, rfl, prog, sg, before, after, body,
            by simpa only [successBit] using rootEq⟩
  | nonPoolRoot ix infos sg before after ok body ne _ _ _ _ _ =>
      simp only [atProgram, ne, decide_false] at selected
      cases selected

private theorem orderedRows {sp : TerminalSpec} (pool : solana_pubkey.Pubkey)
    (roots : List Execution21)
    (rowsAt : ∀ r ∈ roots, atProgram pool r = true → ∃ row : ReturnedPool sp, MatchesRoot pool r row) :
    ∃ rows : List (ReturnedPool sp), List.Forall₂ (MatchesRoot pool) (roots.filter (atProgram pool)) rows := by
  induction roots with
  | nil => exact ⟨[], .nil⟩
  | cons root tail ih =>
      obtain ⟨rows, related⟩ := ih (fun r hr => rowsAt r (List.mem_cons_of_mem _ hr))
      cases poolRoot : atProgram pool root
      · exact ⟨rows, by simpa only [List.filter_cons, poolRoot, Bool.false_eq_true, ite_false] using related⟩
      · obtain ⟨row, matchesRoot⟩ := rowsAt root List.mem_cons_self poolRoot
        exact ⟨row :: rows, by
          simpa only [List.filter_cons, poolRoot, ite_true] using List.Forall₂.cons matchesRoot related⟩

private theorem append_aligned {A B : Type} {R : A → B → Prop}
    {left more : List A} {bs rest : List B} (first : List.Forall₂ R left bs)
    (second : List.Forall₂ R more rest) : List.Forall₂ R (left ++ more) (bs ++ rest) := by
  induction first with
  | nil => exact second
  | cons row tail ih => exact .cons row ih

private theorem rowsFromTransactions {sp : TerminalSpec} {pool system : solana_pubkey.Pubkey}
    {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    {createExecute : SignedCopyOneSemantics} {u : InvocationPostState} {s : SignedInvocationPostState}
    {v : InvocationPostState} {w : WriteDataPostState}
    {lp : AspisRefine.NativeSol.TransferLamportsPostState}
    (ts : List ObservedTransaction13)
    (classified : ∀ tx ∈ ts,
      TxClassSharedE2ENoG3 sp pool system cellBytes cellLamports createExecute u s v w lp tx) :
    ∃ rows : List (ReturnedPool sp), List.Forall₂ (MatchesRoot pool) (committedPoolRoots pool ts) rows := by
  induction ts with
  | nil => exact ⟨[], .nil⟩
  | cons tx tail ih =>
      obtain ⟨rows, related⟩ := ih (fun t mem => classified t (List.mem_cons_of_mem _ mem))
      cases classified tx List.mem_cons_self with
      | committed committed _ _ roots =>
          obtain ⟨atTx, matched⟩ :=
            orderedRows pool tx.1.instructions (fun r hr => returnedPool_of_root (roots r hr))
          exact ⟨atTx ++ rows, by
            simpa only [committedPoolRoots, List.flatMap_cons, ite_eq_left committed] using append_aligned matched related⟩
      | failed rolledBack _ =>
          exact ⟨rows, by
            simpa only [committedPoolRoots, List.flatMap_cons, rolledBack, Bool.false_eq_true,
              ite_false, List.nil_append] using related⟩

/-- Reconstruct the Pool-only steps of every committed top-level occurrence
from the existing porth6 shared transaction classes. The list retains
order and multiplicity even when complete root observations repeat. -/
theorem committed_poolSteps_from_sources {sp : TerminalSpec} {pool system : solana_pubkey.Pubkey}
    {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    {createExecute : SignedCopyOneSemantics} {u : InvocationPostState} {s : SignedInvocationPostState}
    {v : InvocationPostState} {w : WriteDataPostState}
    {lp : AspisRefine.NativeSol.TransferLamportsPostState}
    (ts : List ObservedTransaction13)
    (classified : ∀ tx ∈ ts,
      TxClassSharedE2ENoG3 sp pool system cellBytes cellLamports createExecute u s v w lp tx) :
    ∃ steps : PoolSteps sp Unit,
      List.Forall₂ (MatchesRoot pool) (committedPoolRoots pool ts) (poolRows steps) ∧
      (poolRows steps).length = (committedPoolRoots pool ts).length := by
  obtain ⟨rows, related⟩ := rowsFromTransactions ts classified
  let steps : PoolSteps sp Unit := rows.map fun row => .pool row none
  have unchanged : poolRows steps = rows := by
    simp only [poolRows, steps, List.filterMap_map, Function.comp_def, StreamStep.poolEntry,
      List.filterMap_some]
  exact ⟨steps, unchanged.symm ▸ related, (congrArg List.length unchanged).trans related.length_eq.symm⟩

/-- The adopted failed-transaction class constrains rollback, but
it imposes no source or syscall condition on the reached instructions. -/
theorem failed_class_allows_any_instructions {sp : TerminalSpec} {pool system : solana_pubkey.Pubkey}
    {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    {createExecute : SignedCopyOneSemantics} {u : InvocationPostState} {s : SignedInvocationPostState}
    {v : InvocationPostState} {w : WriteDataPostState}
    {lp : AspisRefine.NativeSol.TransferLamportsPostState}
    (tx : ObservedTransaction13) (instructions : List Execution21)
    (failed : tx.1.committed = false) (rollback : AspisRefine.BorrowFix43.FailedTransactionRow43 system tx.1) :
    TxClassSharedE2ENoG3 sp pool system cellBytes cellLamports createExecute u s v w lp
      ({ tx.1 with instructions := instructions }, tx.2) :=
  .failed failed rollback

open AspisRefine.BorrowFix44 AspisE2E.ForestBase

private theorem noPool_preorder (pool : solana_pubkey.Pubkey) (root : Execution21)
    (clear : NoPool44 pool root) : ((inOrder root).filter (atProgram pool)) = [] := by
  induction root with
  | atom _ _ => rfl
  | seq first second ihFirst ihSecond =>
      simp only [inOrder, List.filter_append, ihFirst clear.1, ihSecond clear.2, List.nil_append]
  | call ix infos sg before after ok body ih =>
      simp only [inOrder, List.filter_cons, atProgram, clear.1, decide_false,
        Bool.false_eq_true, ite_false, ih clear.2]

/-- A committed non-Pool root contributes no Pool occurrence at any
depth, by the adopted all-succeeded and nested-gate source rows. -/
theorem committed_nonPool_preorder_empty {sp : TerminalSpec} {pool : solana_pubkey.Pubkey}
    {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    {createExecute : SignedCopyOneSemantics} {u : InvocationPostState} {s : SignedInvocationPostState}
    {v : InvocationPostState} {w : WriteDataPostState}
    {lp : AspisRefine.NativeSol.TransferLamportsPostState} {root : Execution21}
    (classified : RootClassE2ENoG3 sp pool cellBytes cellLamports createExecute u s v w lp root)
    (foreign : atProgram pool root = false) :
    ((inOrder root).filter (atProgram pool)) = [] := by
  cases classified with
  | poolRoot env root success entry _ =>
      cases entry with
      | mk ix infos sg before after ok body same program _ _ _ _ _ _ =>
          rw [same] at foreign
          simp only [atProgram, program, decide_true] at foreign
          cases foreign
  | nonPoolRoot ix infos sg before after ok body different all _ _ _ gate =>
      have inside := nested_pool_call_aborts pool body all.2 (nestedPoolGateS_orig pool body gate)
      exact noPool_preorder pool _ ⟨different, inside⟩

def returnedSuccess : core.result.Result Unit solana_program_error.ProgramError → Bool
  | .Ok _ => true
  | .Err _ => false

/-- On either returned program result, derive the log and row from the
source outcome. A separate caller-supplied log or counted value is not
needed for a rejected physical call that has a returning source run. -/
theorem returnedPool_from_observed_call (sp : TerminalSpec) (env : InvocationSyscalls7)
    (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
    (success : Bool) (answer : core.result.Result Unit solana_program_error.ProgramError)
    (source : processAt7V sp.host env ix.program_id infos ix.data.slice = .ok answer)
    (agrees : success = returnedSuccess answer) :
    ∃ row : ReturnedPool sp, row.instruction = ix ∧ row.infos = infos ∧ row.env = env ∧
      row.answer = answer ∧
      success = returnedSuccess row.answer := by
  obtain ⟨log, trace⟩ :=
    (AspisE2E.PortH.G1.processAt7V_logged_iff sp env ix.program_id infos ix.data.slice answer).mp source
  exact ⟨⟨ix, infos, env, answer, log, trace⟩, rfl, rfl, rfl, rfl, agrees⟩

#print axioms committed_nonPool_preorder_empty
#print axioms returnedPool_from_observed_call
open AspisE2E.PoolCostF AspisE2E.PoolCostF.PortS
open Aeneas.Std.Result

private theorem prefix_count {A B : Type} (r : Result A) (f : A → CR B) (g : A → Result B)
    (start : Nat) (next : ∀ x, r = .ok x → f x start = outc (g x) start) :
    ((monadLift r : CR A) >>= f) start = outc (r >>= g) start := by
  rcases result_trichotomy r with ⟨a, rfl⟩ | ⟨e, rfl⟩ | rfl
  · rw [lift_ok_bind, bind_tc_ok]
    exact next a rfl
  · rw [lift_fail_bind, bind_tc_fail, outc_fail]
  · rw [lift_div_bind, bind_tc_div, outc_div]

private theorem nested_gate_not_ok (height top : Usize)
    (constant : solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok top)
    (nested : height ≠ top) :
    processor.require_transaction_level_invocation_v1 height ≠ .ok (.Ok ()) := by
  intro kept
  unfold processor.require_transaction_level_invocation_v1 at kept
  rw [constant, Aeneas.Std.bind_ok] at kept
  have different : (height != top) = true := bne_iff_ne.mpr nested
  simp only [different, ite_true] at kept
  obtain ⟨err, _, result⟩ := AspisE2E.PoolCostF.bind_ok_inv' _ _ _ kept
  cases Result.ok_injective result

/-- A genuinely nested call is stopped by the original gate before the
counted dispatcher. Nothing about its rent, clock or instruction bytes
is needed to preserve its original query prefix of zero new calls. -/
theorem nested_counted_prefix (sp : TerminalSpec) (env : InvocationSyscalls7)
    (pid : solana_pubkey.Pubkey) (infos : Slice solana_account_info.AccountInfo)
    (data : Slice Std.U8) (start : Nat) (height top : Usize)
    (stack : env.stackHeight = .ok height)
    (constant : solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok top)
    (nested : height ≠ top) :
    processCountedAt sp env pid infos data start = outc (processAt7V sp.host env pid infos data) start := by
  unfold processCountedAt processAt7V
  simp only [lift, Aeneas.Std.bind_ok, lift_ok_bind]
  apply prefix_count
  intro _ _
  simp only [stack, Aeneas.Std.bind_ok, lift_ok_bind]
  apply prefix_count
  intro gate returned
  cases gate with
  | Ok u =>
      cases u
      exact (nested_gate_not_ok height top constant nested returned).elim
  | Err err =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_ok, lift_ok_bind]
      rfl

/-- The exact source facts needed to enter the counted dispatcher. -/
def DispatchReached (env : InvocationSyscalls7) (data : Slice Std.U8) : Prop :=
  ∃ height,
    solana_program.program.set_return_data (Array.to_slice (Std.Array.empty Std.U8)) = .ok () ∧
    env.stackHeight = .ok height ∧
    processor.require_transaction_level_invocation_v1 height = .ok (.Ok ()) ∧
    ¬ Slice.len data < 4#usize

/-- Every actual pre-dispatch stop retains the entry charge, including
outer failure or divergence of any pre-dispatch operation. -/
theorem stopped_before_dispatch_prefix (sp : TerminalSpec) (env : InvocationSyscalls7)
    (pid : solana_pubkey.Pubkey) (infos : Slice solana_account_info.AccountInfo)
    (data : Slice Std.U8) (start : Nat) (stopped : ¬ DispatchReached env data) :
    processCountedAt sp env pid infos data start = outc (processAt7V sp.host env pid infos data) start := by
  unfold processCountedAt processAt7V
  simp only [lift, Aeneas.Std.bind_ok, lift_ok_bind]
  apply prefix_count
  intro cleared clear
  cases cleared
  apply prefix_count
  intro height stack
  apply prefix_count
  intro gate returned
  cases gate with
  | Err err =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_ok, lift_ok_bind]
      rfl
  | Ok u =>
      cases u
      by_cases short : Slice.len data < 4#usize
      · simp only [core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_ok, lift_ok_bind,
          ite_eq_left short]
        rfl
      · exact (stopped ⟨height, clear, stack, returned, short⟩).elim

#print axioms stopped_before_dispatch_prefix

abbrev PoolAnswer := core.result.Result Unit solana_program_error.ProgramError
abbrev DispatchAnswer := core.result.Result PoolAnswer solana_program_error.ProgramError

/-- Capture the dispatch counter before evaluating the remaining entrypoint
operations. The report type permits separate observation of divergence. -/
structure DispatchPrefixReport where
  outcome : Result PoolAnswer
  charge : Nat

private def finishDispatch {M : Type → Type} [Monad M] [MonadLiftT Result M] :
    DispatchAnswer → M PoolAnswer
  | .Ok (.Ok _) => pure (.Ok ())
  | .Ok (.Err err) => do
      solana_program.program.set_return_data (Array.to_slice (Std.Array.empty Std.U8))
      pure (.Err err)
  | .Err err => pure (.Err err)

private theorem finishDispatch_count (answer : DispatchAnswer) (charge : Nat) :
    finishDispatch (M := CR) answer charge = outc (finishDispatch (M := Result) answer) charge := by
  cases answer with
  | Err err => rfl
  | Ok reply =>
      cases reply with
      | Ok _ => rfl
      | Err err =>
          unfold finishDispatch
          apply prefix_count
          intro _ _
          rfl

/-- Read the counter before the outer entrypoint handles the returned
dispatch result. If dispatch itself loses the counter, this split has
no report; it does not manufacture a zero-length prefix. -/
def reportAfterDispatch (counted : Result (Except Error DispatchAnswer × Nat)) :
    Option DispatchPrefixReport :=
  match counted.match with
  | .ok (.ok answer, charge) => some ⟨finishDispatch (M := Result) answer, charge⟩
  | .ok (.error e, charge) => some ⟨.fail e, charge⟩
  | _ => none

private theorem original_dispatch_split (sp : TerminalSpec) (env : InvocationSyscalls7)
    (pid : solana_pubkey.Pubkey) (infos : Slice solana_account_info.AccountInfo) (data : Slice Std.U8)
    (height : Usize)
    (clear : solana_program.program.set_return_data (Array.to_slice (Std.Array.empty Std.U8)) = .ok ())
    (stack : env.stackHeight = .ok height)
    (allowed : processor.require_transaction_level_invocation_v1 height = .ok (.Ok ()))
    (enough : ¬ Slice.len data < 4#usize) :
    processAt7V sp.host env pid infos data =
      Aeneas.Std.bind (dispatchAt7V sp.host env pid infos data) (finishDispatch (M := Result)) := by
  unfold processAt7V
  simp only [lift, Aeneas.Std.bind_ok, clear, stack, allowed,
    core.result.Result.Insts.CoreOpsTry.branch, ite_eq_right enough]
  congr 1
  funext answer
  cases answer with
  | Err _ => rfl
  | Ok reply =>
      cases reply with
      | Ok _ => rfl
      | Err err =>
          simp only [finishDispatch, clear]
          change _ = Aeneas.Std.bind (Result.ok ()) (fun _ => Result.ok (core.result.Result.Err err : PoolAnswer))
          rw [Aeneas.Std.bind_ok]

private theorem counted_dispatch_split (sp : TerminalSpec) (env : InvocationSyscalls7)
    (pid : solana_pubkey.Pubkey) (infos : Slice solana_account_info.AccountInfo) (data : Slice Std.U8)
    (height : Usize)
    (clear : solana_program.program.set_return_data (Array.to_slice (Std.Array.empty Std.U8)) = .ok ())
    (stack : env.stackHeight = .ok height)
    (allowed : processor.require_transaction_level_invocation_v1 height = .ok (.Ok ()))
    (enough : ¬ Slice.len data < 4#usize) :
    processCountedAt sp env pid infos data =
      (dispatchCountedAt sp env pid infos data >>= finishDispatch (M := CR)) := by
  unfold processCountedAt
  simp only [lift, lift_ok_bind, clear, stack, allowed,
    core.result.Result.Insts.CoreOpsTry.branch, ite_eq_right enough]
  funext start
  rw [bind_apply, bind_apply]
  congr 1
  funext entry
  obtain ⟨answer, state⟩ := entry
  cases answer with
  | error _ => rfl
  | ok answer =>
      cases answer with
      | Err _ => rfl
      | Ok reply => cases reply <;>
          simp only [k_ok, finishDispatch, clear, lift_ok_bind] <;> rfl

/-- Preserve the dispatch charge on either recorded counted result.
Reaching dispatch already shows that the later identical empty
return-data operation succeeds in this emitted model. -/
theorem reportAfterDispatch_exact
    (sp : TerminalSpec) (env : InvocationSyscalls7)
    (pid : solana_pubkey.Pubkey) (infos : Slice solana_account_info.AccountInfo) (data : Slice Std.U8)
    (view : AspisContracts.CoreSliceIteratorModel.FieldView2)
    (projection : AspisContracts.CoreSliceIteratorModel.FieldProjection2 view)
    (height : Usize) (start : Nat) (report : DispatchPrefixReport)
    (clear : solana_program.program.set_return_data (Array.to_slice (Std.Array.empty Std.U8)) = .ok ())
    (stack : env.stackHeight = .ok height)
    (allowed : processor.require_transaction_level_invocation_v1 height = .ok (.Ok ()))
    (enough : ¬ Slice.len data < 4#usize)
    (retained : reportAfterDispatch (dispatchCountedAt sp env pid infos data start) = some report) :
    processAt7V sp.host env pid infos data = report.outcome ∧
      processCountedAt sp env pid infos data start = outc report.outcome report.charge ∧
      report.charge ≤ start + 64 := by
  obtain ⟨charge, limit, sim⟩ := dispatchCountedAt_sim sp env view projection pid infos data start
  rw [original_dispatch_split sp env pid infos data height clear stack allowed enough,
    counted_dispatch_split sp env pid infos data height clear stack allowed enough, bind_apply, sim]
  unfold reportAfterDispatch at retained
  rw [sim] at retained
  rcases result_trichotomy (dispatchAt7V sp.host env pid infos data) with
    ⟨answer, returned⟩ | ⟨error, failed⟩ | diverged
  · simp only [returned, outc_ok, Result.match.ok] at retained
    cases retained
    refine ⟨?_, ?_, limit⟩
    · rw [returned, Aeneas.Std.bind_ok]
    · rw [returned, outc_ok, Aeneas.Std.bind_ok, k_ok]
      exact finishDispatch_count answer charge
  · simp only [failed, outc_fail, Result.match.ok] at retained
    cases retained
    refine ⟨?_, ?_, limit⟩
    · rw [failed, Aeneas.Std.bind_fail]
    · rw [failed, outc_fail, Aeneas.Std.bind_ok, k_error]
      exact (outc_fail error charge).symm
  · simp only [diverged, outc_div, Result.match.div] at retained
    cases retained

open AspisE2E.PortH.G1.DepositPrefix

private abbrev depositRuntime :=
  processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

private def finishDepositReport (report : DepositReport Unit) : DispatchPrefixReport :=
  let outcome := Aeneas.Std.bind report.outcome fun result => Result.ok (.Ok result.1 : DispatchAnswer)
  ⟨Aeneas.Std.bind outcome (finishDispatch (M := Result)), report.charge⟩

private theorem finish_counted_outcome (outcome : Result DispatchAnswer) (charge : Nat) :
    Aeneas.Std.bind (outc outcome charge) (CR.k (finishDispatch (M := CR))) =
      outc (Aeneas.Std.bind outcome (finishDispatch (M := Result))) charge := by
  rcases result_trichotomy outcome with ⟨value, rfl⟩ | ⟨e, rfl⟩ | rfl
  · rw [outc_ok, Aeneas.Std.bind_ok, k_ok, Aeneas.Std.bind_ok]
    exact finishDispatch_count value charge
  · rw [outc_fail, Aeneas.Std.bind_ok, k_error, Aeneas.Std.bind_fail, outc_fail]
  · rw [outc_div, Aeneas.Std.bind_div, Aeneas.Std.bind_div, outc_div]

def finishBranchReport (outcome : Result DispatchAnswer) (charge : Nat) : DispatchPrefixReport :=
  ⟨Aeneas.Std.bind outcome (finishDispatch (M := Result)), charge⟩

/-- Carry a source-matched dispatch prefix through the checked entrypoint. -/
theorem finishBranchReport_exact
    (sp : TerminalSpec) (env : InvocationSyscalls7)
    (pool : solana_pubkey.Pubkey) (infos : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (start charge : Nat) (outcome : Result DispatchAnswer)
    (reached : DispatchReached env data)
    (source : dispatchAt7V sp.host env pool infos data = outcome)
    (counted : dispatchCountedAt sp env pool infos data start = outc outcome charge) :
    processAt7V sp.host env pool infos data = (finishBranchReport outcome charge).outcome ∧
      processCountedAt sp env pool infos data start = outc (finishBranchReport outcome charge).outcome charge := by
  obtain ⟨height, clear, stack, allowed, enough⟩ := reached
  refine ⟨?_, ?_⟩
  · rw [original_dispatch_split sp env pool infos data height clear stack allowed enough, source]
    rfl
  · rw [counted_dispatch_split sp env pool infos data height clear stack allowed enough, bind_apply, counted]
    exact finish_counted_outcome outcome charge

/-- The AS8D attempt report reads the loader prefix once and retains
that count through both the actual deposit suffix and the entrypoint. -/
def reportDepositAttempt (pool : solana_pubkey.Pubkey) (infos : Slice solana_account_info.AccountInfo)
    (data : Slice Std.U8) (rent : solana_rent.Rent) (start : Nat) :
    Option DispatchPrefixReport :=
  (runDepositPrefix depositRuntime pool infos data rent () start).map finishDepositReport

theorem reportDepositAttempt_exact
    (sp : TerminalSpec) (env : InvocationSyscalls7)
    (pool : solana_pubkey.Pubkey) (infos : Slice solana_account_info.AccountInfo) (data : Slice Std.U8)
    (view : AspisContracts.CoreSliceIteratorModel.FieldView2)
    (projection : AspisContracts.CoreSliceIteratorModel.FieldProjection2 view)
    (height : Usize) (rent : solana_rent.Rent) (start : Nat) (report : DispatchPrefixReport)
    (clear : solana_program.program.set_return_data (Array.to_slice (Std.Array.empty Std.U8)) = .ok ())
    (stack : env.stackHeight = .ok height)
    (allowed : processor.require_transaction_level_invocation_v1 height = .ok (.Ok ()))
    (enough : ¬ Slice.len data < 4#usize)
    (magic : Slice Std.U8)
    (magicRead : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
        data { «end» := 4#usize } = .ok magic)
    (magicBytes : magic.val = [65#u8, 83#u8, 56#u8, 68#u8])
    (rentValue : env.rent = .ok (.Ok rent))
    (retained : reportDepositAttempt pool infos data rent start = some report) :
    processAt7V sp.host env pool infos data = report.outcome ∧
      processCountedAt sp env pool infos data start = outc report.outcome report.charge ∧
      report.charge ≤ start + 64 := by
  unfold reportDepositAttempt at retained
  cases loadedPrefix : runDepositPrefix depositRuntime pool infos data rent () start with
  | none => simp [loadedPrefix] at retained
  | some entry =>
      simp only [loadedPrefix, Option.map_some, Option.some.injEq] at retained
      subst report
      obtain ⟨raw, counted, budget⟩ := dispatchDepositPrefix_exact view projection sp env pool infos data
        rent start entry magic magicRead magicBytes rentValue loadedPrefix
      refine ⟨?_, ?_, budget⟩
      · rw [original_dispatch_split sp env pool infos data height clear stack allowed enough, raw]
        rfl
      · rw [counted_dispatch_split sp env pool infos data height clear stack allowed enough, bind_apply, counted]
        exact finish_counted_outcome _ _

#print axioms finishBranchReport_exact
#print axioms reportDepositAttempt_exact
#print axioms reportAfterDispatch_exact
#print axioms nested_counted_prefix
#print axioms failed_class_allows_any_instructions
#print axioms committed_poolSteps_from_sources

end AspisE2E.PortH.G1.SourcePoolSteps
