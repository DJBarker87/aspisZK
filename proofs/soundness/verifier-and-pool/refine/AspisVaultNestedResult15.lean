import AspisVaultNestedGate11
import AspisStateRuntime6

/-! Round 15: audit the successful-only endpoint domain before applying it to
an invocation rejected by the nested gate. No physical outcome is assumed. -/
noncomputable section
namespace AspisRefine.Pool.VaultCons.Hybrid15
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
open AspisRefine.State.Log5 AspisRefine.Pool.Combined30
open AspisRefine.Pool.Faithful31

theorem nested_not_success15
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (height top : Usize)
    (stack : processor.runtime_stack_height_v1 = .ok height)
    (constant : solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok top)
    (nested : height ≠ top) :
    processor.process_instruction program accounts data ≠ .ok (.Ok ()) := by
  intro computed
  have neq : (height != top) = true := by simpa only [bne_iff_ne] using nested
  unfold processor.process_instruction processor.require_transaction_level_invocation_v1 at computed
  simp only [stack,constant,Aeneas.Std.bind_ok,Aeneas.Std.lift,
    neq,↓reduceIte] at computed
  trace_steps computed

/-- The instrumented process cannot have a successful source log, including
when return-data clearing or another external operation aborts. -/
theorem nested_no_success_log15
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (height top : Usize)
    (stack : processor.runtime_stack_height_v1 = .ok height)
    (constant : solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok top)
    (nested : height ≠ top)
    (log : List (Entry processor.SolanaPoolCpiRuntimeV1)) :
    processTrace5 program accounts data [] ≠ .ok (.Ok (),log) := by
  intro computed
  have projected := processTrace5_simulation program accounts data []
  rw [computed] at projected
  have source : .ok (.Ok ()) = processor.process_instruction program accounts data := by
    simpa only [AspisRefine.Pool.Logged28.Projects, Aeneas.Std.bind_tc_eq, Aeneas.Std.bind_ok] using projected
  exact nested_not_success15 program accounts data height top stack constant nested source.symm

/-- Complete returned nested source domain: any returned result is an error,
and its computed CPI/WRITE log is empty. No successful-return or error-code
assumption is needed; aborts have no returned-result equation. -/
theorem nested_computed15
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (height top : Usize)
    (stack : processor.runtime_stack_height_v1 = .ok height)
    (constant : solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok top)
    (nested : height ≠ top)
    (answer : core.result.Result Unit solana_program_error.ProgramError)
    (log : List (Entry processor.SolanaPoolCpiRuntimeV1))
    (computed : processTrace5 program accounts data [] = .ok (answer,log)) :
    log = [] ∧ ∃ err, answer = .Err err := by
  refine ⟨AspisRefine.Pool.VaultConfig.Gate11.nested_no_calls11 program accounts data height top
    stack constant nested answer log computed, ?_⟩
  cases answer with
  | Ok unit =>
    cases unit
    exact False.elim (nested_no_success_log15 program accounts data height top stack constant nested log computed)
  | Err err => exact ⟨err,rfl⟩

/-- The adopted processor endpoint clause is vacuous on precisely this source
domain. It admits ANY supplied raw node; it does not establish its outcome. -/
theorem nested_faithful_vacuous15
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (height top : Usize)
    (stack : processor.runtime_stack_height_v1 = .ok height)
    (constant : solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok top)
    (nested : height ≠ top)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState) (node : Execution21) :
    AspisContracts.RuntimeFaithfulPool6 program accounts data u s v w node := by
  intro _ log computed
  exact False.elim (nested_no_success_log15 program accounts data height top stack constant nested log computed)

/-- A countermodel to inference from this endpoint clause alone, conditional
only on the actual nested observations and two distinct supplied states. It
is NOT claimed to satisfy the missing source/raw-outcome interpretation. -/
theorem nested_endpoint_gap15
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (height top : Usize)
    (stack : processor.runtime_stack_height_v1 = .ok height)
    (constant : solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok top)
    (nested : height ≠ top)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (ix : solana_instruction.Instruction) (signers : List solana_pubkey.Pubkey)
    (before after : PhysicalAccountState) (different : after ≠ before) :
    let node := Execution21.call ix accounts signers before after true (.atom before after)
    AspisContracts.RuntimeFaithfulPool6 program accounts data u s v w node ∧
      node.post ≠ node.pre := by
  exact ⟨nested_faithful_vacuous15 program accounts data height top stack constant nested u s v w _, different⟩

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @nested_not_success15
#check @nested_no_success_log15
#check @nested_computed15
#check @nested_faithful_vacuous15
#check @nested_endpoint_gap15
#print axioms nested_not_success15
#print axioms nested_no_success_log15
#print axioms nested_computed15
#print axioms nested_faithful_vacuous15
#print axioms nested_endpoint_gap15
end AspisRefine.Pool.VaultCons.Hybrid15
end
