import E2EPortHG1MorningDispatchBudget
import contracts.RuntimeStackHeight_stackHeightAt

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.G1.NestedStack

open Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool.InvocationEnv7
open AspisE2E.OracleRow AspisE2E.ForestBase.PortS
open AspisE2E.PortH.Night.AttemptedCalls
open AspisE2E.PortH.G1.DispatchBudget
open AspisRefine.BorrowFix3

attribute [local instance] Classical.propDecidable

/-- Any reached Pool occurrence inside a tree supplied with the existing
nested gate has that gate's own per-invocation stack observation. -/
theorem nested_stack_of_gate (sp : TerminalSpec) (pool : solana_pubkey.Pubkey)
    (tree : Execution21) (gate : NestedPoolGateS sp pool tree) (occurrence : Execution21)
    (member : occurrence ∈ (inOrder tree).filter (atProgram pool)) :
    ∃ env : InvocationSyscalls7, ∃ height top : Usize,
      env.stackHeight = .ok height ∧
      solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok top ∧
      height ≠ top ∧ dispatchAllowance env occurrence = 0 := by
  induction tree with
  | atom => cases member
  | seq first second ihFirst ihSecond =>
    simp only [inOrder, List.filter_append, List.mem_append] at member
    rcases member with first | second
    · exact ihFirst gate.1 first
    · exact ihSecond gate.2 second
  | call ix infos sg before tentative ok body ih =>
    obtain ⟨inside, atPool⟩ := List.mem_filter.mp member
    rcases List.mem_cons.mp inside with rfl | nested
    · have program : ix.program_id = pool := of_decide_eq_true atPool
      obtain ⟨env, height, top, stack, constant, different, _⟩ := gate.1 program
      exact ⟨env, height, top, stack, constant, different,
        nested_dispatchAllowance_zero env ix infos sg before tentative ok body height top
          stack constant different⟩
    · exact ih gate.2 (List.mem_filter.mpr ⟨nested, atPool⟩)

/-- Apply the adopted stack syscall row at the precise reached-call
position. It works also when the physical invocation or its enclosing
transaction fails. The path's depth and the corresponding observation
remain the two inputs documented by the adopted row. -/
theorem nested_dispatch_of_observed_stack (env : InvocationSyscalls7)
    (calls : List Execution21) (n : Nat) (depth top : Usize)
    (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
    (signers : List solana_pubkey.Pubkey) (before tentative : PhysicalAccountState)
    (success : Bool) (body : Execution21)
    (reached : calls[n]? = some (.call ix infos signers before tentative success body))
    (stack : AspisContracts.RuntimeStackHeight.stackHeightAt (fun _ => env.stackHeight)
      calls n ix infos (.call ix infos signers before tentative success body) depth)
    (constant : solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok top)
    (nested : depth ≠ top) :
    dispatchAllowance env (.call ix infos signers before tentative success body) = 0 :=
  nested_dispatchAllowance_zero env ix infos signers before tentative success body depth top
    (stack ⟨reached, signers, before, tentative, success, body, rfl⟩) constant nested

/-- A raw failed call satisfies the adopted outcome implication even at
an environment that reports top-level height. The outcome implication
therefore cannot supply the stack observation needed by the cost proof. -/
theorem failed_outcome_does_not_supply_nested_height
    (env : InvocationSyscalls7) (pool : solana_pubkey.Pubkey) (depth top : Usize)
    (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
    (signers : List solana_pubkey.Pubkey) (before tentative : PhysicalAccountState)
    (body : Execution21) :
    let e := { env with stackHeight := .ok top }
    AspisContracts.RuntimePoolNestedOutcome15At7 e pool depth top
      (.call ix infos signers before tentative false body) ∧
    ¬ (∃ height, e.stackHeight = .ok height ∧ height ≠ top) := by
  refine ⟨nested_outcome_satisfier7 _ pool depth top ix infos signers before tentative body, ?_⟩
  rintro ⟨height, read, different⟩
  exact different (Result.ok_injective read).symm

#print axioms nested_stack_of_gate
#print axioms nested_dispatch_of_observed_stack
#print axioms failed_outcome_does_not_supply_nested_height
end AspisE2E.PortH.G1.NestedStack
