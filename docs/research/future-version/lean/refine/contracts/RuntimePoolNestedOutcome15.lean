import AspisVaultNestedResult15
import AspisVaultTraceComplete6

/-! NAMED PENDING, NOT ADOPTED. Round-15 fallback: only the raw success/source
success implication at a nested Pool frame. No raw-child equality, absence of
children, signer absence, or account endpoint is asserted by this row.

Motivation: Pool pin 25693841f3e, processor.rs:1087-1100,1248-1265. The gate
precedes every handler. RuntimeStackHeight row 66 and SdkConstant row 30 supply
the deployed height equations. The adopted successful-only endpoint rows do
not link a rejected source invocation to the raw call's success flag.

Application must identify this very invocation, its actual account infos,
instruction bytes, height and deployed source. Forwarding is unrestricted.
Execution21.post already rolls back a false call; no whole-transaction
RuntimeAtomic6 assertion is added here. -/
noncomputable section
namespace AspisX2
open Aeneas Aeneas.Std AspisRefine.Payment

/-- At this nested Pool boundary, raw success must imply emitted processor
success. This is the exact rejected-call outcome path missing from the
successful endpoint clause, not a general execution/log correspondence row. -/
def _root_.AspisContracts.RuntimePoolNestedOutcome15
    (pool : solana_pubkey.Pubkey) (height top : Usize) : Execution21 → Prop
  | .call ix accounts _ _ _ success _ =>
      ix.program_id = pool →
      processor.runtime_stack_height_v1 = .ok height →
      solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok top →
      height ≠ top → success = true →
      processor.process_instruction pool accounts ix.data.slice = .ok (.Ok ())
  | _ => True
end AspisX2

namespace AspisRefine.Pool.VaultCons.Hybrid15
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
open Trace6

/-- Failed calls satisfy the proposed implication independently of any
endpoint, body or source equation. This is a logical witness, not adoption. -/
theorem nested_outcome_satisfier15
    (pool : solana_pubkey.Pubkey) (height top : Usize)
    (ix : solana_instruction.Instruction) (accounts : Slice solana_account_info.AccountInfo)
    (signers : List solana_pubkey.Pubkey) (before tentative : PhysicalAccountState)
    (body : Execution21) :
    AspisContracts.RuntimePoolNestedOutcome15 pool height top
      (.call ix accounts signers before tentative false body) := by
  intro _ _ _ _ impossible
  cases impossible

/-- Every purported raw-successful nested Pool invocation violates this row
under the adopted height observations, even with an unchanged endpoint. -/
theorem nested_outcome_violator15
    (pool : solana_pubkey.Pubkey) (height top : Usize)
    (stack : processor.runtime_stack_height_v1 = .ok height)
    (constant : solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok top)
    (nested : height ≠ top)
    (ix : solana_instruction.Instruction) (program : ix.program_id = pool)
    (accounts : Slice solana_account_info.AccountInfo) (signers : List solana_pubkey.Pubkey)
    (before tentative : PhysicalAccountState) (body : Execution21) :
    ¬ AspisContracts.RuntimePoolNestedOutcome15 pool height top
      (.call ix accounts signers before tentative true body) := by
  intro row
  exact nested_not_success15 pool accounts ix.data.slice height top stack constant nested
    (row program stack constant nested rfl)

/-- Conditional closure of the ONE nested frame: its effective whole-account
endpoint is its entry, and none of its forwarded descendants contributes a
committed-effect occurrence. No assertion that its raw body is empty. -/
theorem nested_effective_identity15
    (pool : solana_pubkey.Pubkey) (height top : Usize)
    (stack : processor.runtime_stack_height_v1 = .ok height)
    (constant : solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok top)
    (nested : height ≠ top)
    (ix : solana_instruction.Instruction) (program : ix.program_id = pool)
    (accounts : Slice solana_account_info.AccountInfo) (signers : List solana_pubkey.Pubkey)
    (before tentative : PhysicalAccountState) (success : Bool) (body : Execution21)
    (row : AspisContracts.RuntimePoolNestedOutcome15 pool height top
      (.call ix accounts signers before tentative success body))
    (path : List Nat) (ancestors : List solana_pubkey.Pubkey) :
    success = false ∧
      (Execution21.call ix accounts signers before tentative success body).post = before ∧
      occurrences6 path ancestors (.call ix accounts signers before tentative success body) = [] := by
  cases success with
  | false => exact ⟨rfl,rfl,rfl⟩
  | true => exact False.elim (nested_outcome_violator15 pool height top stack constant nested
      ix program accounts signers before tentative body row)

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @nested_outcome_satisfier15
#check @nested_outcome_violator15
#check @nested_effective_identity15
#print axioms nested_outcome_satisfier15
#print axioms nested_outcome_violator15
#print axioms nested_effective_identity15
end AspisRefine.Pool.VaultCons.Hybrid15
end
