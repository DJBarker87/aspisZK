import contracts.RuntimeCpi_copyOccurrence1

/-! RuntimeStackHeight: observed invocation depth at one selected invocation.
The reached list includes rejected calls. The invocation's path/depth and
source observation provenance are caller obligations, not supplied by Nat. -/
namespace AspisRefine.BorrowFix3
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment

def ReachedInvocation (calls : List Execution21) (n : Nat)
    (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
    (root : Execution21) : Prop :=
  calls[n]? = some root ∧ ∃ signers before after success body,
    root = .call ix infos signers before after success body
end AspisRefine.BorrowFix3
namespace AspisX2
open Aeneas Aeneas.Std AspisRefine.Payment AspisRefine.BorrowFix3

def _root_.AspisContracts.RuntimeStackHeight.stackHeightAt
    (observe : Nat → Result Usize) (calls : List Execution21) (n : Nat)
    (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
    (root : Execution21) (depth : Usize) : Prop :=
  ReachedInvocation calls n ix infos root → observe n = .ok depth
end AspisX2
