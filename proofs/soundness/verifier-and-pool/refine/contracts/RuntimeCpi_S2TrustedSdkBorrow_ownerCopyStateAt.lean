import contracts.RuntimeCpi_copyOccurrence1

/-! Corrected occurrence-indexed realization of the adopted RuntimeCpi +
S2TrustedSdkBorrow copy row. No unguarded all-before physical linkage.
execute n is this reached occurrence's read-back semantics. Connecting it
to the emitted boundary at that occurrence remains a source/runtime obligation.
Frames and error propagation are separate contracts, not asserted here. -/
namespace AspisX2
open Aeneas Aeneas.Std AspisRefine.Payment AspisRefine.BorrowFix1

abbrev OwnerCopySemantics1 := solana_instruction.Instruction →
  Slice solana_account_info.AccountInfo → Slice (Slice (Slice U8)) → Usize → Usize →
  Result (core.result.Result (solana_pubkey.Pubkey × account_write.AccountCopyV1)
    solana_program_error.ProgramError)

def _root_.AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.ownerCopyStateAt
    (execute : Nat → OwnerCopySemantics1) (calls : List Execution21) (n : Nat)
    (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
    (seeds : Slice (Slice (Slice U8))) (ownerIndex copyIndex : Usize) (root : Execution21) : Prop :=
  ReachedCall calls n ix infos root → ∀ owner copy account,
    execute n ix infos seeds ownerIndex copyIndex = .ok (.Ok (owner,copy)) →
    Slice.index_usize infos copyIndex = .ok account →
    root.post account.key = copy

#print axioms AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.ownerCopyStateAt
end AspisX2
