import contracts.RuntimeCpi_copyOccurrence1

/-! Corrected occurrence-indexed realization of the adopted RuntimeCpi +
S2TrustedSdkBorrow copy row. No unguarded all-before physical linkage.
execute n is this reached occurrence's read-back semantics. Connecting it
to the emitted boundary at that occurrence remains a source/runtime obligation.
Frames and error propagation are separate contracts, not asserted here. -/
namespace AspisX2
open Aeneas Aeneas.Std AspisRefine.Payment AspisRefine.BorrowFix1

def _root_.AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneStateAt
    (execute : Nat → SignedCopyOneSemantics) (calls : List Execution21) (n : Nat)
    (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
    (seeds : Slice (Slice (Slice U8))) (index : Usize) (root : Execution21) : Prop :=
  ReachedCall calls n ix infos root → ∀ copy account,
    execute n ix infos seeds index = .ok (.Ok copy) →
    Slice.index_usize infos index = .ok account →
    root.post account.key = copy

#print axioms AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneStateAt
end AspisX2
