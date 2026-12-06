import AspisTransactionRealisation21
import contracts.RuntimeCpi_S2TrustedSdkBorrow_invokeSignedCopyOne
import contracts.RuntimeCpi_S2TrustedSdkBorrow_invokeSignedCopyTwo

/-! Occurrence domain for corrected RuntimeCpi/S2 copy contracts.
calls is the ordered reached-call list, not all possible physical states.
Its connection to the source log and actual seeds is a caller obligation.
No copied field, writable frame, or whole-handler result is stored here. -/
namespace AspisRefine.BorrowFix1
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment

def ReachedCall (calls : List Execution21) (n : Nat)
    (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
    (root : Execution21) : Prop :=
  calls[n]? = some root ∧ ∃ signers before after body,
    root = .call ix infos signers before after true body

/-- The next call's pre is exactly its predecessor's post, over all keys. -/
def SuccessiveCalls (calls : List Execution21) : Prop :=
  ∀ n a b, calls[n]? = some a → calls[n+1]? = some b → b.pre = a.post

end AspisRefine.BorrowFix1
