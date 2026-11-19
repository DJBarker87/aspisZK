import contracts.RuntimeCpi_copyOccurrence1

/-! RuntimeCpi R:131, unpassed-account projection at one reached CPI.
The state is selected by the occurrence, never universally varied. -/
set_option autoImplicit false
namespace AspisX2
open Aeneas Aeneas.Std AspisRefine.Payment AspisRefine.BorrowFix1

def _root_.AspisContracts.RuntimeCpi.unpassedAccountsAt18
    (calls : List Execution21) (n : Nat) (ix : solana_instruction.Instruction)
    (infos : Slice solana_account_info.AccountInfo) (root : Execution21) : Prop :=
  ReachedCall calls n ix infos root →
  ∀ key, (∀ meta ∈ ix.accounts.val, meta.pubkey ≠ key) → root.post key = root.pre key

end AspisX2
