import contracts.RuntimeCpi_unpassedAccountsAt18

/-! RuntimeCpi R:131: no writable instruction meta permits a physical change. -/
set_option autoImplicit false
namespace AspisX2
open Aeneas Aeneas.Std AspisRefine.Payment AspisRefine.BorrowFix1

def _root_.AspisContracts.RuntimeCpi.readonlyAccountsAt18
    (calls : List Execution21) (n : Nat) (ix : solana_instruction.Instruction)
    (infos : Slice solana_account_info.AccountInfo) (root : Execution21) : Prop :=
  ReachedCall calls n ix infos root →
  ∀ key, (∀ m ∈ ix.accounts.val, m.pubkey = key → m.is_writable = false) →
    root.post key = root.pre key
end AspisX2
