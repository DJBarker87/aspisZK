import AspisVaultAmountEffect3

/-! Row F, adopted by the owner on 23 November 2026 (OWNER-DECISIONS item 21), verbatim:

"The Token program refuses any transfer, burn or close that involves a frozen token account."

Class: SPL Token (standard Token program behaviour). This file is its projection form, in the vocabulary of the adopted
SPL-LEGACY-EXEC21 projection `amountEffect3`: `exec` returns `some` only for a successful instruction; the decoded
operation is `instructionOp3` (the decoder of `amountEffect3`); a decoded transfer, burn or close whose source or
destination account is frozen in the state before the instruction has no successful execution.

A frozen token account is a Token-program-owned, 165-byte image whose state byte (offset 108) is 2. The row speaks
only of transfer, burn and close; it states nothing about MintTo, Approve, SetAuthority, Thaw or any instruction in
which the account is not an endpoint. This is a raw successful-instruction projection, not a new axiom. -/
noncomputable section
namespace AspisX2
open AspisRefine.Pool.VaultCons AspisRefine.Payment
attribute [local instance] Classical.propDecidable

/-- Frozen legacy token account image. -/
def FrozenAccount48 (token : solana_pubkey.Pubkey) (a : account_write.AccountCopyV1) : Prop :=
  a.copied_owner = token ∧ a.copied_data.deref.val.length = 165 ∧
  (a.copied_data.deref.val.drop 108).head? = some (2#u8)

/-- CONTRACT HYPOTHESIS, row F. -/
def _root_.AspisContracts.SPL_LEGACY_EXEC21.frozenRefuses48
    (exec : solana_instruction.Instruction → PhysicalAccountState → Option PhysicalAccountState)
    (token : solana_pubkey.Pubkey) : Prop :=
  ∀ (r : Receipt1) (before after : PhysicalAccountState) (s d : solana_pubkey.Pubkey) (n : Nat),
    r.1.program_id = token → exec r.1 before = some after →
    (instructionOp3 r = some (AmountOp3.transfer s d n) →
      ¬ FrozenAccount48 token (before s) ∧ ¬ FrozenAccount48 token (before d)) ∧
    (instructionOp3 r = some (AmountOp3.burn s n) → ¬ FrozenAccount48 token (before s)) ∧
    (instructionOp3 r = some (AmountOp3.close s) → ¬ FrozenAccount48 token (before s))
end AspisX2
end
#print AspisContracts.SPL_LEGACY_EXEC21.frozenRefuses48
#print axioms AspisContracts.SPL_LEGACY_EXEC21.frozenRefuses48
