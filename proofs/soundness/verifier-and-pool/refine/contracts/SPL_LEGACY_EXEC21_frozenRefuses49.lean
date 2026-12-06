import contracts.SPL_LEGACY_EXEC21_frozenRefuses48

/-! Row F, corrected form (round 49). Adopted wording (OWNER-DECISIONS item 21), verbatim:

"The Token program refuses any transfer, burn or close that involves a frozen token account."

Class: SPL Token. Comparison with the pinned SPL Token processor (solana-program/token, commit
3d53b934b90d5b5d5716553fbcbf63aa20a07c70, program/src/processor.rs, sha256 400cdf9d...160a1):

* Transfer and TransferChecked share `process_transfer` (lines 227-341; dispatch 897 and 936). Lines 249-251:
  `if source_account.is_frozen() || destination_account.is_frozen() { return Err(TokenError::AccountFrozen.into()); }`
  Both endpoints are checked.
* Burn and BurnChecked share `process_burn` (lines 586-667; dispatch 920 and 948). Lines 601-603:
  `if source_account.is_frozen() { return Err(TokenError::AccountFrozen.into()); }`
* CloseAccount is `process_close_account` (lines 671-709; dispatch 924). The function contains no frozen check: it
  rejects only equal source and destination, a non-native source with a nonzero amount, and an authority failure.
  A frozen non-native account with amount zero is closed by a successful CloseAccount.

`frozenRefuses48` (contracts/SPL_LEGACY_EXEC21_frozenRefuses48.lean) states the close clause as well; that clause says more
than the pinned source lines. This file states exactly the transfer and burn clauses. The adopted item 21 wording speaks of
close; the difference concerns the contract, not the protocol: nothing proved in this lane uses the close clause (the Pool's
Token instructions are all TransferChecked, round 47). This is a raw successful-instruction projection, not a new axiom. -/
noncomputable section
namespace AspisX2
open AspisRefine.Pool.VaultCons AspisRefine.Payment
attribute [local instance] Classical.propDecidable

/-- CONTRACT HYPOTHESIS, row F restricted to the source lines (transfer and burn). -/
def _root_.AspisContracts.SPL_LEGACY_EXEC21.frozenRefuses49
    (exec : solana_instruction.Instruction → PhysicalAccountState → Option PhysicalAccountState)
    (token : solana_pubkey.Pubkey) : Prop :=
  ∀ (r : Receipt1) (before after : PhysicalAccountState) (s d : solana_pubkey.Pubkey) (n : Nat),
    r.1.program_id = token → exec r.1 before = some after →
    (instructionOp3 r = some (AmountOp3.transfer s d n) →
      ¬ FrozenAccount48 token (before s) ∧ ¬ FrozenAccount48 token (before d)) ∧
    (instructionOp3 r = some (AmountOp3.burn s n) → ¬ FrozenAccount48 token (before s))
end AspisX2
end
#print AspisContracts.SPL_LEGACY_EXEC21.frozenRefuses49
#print axioms AspisContracts.SPL_LEGACY_EXEC21.frozenRefuses49
