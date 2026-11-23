import AspisVaultAmountEffect3

/-! Row G, adopted by the owner on 23 November 2026 (OWNER-DECISIONS item 25), verbatim:

"Freezing or thawing a token account changes only whether it is frozen."

Class: SPL Token. Projection form, in the vocabulary of `amountEffect3`: `exec` returns `some` only for a successful
instruction. Source (solana-program/token, commit 3d53b934b90d5b5d5716553fbcbf63aa20a07c70, program/src/processor.rs,
`process_toggle_freeze_account`, lines 713-753; dispatch 928 and 932; wire tags FreezeAccount 10 and ThawAccount 11,
spl-token-interface 2.0.0 instruction.rs lines 525-526): the function reads account 0, sets its `state` field to
`Frozen` (freeze) or `Initialized` (thaw), lines 745-749, and packs the account back into the same data buffer
(`Account::pack`, line 751); no other field of the account is written, and no other account is written.

Statement: for a successful instruction of the Token program whose first data byte is 10 or 11 and whose first account meta
is `s`, the account `s` after the instruction has the same owner, the same lamports and the same data except for the state
byte (offset 108), which is 2 (Frozen) after a freeze and 1 (Initialized) after a thaw. Nothing is stated about any other
account: the item 25 wording speaks of "a token account" only. This is a raw successful-instruction projection, not a new
axiom. -/
noncomputable section
namespace AspisX2
open AspisRefine.Pool.VaultCons AspisRefine.Payment
attribute [local instance] Classical.propDecidable

/-- CONTRACT HYPOTHESIS, row G. -/
def _root_.AspisContracts.SPL_LEGACY_EXEC21.freezeThawState49
    (exec : solana_instruction.Instruction → PhysicalAccountState → Option PhysicalAccountState)
    (token : solana_pubkey.Pubkey) : Prop :=
  ∀ (r : Receipt1) (before after : PhysicalAccountState) (s : solana_pubkey.Pubkey) (tag : Aeneas.Std.U8),
    r.1.program_id = token → exec r.1 before = some after →
    r.1.data.slice.val.head? = some tag → metaKey1 r.1 0 = some s →
    (tag = 10#u8 ∨ tag = 11#u8) →
      (after s).copied_owner = (before s).copied_owner ∧
      (after s).copied_lamports = (before s).copied_lamports ∧
      (after s).copied_data.deref.val =
        (before s).copied_data.deref.val.set 108 (if tag = 10#u8 then 2#u8 else 1#u8)
end AspisX2
end
#print AspisContracts.SPL_LEGACY_EXEC21.freezeThawState49
#print axioms AspisContracts.SPL_LEGACY_EXEC21.freezeThawState49
