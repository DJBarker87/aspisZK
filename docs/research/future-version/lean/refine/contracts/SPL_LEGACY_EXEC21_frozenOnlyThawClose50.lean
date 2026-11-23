import contracts.SPL_LEGACY_EXEC21_frozenRefuses49

/-! Row H, adopted by the owner on 23 November 2026 (OWNER-DECISIONS item 27), verbatim:

"The Token program changes a frozen token account only by thawing it or closing it."

Class: SPL Token. Projection form, in the vocabulary of `amountEffect3`, `frozenRefuses49` and `freezeThawState49`: `exec`
returns `some` only for a successful instruction.

Source (solana-program/token, commit 3d53b934b90d5b5d5716553fbcbf63aa20a07c70, program/src/processor.rs, 1347 lines, sha256
400cdf9d6d5d18cb3cade83abda7ad4ffb3894ede5e29c189cf8fa2dfa5160a1; wire tags from spl-token-interface 2.0.0). The processor
dispatch is `Processor::process` (lines 855-1002). Every entry point, with what it does to a frozen account image
(165 bytes, state byte 2, `is_native` tag zero):

* Transfer, TransferChecked, `process_transfer` (227-341): lines 249-251 return `AccountFrozen` when the source or the
  destination is frozen.
* Approve, ApproveChecked, `process_approve` (344-391): lines 364-366 return `AccountFrozen` for a frozen source.
* Revoke, `process_revoke` (395-419): lines 403-405 return `AccountFrozen` for a frozen source.
* SetAuthority, `process_set_authority` (423-517): on the 165-byte branch, lines 436-438 return `AccountFrozen`.
* MintTo, MintToChecked, `process_mint_to` (521-582): lines 533-535 return `AccountFrozen` for a frozen destination.
* Burn, BurnChecked, `process_burn` (586-667): lines 601-603 return `AccountFrozen` for a frozen source.
* FreezeAccount, ThawAccount, `process_toggle_freeze_account` (713-753): a freeze of a frozen account is `InvalidState`
  (724-726); a thaw sets the state byte to Initialized and packs the account (745-751). This is the thaw alternative.
* CloseAccount, `process_close_account` (671-709): no frozen check. A successful close credits the first account's lamports to
  the destination (700-703), sets its lamports to zero (705) and calls `delete_account` (706), which resizes the data to
  zero (`delete_account`, 1030-1045, assigns the system program and resizes to zero). This is the close alternative. The destination account of a close receives lamports and is not otherwise written.
* InitializeAccount, InitializeAccount2, InitializeAccount3, `_process_initialize_account` (83-142): lines 105-107 return
  `AlreadyInUse` for an account whose state is not Uninitialized, which a frozen one is not.
* InitializeMint, InitializeMint2 and InitializeMultisig, InitializeMultisig2 (27-80, 172-224): they unpack a mint (82 bytes)
  or a multisig (355 bytes) image with `unpack_unchecked` (43, 186), which rejects a 165-byte account because the `Pack`
  length check requires the exact length (the adopted amountEffect3 row records the same: mint and multisig pack incompatible lengths).
* SyncNative, `process_sync_native` (757-785): no frozen check; it writes the account only when `is_native` is set (lines
  772-781) and otherwise returns `NonNativeNotSupported`. A frozen account cannot be native (line 727-729 refuses to freeze a
  native account), so the clause below is stated for an image whose `is_native` tag is zero.
* GetAccountDataSize, InitializeImmutableOwner, AmountToUiAmount, UiAmountToAmount (789-852): write no account.

So a successful instruction changes a frozen non-native account only through the thaw or through the close. The one other
effect on such an account is the lamport credit when it is the DESTINATION of someone else's close (700-703); the contract
therefore compares the owner and the data and does not mention lamports.

Statement: for a successful instruction of the Token program and an account `k` whose image before is a frozen, non-native
legacy token image (owner `token`, 165 bytes, state byte 2, `is_native` tag bytes 109 to 112 zero), one of: (i) the
instruction's first data byte is 11 and its first account meta is `k` (a thaw; what a thaw changes is row G,
`freezeThawState49`); (ii) the first data byte is 9 and the first account meta is `k` (a close), and the account's data after
the instruction is empty (the source's `delete_account`); (iii) the account's owner and data are the same after as before.
The contract says nothing about the amount of a closed account: the source's zero-balance requirement (682-684) is not part of
the adopted wording and is not used by the proof that consumes this file. This is a raw successful-instruction projection,
not a new axiom. -/
noncomputable section
namespace AspisX2
open AspisRefine.Pool.VaultCons AspisRefine.Payment
attribute [local instance] Classical.propDecidable

/-- Frozen legacy token account image whose `is_native` tag is zero (non-native). -/
def FrozenNonNative50 (token : solana_pubkey.Pubkey) (a : account_write.AccountCopyV1) : Prop :=
  a.copied_owner = token ∧ a.copied_data.deref.val.length = 165 ∧
  (a.copied_data.deref.val.drop 108).head? = some (2#u8) ∧
  (a.copied_data.deref.val.drop 109).take 4 = List.replicate 4 (0#u8)

/-- CONTRACT HYPOTHESIS, row H. -/
def _root_.AspisContracts.SPL_LEGACY_EXEC21.frozenOnlyThawClose50
    (exec : solana_instruction.Instruction → PhysicalAccountState → Option PhysicalAccountState)
    (token : solana_pubkey.Pubkey) : Prop :=
  ∀ (r : Receipt1) (before after : PhysicalAccountState) (k : solana_pubkey.Pubkey),
    r.1.program_id = token → exec r.1 before = some after → FrozenNonNative50 token (before k) →
    (r.1.data.slice.val.head? = some 11#u8 ∧ metaKey1 r.1 0 = some k) ∨
    (r.1.data.slice.val.head? = some 9#u8 ∧ metaKey1 r.1 0 = some k ∧
      (after k).copied_data.deref.val = []) ∨
    ((after k).copied_owner = (before k).copied_owner ∧ (after k).copied_data = (before k).copied_data)
end AspisX2
end
#print AspisContracts.SPL_LEGACY_EXEC21.frozenOnlyThawClose50
#print axioms AspisContracts.SPL_LEGACY_EXEC21.frozenOnlyThawClose50
