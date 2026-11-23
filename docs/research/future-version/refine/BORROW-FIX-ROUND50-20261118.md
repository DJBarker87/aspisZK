# Round 50 -- row H against the pinned SPL Token source; the not-frozen assumption removed from the third-party Token class

23 November 2026. Status: target not yet established.

[Receipts](BORROW-FIX-ROUND50-20261118-evidence/COMPILES.json), [ordered search path](BORROW-FIX-ROUND50-20261118-evidence/LEAN-PATH.txt), [premises](BORROW-FIX-ROUND50-20261118-evidence/PREMISES.md), [axioms](BORROW-FIX-ROUND50-20261118-evidence/AXIOMS.md).

## Result

(1) Done. `frozenOnlyThawClose50` (contracts/SPL_LEGACY_EXEC21_frozenOnlyThawClose50.lean) is row H (OWNER-DECISIONS item 27) in the
projection form of the adopted SPL rows. It is stated for a frozen, NON-NATIVE image and compares owner and data, not lamports; both
differences from the bare wording follow the source (below).
(2) Done. `sequence_solvency50` (AspisTxClass50.lean) has the conclusion of `sequence_solvency49` (`SolvencyConclusion4`) over
`TxClass50`, whose third-party `token` class no longer demands that the vault's state byte be 1 at a Token call. No hypothesis of
`sequence_solvency50`, in any of the four classes, mentions the vault's state byte other than `Live11` (1 or 2).
(3) Not reached: the parametrised lane tower toward the deposit, failed transaction, withdrawal tuple. No witness was built for
`TxClass50` (see "What is not claimed").

Four modules, each compiled once in its final form (earlier attempts that stopped on elaboration errors are not receipts). No old
file is edited. `origin/future-version` merged (owner decisions through item 27).

## (1) The pinned source against row H

Source: solana-program/token, commit 3d53b934b90d5b5d5716553fbcbf63aa20a07c70, `program/src/processor.rs` (1347 lines, sha256
400cdf9d6d5d18cb3cade83abda7ad4ffb3894ede5e29c189cf8fa2dfa5160a1, verified against the hash recorded in
VAULT-CONS-ROUND3-SOURCES.json). Dispatch `Processor::process`, lines 855-1002. Entry points and what each does to a frozen account
image (165 bytes, state byte 2):

| Entry point (lines) | Frozen account |
|---|---|
| Transfer, TransferChecked, `process_transfer` (227-341) | source or destination frozen: `AccountFrozen`, 249-251 |
| Approve, ApproveChecked, `process_approve` (344-391) | source frozen: `AccountFrozen`, 364-366 |
| Revoke, `process_revoke` (395-419) | source frozen: `AccountFrozen`, 403-405 |
| SetAuthority, `process_set_authority` (423-517) | 165-byte branch, account frozen: `AccountFrozen`, 436-438 |
| MintTo, MintToChecked, `process_mint_to` (521-582) | destination frozen: `AccountFrozen`, 533-535 |
| Burn, BurnChecked, `process_burn` (586-667) | source frozen: `AccountFrozen`, 601-603 |
| FreezeAccount, ThawAccount, `process_toggle_freeze_account` (713-753) | freeze of a frozen account: `InvalidState` (724-726); thaw sets the state byte and packs (745-751): the THAW alternative |
| CloseAccount, `process_close_account` (671-709) | no frozen check; lamports to the destination (700-703), source lamports zero (705), `delete_account` (706; 1040-1045: assign the system program, resize to zero): the CLOSE alternative |
| InitializeAccount, 2, 3, `_process_initialize_account` (83-142) | `AlreadyInUse` for an initialized account (105-107) |
| InitializeMint, 2 (27-80), InitializeMultisig, 2 (172-224) | `unpack_unchecked` of a mint (82 bytes) or multisig (355 bytes) image; a 165-byte account has the wrong length |
| SyncNative, `process_sync_native` (757-785) | NO frozen check; writes only when `is_native` is set (772-781), else `NonNativeNotSupported` |
| GetAccountDataSize, InitializeImmutableOwner, AmountToUiAmount, UiAmountToAmount (789-852) | write no account |

The lines that matter, quoted:

```
  249          if source_account.is_frozen() || destination_account.is_frozen() {
  250              return Err(TokenError::AccountFrozen.into());
  251          }
  364          if source_account.is_frozen() {
  365              return Err(TokenError::AccountFrozen.into());
  366          }
  403          if source_account.is_frozen() {
  404              return Err(TokenError::AccountFrozen.into());
  405          }
  436              if account.is_frozen() {
  437                  return Err(TokenError::AccountFrozen.into());
  438              }
  533          if destination_account.is_frozen() {
  534              return Err(TokenError::AccountFrozen.into());
  535          }
  601          if source_account.is_frozen() {
  602              return Err(TokenError::AccountFrozen.into());
  603          }
  724          if freeze && source_account.is_frozen() || !freeze && !source_account.is_frozen() {
  725              return Err(TokenError::InvalidState.into());
  726          }
  727          if source_account.is_native() {
  728              return Err(TokenError::NativeNotSupported.into());
  729          }
  745          source_account.state = if freeze {
  746              AccountState::Frozen
  747          } else {
  748              AccountState::Initialized
  749          };
  750  
  751          Account::pack(source_account, &mut source_account_info.data.borrow_mut())?;
  772          if native_account.is_native.is_some() {
  773              let new_amount = native_account_info
  774                  .lamports()
  775                  .checked_sub(rent_exempt_reserve)
  776                  .ok_or(TokenError::Overflow)?;
  777              native_account.is_native = COption::Some(rent_exempt_reserve);
  778              native_account.amount = new_amount;
  779          } else {
  780              return Err(TokenError::NonNativeNotSupported.into());
  781          }
  700          let destination_starting_lamports = destination_account_info.lamports();
  701          **destination_account_info.lamports.borrow_mut() = destination_starting_lamports
  702              .checked_add(source_account_info.lamports())
  703              .ok_or(TokenError::Overflow)?;
  704  
  705          **source_account_info.lamports.borrow_mut() = 0;
  706          delete_account(source_account_info)?;
 1040  /// Helper function to totally delete an account on-chain
 1041  #[cfg(target_os = "solana")]
 1042  fn delete_account(account_info: &AccountInfo) -> Result<(), ProgramError> {
 1043      account_info.assign(&system_program::id());
 1044      account_info.resize(0)
 1045  }
```

Comparison with the adopted wording ("The Token program changes a frozen token account only by thawing it or closing it."):

* Frozen-only branches: every write path other than thaw and close refuses a frozen account or fails on the image shape. The
  bare wording is therefore right for a non-native account.
* SyncNative has no frozen check and writes a NATIVE account's amount. An account with `is_native` set cannot be frozen through
  the Token program (line 727-729 refuses to freeze it), so the case does not arise by that route, but the contract is stated for
  an image whose `is_native` tag bytes (109 to 112) are zero (`FrozenNonNative50`), which is what the source supports. The
  vault is non-native.
* A close credits the destination account's lamports (700-703). A frozen account that is the destination of someone else's close
  changes in lamports only. The contract compares owner and data, not lamports.
* Alternative (ii) states the effect of the close on the closed account: data empty after (the source's `delete_account`). The
  source's zero-balance requirement (682-684) is NOT part of the contract and nothing proved uses it.

Statement (contracts/SPL_LEGACY_EXEC21_frozenOnlyThawClose50.lean): for a successful Token instruction and an image of `k` before
that is frozen and non-native, one of: (i) first data byte 11 and first account meta `k` (thaw; the content of a thaw is row G);
(ii) first data byte 9, first account meta `k`, and `k`'s data after is empty (close); (iii) `k`'s owner and data are unchanged.
Raw successful-instruction projection, not a new axiom.

## (2) What was proved

AspisFrozenCall50.lean.

* `frozen_amount50`: with rows G and H, a successful Token instruction, a frozen non-native vault image before and a vault image
  of width 165 after, the vault's amount observation is unchanged. Alternative (i): `toggle_effect49`. Alternative (ii): the
  data is empty, contradicting the width. Alternative (iii): the data is the same.

AspisTokenEffects50.lean.

* `TokenEffects50`: `TokenEffects4` with the conjunct `NonNative3 token (b key)` removed and the decoded raw effect made one of two
  alternatives: the decoded raw effect as before, or (frozen vault before, no Pool ancestor, amount observation unchanged).
  Round 7's accounting proof only destructures the `NonNative3` conjunct (AspisVaultPhysicalProof7.lean:75) and never uses it.
* `tokenEffects50_of4`, `physical50_of`: every `PhysicalTransaction` is a `PhysicalTransactionC50`, so the kind, failed and foreign
  classes keep their proofs.
* `contrib_nopool50`: with no Pool instruction among the ancestors the deposit and debit contributions of a Token receipt are zero.
* `tree_accounting50`, `roots_accounting50`, `transaction_accounting50`, `sequence_accounting50`, `layer2_sequence50`: the Layer 2
  arithmetic with the INEQUALITY `ledger(pre) + deposits <= ledger(post) + debits` in place of round 7's equation with credits.
  The change is forced: a successful instruction decoding as a MintTo of a positive amount to the frozen vault leaves the vault's
  data unchanged under rows F, G and H (row F covers transfer and burn only; the source's MintTo check, 533-535, is not an
  adopted row), so the receipt's decoded credit has no counterpart in the data and the equation would be false. The conclusion
  `SolvencyConclusion4` is `aBase + deposits <= aEnd + debits`, which the inequality gives; credits were never part of it.

AspisTxClass50.lean.

* `tree50`: `tree44` with `AmountDomain50` (`NonNativeShape48` at a successful Token call: owner, width, `is_native` tag; no
  state byte), `TokenEffects50`, and rows F, G, H. At a successful Token call the vault is frozen or not. Not frozen: the live
  state byte is 1 (`state_one_of_not_frozen48`), so `NonNative3` holds and the adopted `amountEffect3` and `rawAuthority16` apply
  as before. Frozen: `rawCustody16` leaves its packed alternative (the PDA signs nowhere, because no Pool instruction is an
  ancestor), which gives the width after; `frozen_amount50` gives the amount; `no_debit_frozen49` (row F) gives the zero debit
  that `Scope4` asks for.
* `committed_assembly50`, `class_facts50`, `physical_seq50`, `sequence_solvency50`: the assembly of `class_facts44` and
  `class_facts47` for `TxClass50`; the kind, failed and foreign classes go through the old proofs and `physical50_of`.

Before and after. Before: the `token` constructor of `TxClass49` took `domain : AmountDomain6`, i.e. `NonNative3 token (b key)` at
every successful Token call. After: the `token` constructor of `TxClass50` takes `AmountDomain50` (no state byte) and the rows
`frozenRefuses49`, `freezeThawState49`, `frozenOnlyThawClose50`. The conclusion, the carriers and the quantifiers of
`sequence_solvency` are unchanged. A history in which the vault is frozen, a third party then uses the Token program, and the
vault is later thawed is inside the theorem; a thaw is a Token instruction with first data byte 11, covered by alternative (i).

## Where the not-frozen assumption remains

In the hypotheses of `sequence_solvency50`: nowhere. `NonNative3` still occurs inside the adopted definitions `amountEffect3` and
`rawAuthority16` as the antecedent of those rows; `tree50` supplies it only after proving the vault is not frozen
(`state_one_of_not_frozen48`), so it is a case, not a premise. `Live11` admits state byte 1 or 2.
`frozen_gap_unrelated49` (rows F, G and `amountEffect3` leave a frozen account's amount open at an unrelated instruction) is
closed by row H together with the custody row's packed alternative.

## What is not claimed

* No witness for `TxClass50`. The `token` class premises are satisfied vacuously by an `exec` that returns `none` for every instruction
  (rows F, G, H and `amountEffect3` quantify over successful instructions only), which proves nothing about a real
  frozen-vault history. No real-shaped joint satisfier of rows F, G, H, `amountEffect3`, `RawRules16` and `AmountDomain50` at a
  frozen vault was built; the round 45 and 49 witnesses involve no frozen account. A sequence that contains a frozen vault with a
  third-party Token call is therefore covered by the theorem statement and not yet by an inhabitant.
* `AmountDomain50` is a premise, not derived. Owner and custody bytes follow from `Inv44`; the width and the `is_native` tag at
  each call could be derived from the initial image's shape (`Initial11`) and the packed effect; that derivation was not done.
* Row H is used with `frozen_amount50` only through the Token call's own pre and post images. Nothing about lamports of the vault is
  claimed.
* Refinement of the source and the deployed Token program to rows F, G, H and `amountEffect3`, and the identification `execLink46`
  of the execution model with the runtime's invocation semantics, are as in earlier rounds.
* Deliverable (3), the threaded deposit, failed transaction and withdrawal tuple, was not started.

## Hypotheses

See [premises](BORROW-FIX-ROUND50-20261118-evidence/PREMISES.md). New in `TxClass50.token`: ROW-F `frozenRefuses49`, ROW-G
`freezeThawState49`, ROW-H `frozenOnlyThawClose50`, DOMAIN `AmountDomain50`. Removed: `AmountDomain6`. Retained unchanged: the
adopted rows of rounds 41 to 47, `amountEffect3`, `RawRules16`, `Canonical11`, `Initial11`, the complete trace, the error-abort row.

## Validation

Four modules compiled once each in their final form on the build host (X21, pin 25693841f3e; eight GiB cgroup, no swap, peak RSS
about 4.9 GB per module, at most five seconds). Nothing reused as a substitute for a compile; the unchanged round 10 to 49
objects were reused as imports. No raised limits, no `sorry`, no `native_decide`.

Status: target not yet established.
