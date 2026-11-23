# Round 49 -- rows F and G against the pinned SPL Token source; the not-frozen assumption removed from the six Pool kinds

23 November 2026. Status: target not yet established.

[Receipts](BORROW-FIX-ROUND49-20261118-evidence/COMPILES.json), [ordered search path](BORROW-FIX-ROUND49-20261118-evidence/LEAN-PATH.txt), [premises](BORROW-FIX-ROUND49-20261118-evidence/PREMISES.md), [axioms](BORROW-FIX-ROUND49-20261118-evidence/AXIOMS.md).

## Result

(1) Done, with a correction. `frozenRefuses48` states a close clause that the pinned processor does not contain: `CloseAccount`
(lines 671 to 709) has no frozen check. The corrected contract `frozenRefuses49` (transfer and burn only) is a new file.
(2) Done. `freezeThawState49` is row G (item 25) in the projection form.
(3) Done for the six Pool kinds and the sequence theorem over them: `sequence_solvency49`, with no not-frozen assumption in any
kind. NOT done for third-party Token calls: the `token` class of the sequence theorem still carries `AmountDomain6` and so the
state clause. Rows F (corrected), G and `amountEffect3` do not determine a frozen account's amount across an instruction that is
neither a freeze or thaw nor a transfer or burn at it (`frozen_gap_unrelated49`), so the clause cannot be dropped there with
these three rows. Twelve modules, each compiled in its final form; earlier attempts that stopped on elaboration errors are not
receipts. `origin/future-version` merged (owner decisions through item 25). No old file is edited.

## (1) The pinned SPL source against the contract

Source: solana-program/token, commit 3d53b934b90d5b5d5716553fbcbf63aa20a07c70, `program/src/processor.rs` (1347 lines, sha256
400cdf9d6d5d18cb3cade83abda7ad4ffb3894ede5e29c189cf8fa2dfa5160a1, the hash recorded in VAULT-CONS-ROUND3-SOURCES.json); wire
tags from spl-token-interface 2.0.0 (crate sha256 8c564ac05a7c8d8b12e988a37d82695b5ba4db376d07ea98bc4882c81f96c7f3),
`instruction.rs` lines 525-526: FreezeAccount 10, ThawAccount 11. Dispatch (processor.rs): Transfer 897 and TransferChecked 936
call `process_transfer`; Burn 920 and BurnChecked 948 call `process_burn`; CloseAccount 924; Freeze 928 and Thaw 932 call
`process_toggle_freeze_account`.

Transfer and TransferChecked, `process_transfer`, lines 227-251 (the frozen check is lines 249-251):

```
 227      pub fn process_transfer(
 228          program_id: &Pubkey,
 229          accounts: &[AccountInfo],
 230          amount: u64,
 231          expected_decimals: Option<u8>,
 232      ) -> ProgramResult {
 233          let account_info_iter = &mut accounts.iter();
 234  
 235          let source_account_info = next_account_info(account_info_iter)?;
 236  
 237          let expected_mint_info = if let Some(expected_decimals) = expected_decimals {
 238              Some((next_account_info(account_info_iter)?, expected_decimals))
 239          } else {
 240              None
 241          };
 242  
 243          let destination_account_info = next_account_info(account_info_iter)?;
 244          let authority_info = next_account_info(account_info_iter)?;
 245  
 246          let mut source_account = Account::unpack(&source_account_info.data.borrow())?;
 247          let mut destination_account = Account::unpack(&destination_account_info.data.borrow())?;
 248  
 249          if source_account.is_frozen() || destination_account.is_frozen() {
 250              return Err(TokenError::AccountFrozen.into());
 251          }
```

Burn and BurnChecked, `process_burn`, lines 586-603 (the frozen check is lines 601-603):

```
 586      pub fn process_burn(
 587          program_id: &Pubkey,
 588          accounts: &[AccountInfo],
 589          amount: u64,
 590          expected_decimals: Option<u8>,
 591      ) -> ProgramResult {
 592          let account_info_iter = &mut accounts.iter();
 593  
 594          let source_account_info = next_account_info(account_info_iter)?;
 595          let mint_info = next_account_info(account_info_iter)?;
 596          let authority_info = next_account_info(account_info_iter)?;
 597  
 598          let mut source_account = Account::unpack(&source_account_info.data.borrow())?;
 599          let mut mint = Mint::unpack(&mint_info.data.borrow())?;
 600  
 601          if source_account.is_frozen() {
 602              return Err(TokenError::AccountFrozen.into());
 603          }
```

CloseAccount, `process_close_account`, lines 671-709 in full. The function contains no frozen check:

```
 671      pub fn process_close_account(program_id: &Pubkey, accounts: &[AccountInfo]) -> ProgramResult {
 672          let account_info_iter = &mut accounts.iter();
 673          let source_account_info = next_account_info(account_info_iter)?;
 674          let destination_account_info = next_account_info(account_info_iter)?;
 675          let authority_info = next_account_info(account_info_iter)?;
 676  
 677          if Self::cmp_pubkeys(source_account_info.key, destination_account_info.key) {
 678              return Err(ProgramError::InvalidAccountData);
 679          }
 680  
 681          let source_account = Account::unpack(&source_account_info.data.borrow())?;
 682          if !source_account.is_native() && source_account.amount != 0 {
 683              return Err(TokenError::NonNativeHasBalance.into());
 684          }
 685  
 686          let authority = source_account
 687              .close_authority
 688              .unwrap_or(source_account.owner);
 689          if !source_account.is_owned_by_system_program_or_incinerator() {
 690              Self::validate_owner(
 691                  program_id,
 692                  &authority,
 693                  authority_info,
 694                  account_info_iter.as_slice(),
 695              )?;
 696          } else if !solana_sdk_ids::incinerator::check_id(destination_account_info.key) {
 697              return Err(ProgramError::InvalidAccountData);
 698          }
 699  
 700          let destination_starting_lamports = destination_account_info.lamports();
 701          **destination_account_info.lamports.borrow_mut() = destination_starting_lamports
 702              .checked_add(source_account_info.lamports())
 703              .ok_or(TokenError::Overflow)?;
 704  
 705          **source_account_info.lamports.borrow_mut() = 0;
 706          delete_account(source_account_info)?;
 707  
 708          Ok(())
 709      }
```

Freeze and Thaw, `process_toggle_freeze_account`, lines 713-753 in full:

```
 713      pub fn process_toggle_freeze_account(
 714          program_id: &Pubkey,
 715          accounts: &[AccountInfo],
 716          freeze: bool,
 717      ) -> ProgramResult {
 718          let account_info_iter = &mut accounts.iter();
 719          let source_account_info = next_account_info(account_info_iter)?;
 720          let mint_info = next_account_info(account_info_iter)?;
 721          let authority_info = next_account_info(account_info_iter)?;
 722  
 723          let mut source_account = Account::unpack(&source_account_info.data.borrow())?;
 724          if freeze && source_account.is_frozen() || !freeze && !source_account.is_frozen() {
 725              return Err(TokenError::InvalidState.into());
 726          }
 727          if source_account.is_native() {
 728              return Err(TokenError::NativeNotSupported.into());
 729          }
 730          if !Self::cmp_pubkeys(mint_info.key, &source_account.mint) {
 731              return Err(TokenError::MintMismatch.into());
 732          }
 733  
 734          let mint = Mint::unpack(&mint_info.data.borrow_mut())?;
 735          match mint.freeze_authority {
 736              COption::Some(authority) => Self::validate_owner(
 737                  program_id,
 738                  &authority,
 739                  authority_info,
 740                  account_info_iter.as_slice(),
 741              ),
 742              COption::None => Err(TokenError::MintCannotFreeze.into()),
 743          }?;
 744  
 745          source_account.state = if freeze {
 746              AccountState::Frozen
 747          } else {
 748              AccountState::Initialized
 749          };
 750  
 751          Account::pack(source_account, &mut source_account_info.data.borrow_mut())?;
 752  
 753          Ok(())
```

Comparison. `frozenRefuses48` (round 48) has three clauses. Its transfer clause (source and destination not frozen) says exactly
lines 249-251. Its burn clause (source not frozen) says exactly lines 601-603. Its close clause (source not frozen at a decoded
close) says MORE than lines 671-709: a successful CloseAccount of a frozen, non-native account with amount zero satisfies every
check in those lines. The adopted wording of item 21 contains the same over-statement ("transfer, burn or close"). `frozenRefuses49`
(contracts/SPL_LEGACY_EXEC21_frozenRefuses49.lean) states the transfer and burn clauses only and says no more than those lines.
Nothing proved in this lane used the close clause: the Pool's Token instructions are all TransferChecked (round 47). Item 21
as worded should be restated by the owner as "transfer or burn"; the projection used here does not wait for that.

Row G, `freezeThawState49` (contracts/SPL_LEGACY_EXEC21_freezeThawState49.lean): for a successful instruction of the Token
program whose first data byte is 10 or 11 and whose first account meta is `s`, the account `s` after the instruction has the same
owner, the same lamports and the same data except the state byte (offset 108), which is 2 after a freeze and 1 after a thaw.
This says no more than lines 713-753: the function reads account 0, sets `state` (lines 745-749), packs the account back
(line 751) and writes nothing else. The contract says nothing about any other account; item 25 speaks of "a token account".

## (2) and (3) What was proved

AspisFrozenVault49.lean.

* `nonNative_of_touch49`: with `frozenRefuses49`, a successful Token instruction decoding to a transfer or burn that has the
  vault as source or destination, `Live11` and the legacy shape give `NonNative3` at the vault.
* `no_debit_frozen49`: at a frozen vault no successful decoded transfer or burn debits it.
* `instructionOp3_toggle49`, `toggle_effect49`: with row G, a successful freeze or thaw whose first account is the vault, on a
  165-byte image, decodes as `unchanged` and satisfies `RawEffect3 .unchanged` at the vault whatever the state byte before.
* `thaw_amount49`, `thaw_gap48_excluded49`: for a Thaw (data `[11]`), the amount observation is unchanged; the exec of
  `frozen_amount_gap48` (vault image empty after Thaw) does not satisfy row G. The Thaw phenomenon of round 48 is closed by row G.
* `frozen_gap_unrelated49`: there are `exec`, `b`, `a` satisfying `frozenRefuses49`, `freezeThawState49` and `amountEffect3`
  with `exec ix b = some a` at a frozen vault and the vault image empty afterwards, for `ix` with data `[24]` (an instruction that
  neither freezes, thaws, transfers nor burns). The three rows leave a frozen account's amount unconstrained across such an
  instruction. This is the remaining use of the assumption (below).

The six kinds. For each kind the old antecedent contains `NonNative3 token V` as one conjunct and no lemma of the round 10 to 40
chain uses it except the `tokenEffects` clause. The weak antecedent replaces that conjunct by `NonNativeShape48 token V` and
`Live11 V`. The congruence lemma `full_of_weak_k` shows weak antecedent, row F and the raw validity of the root (`Raw6`) give the old
antecedent; the lemmas it needs from the old chain take the antecedent as a hypothesis, so each is a copy of the old lemma with the
hypothesis type replaced and the statement and proof otherwise unchanged (none of those proofs mentions the state conjunct).

| Kind | Weak antecedent | Congruence | Vault |
|---|---|---|---|
| ExistingSamePage deposit | `Antecedent16w` (AspisWeakDeposit49.lean:29) | `full_of_weak16` (:74) | (a 6) |
| FreshGenesis, program-owned page | `Antecedent29w` (AspisWeak29_49.lean:28) | `full_of_weak29` (:137) | (a 6) |
| FreshRollover, program-owned page | `Antecedent34w` (AspisWeak34_49.lean:29) | `full_of_weak34` (:138) | (a 7) |
| FreshGenesis, System-created page | `Antecedent40w` (AspisWeak40G_49.lean:34) | `full_of_weak40` (:273) | (a 6) |
| FreshRollover, System-created page | `Antecedent40w` (AspisWeak40R_49.lean:36) | `full_of_weak40` (:275) | (a 7) |
| Withdrawal | `WithdrawAntecedent18w` (AspisWeak24_49.lean:32) | `full_of_weak24` (:126) | (a 12) |

All use `Antecedent26w` (AspisWeakFresh49.lean:20) except the first and last. `weak_of_full16` and `weak_of_full26` prove that the
old antecedent implies the weak one (a genuine weakening: state byte 1 is live and the shape conjuncts are projections of
`NonNative3`); for the other antecedents the same conjunct replacement is the definition and the implication was not compiled
separately. The two System-created kinds use `exec_of_body26_49` (AspisWeakSysTree49.lean:16) to read the Token call's success
equation out of the right fold of System calls.

Before and after, statement level. Before: `Tx41` and `TxClass47.kind` took the old antecedents, so the vault was assumed
unfrozen at the transaction's start. After: `Tx49` (AspisTx49.lean:33) takes the weak antecedents, and `TxClass49.kind` (:160) takes
a `Tx49` together with `frozenRefuses49 exec token` and the trace, rules and `tag12Packs47` fields that `TxClass47.kind` already
had. `Tx49.toTx41` (:115) is the congruence on the whole sum, `toClass47` (:206) maps `TxClass49` into `TxClass47`, and
`sequence_solvency49` (:226) has the statement of `sequence_solvency47` with `TxClass49`. Quantifiers, carriers and the
conclusion `SolvencyConclusion4` are unchanged; the premise changed is exactly the state byte of the vault at a Pool kind. The
added premise `frozenRefuses49` is satisfiable together with the rest (the corrected projection is weaker than the adopted item 21
wording, and the witnesses of rounds 42 to 47 involve no frozen account). A committed Pool kind with a frozen vault is
excluded because its Token call is a TransferChecked touching the vault; an attempted one is a failed transaction and belongs
to the `failed` class.

## Where the not-frozen assumption remains, and why

The `token` constructor of `TxClass49` (third-party Token transactions, class (d)) is unchanged from `TxClass47`, including
`domain : AmountDomain6 token key r.1` (AspisVaultTraceComplete6.lean:183-187: `NonNative3 token (b key)` at every Token call
node) and the premises `spl : amountEffect3` and `rules : RawRules16`, whose domains are `NonNative3` (AspisVaultAmountEffect3,
AspisVaultNonPoolAccounting16.lean:69). With rows F, G and `amountEffect3` a successful Token instruction at a frozen vault that is
neither a freeze or thaw of it nor a transfer or burn at it has no determined effect on the vault (`frozen_gap_unrelated49`), and
`rawAuthority16` and `rawCustody16` are likewise silent for a frozen vault. So a history in which the vault is frozen and a third
party then uses the Token program on other accounts is outside the sequence theorem. The statement of the sequence theorem
therefore still holds only for histories in which every third-party Token call finds the vault unfrozen. The freeze authority is
availability trust (OWNER-DECISIONS 17 November item 1); this is a coverage statement, not an availability claim.

What would close it: one more standard-behaviour row, candidate H, "The Token program changes a frozen token account only by
thawing it or closing it". Source check against the pinned processor: every instruction that writes an account refuses a frozen
one before writing, Transfer 249, Approve 364, Revoke 403, SetAuthority 436, MintTo 533, Burn 601, the initialisers reject an
initialised account, and the exceptions are Thaw 713-753 and CloseAccount 671-709. It is not adopted and nothing here uses it. With H
(or the widening of `amountEffect3`, `rawAuthority16` and `rawCustody16` to live accounts), the `token` class domain could use
`Live11` in place of `NonNative3`; the tree lemma of round 44 would need the same widening. That is the next deliverable if the
owner adopts it.

## Hypotheses

See [premises](BORROW-FIX-ROUND49-20261118-evidence/PREMISES.md). New: `frozenRefuses49` (ROW-F, corrected; weaker than item 21),
`freezeThawState49` (ROW-G, item 25), the weak antecedent conjuncts `NonNativeShape48` and `Live11` at the vault (DOMAIN).
Retained unchanged: the adopted rows of rounds 41 to 47 (rows E, S, systemMetas33, poolSystemTokenDistinct, the trace relation,
`tag12Packs47`, `poolAmount12` and `execLink46` behind it). Removed from the six kinds: the premise that the vault is not frozen.

## Validation

Twelve modules compiled once each in their final form on the build host (X21, pin 25693841f3e; eight GiB cgroup, no swap, peak
RSS about 4.9 GB per module, at most eleven seconds). Nothing reused as a substitute for a compile; the unchanged round 10 to 47
objects were reused as imports. No raised limits, no `sorry`, no `native_decide`.

Status: target not yet established.
