# Round 48 -- row F as a contract; where the not-frozen assumption remains; the two-leaf lane tower not started

23 November 2026. Status: target not yet established.

[Receipts](BORROW-FIX-ROUND48-20261118-evidence/COMPILES.json), [ordered search path](BORROW-FIX-ROUND48-20261118-evidence/LEAN-PATH.txt), [premises](BORROW-FIX-ROUND48-20261118-evidence/PREMISES.md), [axioms](BORROW-FIX-ROUND48-20261118-evidence/AXIOMS.md).

## Result

(1) partly. Row F is written as a Lean contract and compiled. The not-frozen assumption is NOT removed: it remains in
`NonNative3`, which `TokenEffects4` demands at the vault before every successful Token call, hence in every kind antecedent
and in the sequence theorem. Two things are compiled about it: row F removes the state-byte part of the assumption at a Token
call that decodes as a transfer, burn or close at the vault, and row F together with the adopted `amountEffect3` does NOT
determine the amount of a frozen vault after a successful instruction that decodes as `unchanged`. No `sequence_solvency48` is
stated: nothing was removed, so it would equal `sequence_solvency47`. (2) not started. (3) not started. Two modules, each
compiled once in its final form (an earlier attempt of the second stopped on elaboration errors and is not a receipt).
`origin/future-version` merged (owner decisions through item 23). No old file is edited.

## (1a) Row F

`AspisContracts.SPL_LEGACY_EXEC21.frozenRefuses48 exec token` (contracts/SPL_LEGACY_EXEC21_frozenRefuses48.lean). Doc comment quotes
item 21: "The Token program refuses any transfer, burn or close that involves a frozen token account." Statement: for a receipt `r`
with program `token`, `exec r.1 before = some after`, and `instructionOp3 r` equal to `transfer s d n`, `burn s n` or `close s`,
the account `before s` (and `before d` for a transfer) is not `FrozenAccount48 token`: Token-owned, 165 bytes, state byte 2.
Faithfulness note for the lead: the row speaks of the decoded source and destination only (positions 0 and 1, or 0 and 2 for
tag 12). The close clause was not checked against `processor.rs` lines 671 to 709 of the cited commit in this round; the cited
text should be read once to confirm that CloseAccount refuses a frozen source.

## (1b) What row F gives

AspisFrozenVault48.lean.

* `nonNative3_iff48`: `NonNative3 token a` is `NonNativeShape48 token a` (owner, length 165, native bytes) and state byte 1.
* `nonNative_of_touch48`: with row F, a successful Token instruction decoding to a transfer, burn or close that has the vault as
  source or destination, `Live11 (b key)` and `NonNativeShape48 token (b key)`, the vault satisfies `NonNative3`.
* `no_debit_frozen48`: at a frozen vault, no decoded operation of a successful Token instruction has a debit from it
  (`(movement3 key op).2 = 0`).
* `tokenEffects4_nonNative48`, `tokenEffects4_excludes_frozen48`: by the definition of `TokenEffects4`, a successful Token call at a
  frozen vault is not allowed in an execution satisfying it; so no transaction containing such a call is a
  `PhysicalTransaction4`, whatever the SPL program does with it. This is where the assumption lives.
* `frozen_amount_gap48`: for every instruction `ix` of the Token program with data `[11]` (Thaw), there is an `exec` that
  satisfies `frozenRefuses48` and the adopted `amountEffect3` and executes `ix` on a frozen vault, producing a state in which the
  vault image is empty (`vaultAmount1` goes from `some 0` to `none`). `amountEffect3` has domain `NonNative3` (state byte 1) and
  row F speaks of transfer, burn and close only, so neither constrains the frozen vault's amount after other operations
  (Thaw, MintTo, the instructions in which the account is not an endpoint).

## Where the assumption is still needed, and why row F does not cover it

1. Third-party Token calls (class `token` of `TxClass47`; `AmountDomain6`; `AmountFold6`): at a frozen vault the amount after a
   successful instruction that is not a refused transfer, burn or close is unconstrained by the adopted rows
   (`frozen_amount_gap48`). Dropping the clause needs one more fact about frozen accounts, for example the widening of
   `amountEffect3` to inputs with state byte 2 (a frozen account's amount is unchanged by every successful instruction).
   That is not row F as adopted; it is a candidate for the owner and is not used here.
2. The six Pool kinds: row F does cover them mathematically, since every Token instruction of a kind is a TransferChecked
   (round 47) with the vault as destination or source, so a frozen vault admits no committed kind transaction
   (`nonNative_of_touch48`). The obstruction is organisational. `NonNative3` is a conjunct of each kind's Layer 1 antecedent
   (`Antecedent16`, `Antecedent26`, `Antecedent29`, `Antecedent34`, `Antecedent40` (two), `WithdrawAntecedent18`) and the
   Layer 1 results that give the decoded transfer (`shared16` and its analogues) take the whole antecedent. Using row F
   inside the class needs those results from the antecedent without the state byte clause, i.e. a re-proof of the receipts,
   frame and endpoint components of six Layer 1 chains, or six copies of the antecedents without that conjunct together with
   the components `source_sites16`, `frames16`, `endpoints16` and their analogues. Not done in this round.
3. Everything downstream (`PhysicalTransaction4`, `layer2_proved7`) is stated with `TokenEffects4`, which carries `NonNative3`;
   a frozen vault with a refused Token call is outside it by definition.

## (2) The lane tower at next leaf index 2

Not started. The theorems that fix the first-append state are listed in AspisSharedLaneConflict46.lean (`oldIndex :
old.tree.next_leaf_index = 1#u64` in `closed_groups25`, `continuation_values_final22c`, the round 19 to 25 loaders and witnesses:
AspisWithdrawLoad19/22, AspisWithdrawRelativeLoad19, AspisWithdrawRelativePrepare21/Prefix22/Witness22, AspisWithdrawContinuationGoals22,
AspisWithdrawCoherentValues22/Witness22/25, AspisWithdrawJointWitness24/25, AspisV2Load37/Prefix37/Witness37 and the two transaction
withdrawals of round 42). The hash targets for index 2 are generated Poseidon2 certificate content, not a re-statement of a
generic lemma, so this is certificate work for the dedicated build host, not a local focused job. No vault amount has been
evaluated and no deposit, failed transaction, withdrawal tuple built.

## (3) Not started.

Status: target not yet established.
