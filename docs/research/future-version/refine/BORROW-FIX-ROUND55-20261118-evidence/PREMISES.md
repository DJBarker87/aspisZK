# Round 55 premises

Classes: ADOPTED (an owner-adopted row or contract, unchanged), DOMAIN (a fact about the account set, keys or amounts of the executions), SDK-OBS (a primitive SDK or runtime observation, as in rounds 23, 53, 54),
JOIN (an identification between the deposit's and the withdrawal's accounts), INITIAL (initial state of the vault), FEE (a fact about the fee payer in the deposit's post world).

## `history55` (AspisHistoryTop55.lean:77)

Retained unchanged from `history54`: `fixed`, `adoptedBytes` (PubkeyBytesTotality14), `programsDifferent`, `uniqueD`, `tokenKeyD`, `nonzeroKeys`, `separation`, `nonzeroBindings`, `chunks`, `candidateC`, `thenRow`,
`verifierPool`, `verifierToken`, `uniqueW`, `systemKey`, `tokenKeyW`, `guards`, `handles`, `hdelay`, `systemId`, `systemTokenRow`, `systemDifferent`: classes as in PREMISES.md of round 54.
`k0 k1 k2 k3 k6 k7` (JOIN: the keys of the six shared accounts are equal), `cross` (JOIN/DOMAIN: no other key equality between a deposit and a withdrawal account), `bg15` (DOMAIN): unchanged.
Inside the conclusion: the nonzero-key list and `hints.next_page = 0` (DOMAIN), `PoolBorrowCarried` for both cell tables and `poolAccountInfoClone` (ADOPTED), `Obs14` and `Obs53` (SDK-OBS; `Obs53` now reads the withdrawal's own table),
`Initial11 token (raw_d 3).key (raw_w 14).key (vault record before the deposit)` (INITIAL).

Removed from `history54`: `l0 l1 l2 l3 l6 l7` (the lamport table of the two executions agrees at the six shared accounts), `fpD`, `fpW` (the fee payer is outside both account sets), `payer`, `le` (as facts about the background `rest0`).

New in this round:
* `lamportsW` (DOMAIN): the withdrawal's own lamport table. No relation to `lamports` is assumed.
* `foreign`, `foreignPool : foreign ≠ pool`, `foreignToken : foreign ≠ token` (DOMAIN): the program of the third-party transaction (for instance the System program). The third-party transaction changes lamports only; it is part of the history,
  not of the premises: its class `foreign` of `TxClass51` is built (`lamp_class55`), including the two atom rules, from the fact that it changes no owner and no data.
* `bal2` (DOMAIN): the fee payer's balance before the withdrawal; `fpVault : (raw_d 6).key ≠ fp` (DOMAIN): the vault is not the fee payer.
* `payerD : (rootD.post fp).copied_owner = system`, `leD : bal.val ≤ (rootD.post fp).copied_lamports.val` (FEE; antecedents after the `let`s): the failed transaction's payer is System-owned in the deposit's post world and holds at least `bal`.
  The payer may be any key, including the depositor's wallet.
* `rest0, fp, prior, bal`: unchanged parameters; `rest0` is an arbitrary background.

Still premises that restrict the executions (JOIN/DOMAIN, each named in the record): `cross` (see `source_destination_obstruction55`), `bg15`, the six key equalities, `uniqueD`, `uniqueW`.

## `join_satisfier55` (AspisJoinSatisfier55.lean)

Hypotheses (all DOMAIN, about one pair of executions): `uniqueD`, `uniqueW'` (injective key tables), `others` (a withdrawal account that is not one of the six shared accounts does not have the key of a deposit account), `fresh`
(the two executions' lamport handles are different cells), `valuesAgree` (at each shared pair the lamports of the deposit's table equal those of the withdrawal's table). Conclusion: withdrawal infos and one table with `k0 .. k7`, `cross`,
`uniqueW`, `l0 .. l7` and the table reading each execution's own table at its own handles.

## `credit_obstruction55`, `credit_ne55`, `source_destination_obstruction55`, `head_owner_ne55`, `token_image_head_ne55`

`credit_obstruction55`: hypotheses are the two table readings and `credited` (the values differ). `source_destination_obstruction55`: `poolPubkeyBytes` (ADOPTED, SdkTypeModels), the two key byte returns, the two keys different.

## `lamp_class55`, `world_agreement55`, `thread_history55`

Pure statements about functions and about the class `TxClass51`: `lamp_class55` takes `systemId`, `systemDifferent`, `foreign ≠ pool`, `foreign ≠ token` and `LampOnly55 s s'`; `world_agreement55` takes the premises of `world_agreement54` with the
three shared-record premises weakened to `SameOD55`; `thread_history55` takes the class facts of the deposit and of the withdrawal at the fee payer, `agree`, `payer`, `le`, `init`, `atKey`. None is a premise of `history55` that is not listed above.

## Raised limits

`set_option maxHeartbeats 800000 in` on `history55` only (AspisHistoryTop55.lean:76), with its reason in the comment above it. No other module raises a limit.
