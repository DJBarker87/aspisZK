# Round 54 premises

Classes: ADOPTED (an owner-adopted row or contract, unchanged), DOMAIN (a fact about the account set, keys or amounts of the executions), SDK-OBS (a primitive SDK or runtime observation, as in rounds 23 and 53),
JOIN (an identification between the deposit's and the withdrawal's accounts, new in this round), INITIAL (initial state of the vault).

## `history54` (AspisHistoryTop54.lean:29)

Retained unchanged from `tx_class53_existing` / `tx_class53_withdrawalV1_51` (rounds 23, 53):
`fixed` (ADOPTED), `adoptedBytes` (ADOPTED, PubkeyBytesTotality14), `programsDifferent`, `uniqueD`, `tokenKeyD`, `nonzeroKeys`, `nonzeroBindings` (DOMAIN), `separation` (ADOPTED, poolAccountsAt23), `chunks` (ADOPTED, std row),
`candidateC`, `thenRow` (ADOPTED), `verifierPool`, `verifierToken`, `uniqueW`, `systemKey`, `tokenKeyW`, `guards`, `handles`, `hdelay` (DOMAIN), `systemId`, `systemTokenRow` (ADOPTED, SDK constants),
`systemDifferent` (DOMAIN, as in round 51). Inside the conclusion, as in the witnesses: the nonzero-key list and `hints.next_page = 0` (DOMAIN), `PoolBorrowCarried` for both cell tables and `poolAccountInfoClone`
(ADOPTED), `Obs14` and `Obs53` (SDK-OBS), `Initial11 token (raw_d 3).key (raw_w 14).key (vault record before the deposit)` (INITIAL; the same premise `sequence_solvency51` takes).

New in this round:
* `k0, k1, k2, k3, k6, k7` (JOIN): the keys of the six shared accounts are equal (master, lane, page, mint, vault, Token program).
* `cross` (JOIN/DOMAIN): any further equality between a deposit key and a withdrawal key is one of those six.
* `l0, l1, l2, l3, l6, l7` (JOIN): the lamport values of the shared accounts are equal.
* `bg15` (DOMAIN): the withdrawal's background data for its Token program account is empty, as the deposit's entry data for its Token program account.
* `rest0, fp, prior, bal, fpD, fpW, payer, le` (DOMAIN): a fee payer `fp` outside both account sets, System-owned in the background `rest0`, with `bal` at most its background balance.
* The lane digest `z` is not a premise: the conclusion begins `exists z`, obtained from the emitted routing (`lane_digest53`) of the deposit's commitment.

## `relative_whole_and_consistent54`, `tx_class54_existing`

`relative_whole_and_consistent23` / `tx_class53_existing` premises plus `z`, `zc` (DOMAIN); `rest` is no longer a premise (it is bound after the images). `tx_class54_existing` adds `system`, `systemId`, `systemTokenRow` as `tx_class53_existing` has them.

## `tx_class54_withdrawalV1`, `relative_whole_and_consistent54w`, `relative_coherent54w`, `relative_prefix54w`, `load_relative54w`

The premises of the round 53 theorems of the same shape, unchanged.

## `world_agreement54`, `thread_history54`, `post_images54`

Pure statements about functions: hypotheses are the conclusions of the witness theorems' components (see AspisWorldAgreement54.lean, AspisHistoryThread54.lean); none is a premise of `history54` that is not listed above.

## Raised limits

`set_option maxHeartbeats 800000 in` on `relative_coherent54w` (AspisWithdrawCoherentWitness54.lean:27; the round 53 declaration with two conjuncts passed through) and on `history54` (AspisHistoryTop54.lean:28; composition of the two witnesses, the world agreement and about forty projection steps over the eight- and seventeen-account tables). Each has its reason in the comment above it. No concrete hash, tree or recurrence is reduced.
