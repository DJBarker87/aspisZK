# Round 56 premises

Classes: ADOPTED (an owner-adopted row or contract, unchanged), DOMAIN (a fact about the account set, keys, digests or amounts of the executions), SDK-OBS (a primitive SDK or runtime observation, as in rounds 23, 53, 54, 55),
JOIN (an identification between the deposit's and the withdrawal's accounts), INITIAL (initial state of the vault), FEE (a fact about the fee payer in the deposit's post world), EMITTED-CHECK (an equation the emitted Pool code itself compares).

## `tx_class56_withdrawalV1` (AspisWithdrawV1Class56.lean) and the modules below it

New parameters, replacing the single `z` and `zc` of round 53/54:
* `anr nul chg ckr rtr p0 : Digest12` with `anrC nulC chgC ckrC rtrC p0C` (DOMAIN: each digest is a canonical word vector; no value is chosen). Roles: `anr` anchor root, `nul` nullifier digest (it routes the lane), `chg` change commitment,
  `ckr` checkpoint global root, `rtr` the afterstate root of the verified result, `p0` the page's first retained root.
* `hg : ckr = anr` (EMITTED-CHECK): the emitted request/account validation compares the checkpoint's `global_root` with the request's `anchor_root`, and the statement validation compares the request's anchor with the common value's
  `historical_global_anchor`, which is read from the checkpoint. It is used in exactly two theorems: `request_accounts56` (and through it `load_relative56`) and `withdrawal_result_validation56` (and through it `continuation_values56`).
  No other equality between the six digests is used anywhere in the tower.
* `o : Array U8 32#usize`, `ownerKey : Pubkey`, `ownerCtor : new_from_array o = ok ownerKey` (DOMAIN): the owner field of the destination token account image and the key the emitted token parser builds from it. The emitted delta check parses the
  destination copy and compares its mint and amount, never its owner field (`withdrawal_delta56`).
* Every other hypothesis is that of `tx_class54_withdrawalV1` (round 54) with the same class: the adopted rows `fixed`, `total`, `candidateC`, `thenRow`, `systemTokenRow`; the key and handle injectivity facts; the tree facts `emptyOk`, `indexTwo`,
  `treeRoot`, `treeNodes`, `treeShape`, `prevCanonical` (DOMAIN, about the given lane tree); `hdelay`, `different`, `verifierPool`, `verifierToken`, `systemKey`, `tokenKey`, `systemId`.
* Inside the conclusion: the nonzero-key list and `hints.next_page = 0` (DOMAIN), `PoolBorrowCarried`, `poolAccountInfoClone` (ADOPTED), `Obs56` (SDK-OBS).

## `leaf_membership56`, `append_index56`, `old_index_one56`, `membership_of_append56`, `reconstruct_two56`, `rec_*56` (AspisTree*56.lean)

`leaf_membership56`: canonical `leaf`, `frontier`, `empty` (DOMAIN: facts about a validated tree) and the successful emitted append at `next_leaf_index = 1`. `append_index56`: canonical `leaf`, `frontier`, `empty`, `n.val < 2^20`.
`old_index_one56`: additionally `validate_with_empty_roots T empty = ok (Ok ())` and `next.next_leaf_index = 2`; the old index 1 is a conclusion. `membership_of_append56`: the same facts, for an arbitrary tree `T`.
No empty-root recurrence (`EmptyChain3`) and no frontier-shape premise.

## `world_agreement56` (AspisWorldAgreement56.lean)

The premises of `world_agreement55` with the relation of shared pairs an argument `S`; `cross` and `sharedKeys` for `S`. Nothing else.

## `history56` (AspisHistoryTop56.lean)

Retained unchanged from `history55`: `fixed`, `adoptedBytes`, `programsDifferent`, `uniqueD`, `tokenKeyD`, `nonzeroKeys`, `separation`, `nonzeroBindings`, `chunks`, `candidateC`, `thenRow`, `verifierPool`, `verifierToken`, `uniqueW`,
`systemKey`, `tokenKeyW`, `guards`, `handles`, `hdelay`, `systemId`, `systemTokenRow`, `systemDifferent`, `lamportsW`, `foreign`, `foreignPool`, `foreignToken`, `bal2`, `fpVault`, `rest0`, `fp`, `prior`, `bal` (classes as in round 54 and 55);
`k0 k1 k2 k3 k6 k7` (JOIN), `bg15` (DOMAIN). Inside the conclusion: the nonzero-key list and `hints.next_page = 0` (DOMAIN), `PoolBorrowCarried` for both tables and `poolAccountInfoClone` (ADOPTED), `Obs14` and `Obs56` (SDK-OBS),
`Initial11 ...` (INITIAL), `payerD`, `leD` (FEE).

Changed:
* `cross` (JOIN/DOMAIN) before: `∀ i j, (raw_d i).key = (raw_w j).key → Shared54 i j`. After: `... → Shared54 i j ∨ (i = 4 ∧ j = 13)`. The withdrawal's destination account may be the deposit's source token account.
* New `ownerLink : (raw_d 4).key = (raw_w 13).key → ownerKey = (raw_d 5).key` (JOIN): if the destination account is the deposit's source account, the owner field of that one account is the depositor's wallet key in both executions.
  It is vacuous when the two accounts are different, and satisfiable: the deposit's post image of its source account has the depositor's wallet bytes as owner field (`KeyRoles14`, index 4), and the withdrawal's entry image has `o`.
* New parameters `p0 chg rtr o ownerKey` with `p0C chgC rtrC ownerCtor` (DOMAIN), universally quantified: the first retained root, the change commitment, the result root and the owner field. Before, the lane digest `z` was all of
  first retained root, anchor root, nullifier, change commitment, checkpoint root and result root (and the existential at the head of the conclusion); now only `nul` (the nullifier, routed to the deposit's lane by `lane_digest53`) is existential.
* The anchor root and the checkpoint root are instantiated at `next.root` inside the proof (`hg := rfl`); the old index 1 is derived (`old_index_one56`), not assumed.

## Raised limits

`set_option maxHeartbeats 800000 in` on `relative_coherent56` (AspisWithdrawCoherentWitness56.lean) and on `history56` (AspisHistoryTop56.lean), each declaration-scoped with its reason in the comment above it. No other module raises a limit.
