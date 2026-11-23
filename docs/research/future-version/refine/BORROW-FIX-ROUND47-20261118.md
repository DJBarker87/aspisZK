# Round 47 -- the Token clause of the six kinds without tag 3, the withdrawal's plain targets at the two-leaf lane, kind-class witnesses for the System-created deposits

23 November 2026. Status: target not yet established.

[Receipts](BORROW-FIX-ROUND47-20261118-evidence/COMPILES.json), [ordered search path](BORROW-FIX-ROUND47-20261118-evidence/LEAN-PATH.txt), [premises](BORROW-FIX-ROUND47-20261118-evidence/PREMISES.md), [axioms](BORROW-FIX-ROUND47-20261118-evidence/AXIOMS.md).

## Result

(1) done: every Token instruction of the six kinds has first data byte 12; the kind class `TxClass47` and `sequence_solvency47` need
`poolAmount12` and `execLink46` for the Token clause and no tag 3 clause. (2) partly: the plain hash-level computations and the
spend-layout planning of the withdrawal are proved for a lane with next leaf index 2 (and, for the first, any index); the withdrawal witness over the
two-leaf lane and the deposit, failed transaction, withdrawal tuple are NOT built, so no vault amount is evaluated. (3) done for the
`create_account` branch of both System-created kinds: kind-class witnesses `tx_class47_genesisSystem` and `tx_class47_rolloverSystem`; the pre-funded
branches are not done. Nine new modules, each compiled once in its final form (earlier attempts that stopped on elaboration errors are
not receipts). `origin/future-version` fetched; already contained in the branch. No old file is edited.

## (1) The first data byte of every Token instruction of the six kinds

Emitted code (pinned Pool emission, `AspisX2/Funs.lean` of the joint X21 environment, sha256
`610cf434bcf73f9d50be77690278ec20ee18a76414d22e755f243d6e97b471cc`):

* `vault.SPL_TOKEN_TRANSFER_CHECKED_DISCRIMINANT : U8 := 12#u8` (line 19556).
* Deposit plan `vault.plan_legacy_deposit_transfer_from_identity_v1` (line 19560): `Vec.push data vault.SPL_TOKEN_TRANSFER_CHECKED_DISCRIMINANT` (line 19855),
  then the amount bytes and the decimals; the `Instruction` literal (program id the legacy Token program, data the vector) is at line 19902.
* Withdrawal plan `vault.withdrawal_plan_from_checked_values_v1` (line 26270): `Vec.push data vault.SPL_TOKEN_TRANSFER_CHECKED_DISCRIMINANT` (line 26300), the
  amount bytes and the decimals, the `Instruction` literal at line 26321.
* The Token `InitializeAccount3` instruction (`processor.SPL_TOKEN_INITIALIZE_ACCOUNT3_DISCRIMINANT := 18#u8`, line 28110; literal at line 28174) is built
  by the vault-initialisation handler, which is none of the six kinds. The `Instruction` struct literals in the Pool's `Funs.lean` are at lines 19902, 23429 (the verifier CPI,
  addressed to the selected verifier), 26321 and 28174; System instructions come from the external System interface builders (adopted builder rows `poolCreateAccount`, `poolTransfer`,
  `poolAllocate`, `poolAssign`), not from a literal.

In the Lean statements each of the six kinds' Layer 1 conclusion states `TransferChecked10 token .. = .ok plan.instruction` (the model builder,
AspisDepositLayer1Statement10.lean:50, whose data is `12#u8 :: (amount bytes ++ [decimals])`) and `scopedReceipts16 token [] root = [(plan.instruction,[pool])]`.

* `head12_of_transferChecked47` (AspisTagTwelve47.lean:34): `TransferChecked10 .. = .ok ix -> ix.data.val.head? = some 12#u8`.
* `receipts_tag12_47` (line 59): for each constructor of `Tx41` (six), every Token receipt of the kind's root has first data byte 12.
* `tag12Packs47` (AspisKeepTree47.lean:20) and `tag12Packs47_of_rows47` (line 39): from `poolAmount12` and `execLink46` alone,
  the packing conclusion for every successful `exec ix b = some a` of a Token instruction with first byte 12. No tag 3 clause.
* `tree47` (line 48), `keep47` (line 115): `tree45`, `keep45` with `tag12Packs47` and the first-byte-12 receipt premise.
* `TxClass47`, `class_facts47`, `physical_seq47`, `sequence_solvency47` (AspisTxClass47.lean:23, 67, 93, 108): `TxClass45` and `sequence_solvency45`
  with the kind class's `spl` field `tag12Packs47 exec token`. The classes `failed`, `foreign`, `token` are unchanged field for field; the class `token`
  (third-party Token transactions) never used a tag 3 clause.

`tag3Packs46` is dropped for the six kinds: no kind can issue a legacy Transfer (first byte 3). The conclusion that the six kinds issue no other
Token instruction is the Layer 1 receipt equation of each kind; it agrees with the scan of the emission above but was not re-derived from the
emission by a separate argument. `execLink46` remains a CANDIDATE, identification 4(c) of the join statement (lead, round 46). `sequence_solvency45`
is not edited and not superseded for its other uses; `sequence_solvency47` is the sequence theorem whose kind class needs no tag 3 clause.

## (2) Withdrawal at the two-leaf lane

Built (hash and layout level):

* `late_encode_gen47` (AspisWithdrawGeneral47.lean:20): `late_encode_one4` for a lane index `n` and afterstate index `m` with `U64.checked_add n 1 = some m`.
* `withdrawal_result_validation47` (line 66): `withdrawal_result_validation4` with old index `n` and result index `m` (`ResultValue47`, `Common47`); the result's frontier
  is the empty frontier, valid for every index (`empty_frontier22`); no Poseidon2 value is evaluated.
* `withdrawal_result_validation_two47`, `checked_two_three47` (AspisWithdrawTwo47.lean): the instance at old index 2, result index 3.
* `locations_two_three47`, `layout_from_page47` (AspisWithdrawLayout47.lean:18, 33): `locations_one_two19` and `layout_from_page20` for lane index 2.

Not built. The loader and consistency tower of rounds 19 to 25 takes its lane tree from `initial_tree19` and carries `next_leaf_index = 1#u64` in the statements of
`load_relative19`, `relative_load_and_consistent19`, `relative_prepare_and_consistent21`, `relative_prefix22`, `relative_coherent25`,
`relative_whole_and_consistent25`, `tx_witness42_withdrawalV1` (and the V2 branch modules of round 37). A version over a given two-leaf tree (the deposit's
`prepare_deposit_append_v1` output: canonical root, canonical frontier, frontier shape, `validate_with_empty_roots`) needs those statements restated and
re-proved with the tree as a parameter, the page and registry images consistent with the deposit's post-state on every key the two transactions share, and
`NextBoundary21`'s candidate-C step at index 2 (`CandidateCAt21` for `some 3`). That work was not started; the modules above are the plain computations it consumes.
Consequently there is no deposit, failed transaction, withdrawal tuple through `Transactions13`, no instance of `sequence_solvency47` on it, and no evaluation of
the vault amount. `shared_lane_conflict46` is unchanged. A deposit that leaves the lane at index 1 (the FreshGenesis deposit, first append) would reuse the index-1
tower as it stands; whether its post-state images agree with that tower's pre-state images was not examined.

## (3) The System-created kinds

The System call of the `create_account` branch is not existentially closed: `sysCall38` and `sysCall30` are call nodes whose body is the concrete atom
`(b, b')` (the page created, the payer debited). What is existentially closed in rounds 38 to 40 is `LegFacts39` for the pre-funded branches (legs `legT40`, `legA40`).

* `sys_shape47` (AspisSysShape47.lean:35): for the root `call entry [] b w2 true (Body26 [call sysIx .. b b' true (atom b b')] (call tokIx .. b' c true (atom b' c)) (seq (atom c w1) (atom w1 w2)))`,
  from the owner rows of the three atoms and the amount-only packing of the Token call, there are `writes`, `exec` with `Raw6`, `PoolRules45` and `tag12Packs47` (`exec` defined on the three call nodes only).
* `tx_class47_genesisSystem` (AspisGenesisSysClass47.lean:40) and `tx_class47_rolloverSystem` (AspisRolloverSysClass47.lean:38): the hypotheses of `tx_witness42_genesisSystem` and
  `tx_witness42_rolloverSystem`, unchanged; the conclusion replaces the `Tx41` inhabitant and the solvency inequality by membership of `TxClass47` (kind constructor, with the `Tx41` inhabitant of round 42) for every `initial`.
* The owner row at the System call's atom is proved, not assumed: the only owner that changes is the page's, from the System program to the Pool, an instance of `RuntimeOwnerChange8 system system true []`
  (the page is System-owned in the entry infos, its entry data is empty, `cells_at28`/`cells_at30` from the adopted data separation). The packing of the Token call is `copies_pack46` on the state after the System call.

Kinds 0, 1, 2, 3 (create_account), 4 (create_account) and 5 have kind-class witnesses (round 45 for kind 0, round 46 for 1, 2, 5, here 3 and 4). Those of rounds 45 and 46 are
stated for `TxClass45`; their membership in `TxClass47` needs `spl` re-stated as `tag12Packs47` on their constructed `exec`, which was not compiled.

## Hypotheses of this round, with classes

PREMISES.md (full table). New or changed: `tag12Packs47` (PROJECTION of the adopted `poolAmount12` through the CANDIDATE `execLink46`); `tag3Packs46` dropped for the six kinds; `row` of `late_encode_gen47` and
`withdrawal_result_validation47` (ADOPTED Option-U64 equality); domain conditions on indices. `tx_class47_*`: hypotheses of the round 42 theorems, unchanged.

## Not covered

The withdrawal witness over the two-leaf lane and the three-transaction tuple (above); the pre-funded branches of the System-created kinds in the kind class; kinds 0, 1, 2, 5 in `TxClass47` (see above); the physical instantiation of `exec`, `Raw6`, `execLink46` against the validator
and the deployed Token program; the frozen-vault row (round 45); rows S and E; the proof verifier's soundness; release artifacts.

## Validation

Environment X21, pin 25693841f3e, lane overlay first, then the read-only overlays (LEAN-PATH.txt). Nine new Lean modules, each compiled once in its final form on the build host in a capped
slot (MemoryHigh 6 GiB, MemoryMax 8 GiB, swap 0); receipts in COMPILES.json; largest 4.7 s wall, 4.9 GB peak RSS. No old module was recompiled. `#print axioms`: AXIOMS.md. No raised limits.

## Handoff

Established: `head12_of_transferChecked47`, `receipts_tag12_47`, `tag12Packs47_of_rows47`, `tree47`, `keep47`, `class_facts47`, `sequence_solvency47`, `late_encode_gen47`, `withdrawal_result_validation47`,
`withdrawal_result_validation_two47`, `locations_two_three47`, `layout_from_page47`, `sys_shape47`, `tx_class47_genesisSystem`, `tx_class47_rolloverSystem`. Assumptions: PREMISES.md. Remaining blockers: a ruling on `execLink46`;
the lane tower of rounds 19 to 25 over a given two-leaf tree and the deposit/withdrawal state agreement; the pre-funded System branches.

landing check exits 0.

Status: target not yet established.
