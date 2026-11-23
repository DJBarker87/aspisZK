# Round 46 -- `transferPacks45` classified, the deposit and withdrawal witnesses do not share a lane, kind-class witnesses for three more kinds

23 November 2026. Status: target not yet established.

[Receipts](BORROW-FIX-ROUND46-20261118-evidence/COMPILES.json), [ordered search path](BORROW-FIX-ROUND46-20261118-evidence/LEAN-PATH.txt), [premises](BORROW-FIX-ROUND46-20261118-evidence/PREMISES.md), [axioms](BORROW-FIX-ROUND46-20261118-evidence/AXIOMS.md).

## Result

(1) done: `transferPacks45` does not follow from `poolAmount12`; it follows from `poolAmount12` and two further clauses, both
candidates. (2) the three-transaction witness is not built: the compiled obstruction is that the lane image written by the round 23
deposit has counter 2 and the round 25 withdrawal witness reads a lane with counter 1. (3) built for kinds 1, 2 and 5 (the
FreshGenesis and FreshRollover deposits with a program-owned page, and the withdrawal, both registry branches); not built for
kinds 3 and 4 (System-created page). Nine new modules, each compiled once in its final form (earlier attempts that stopped on
elaboration errors are not receipts). `origin/future-version` fetched; already contained in the branch. No old file is edited.

## (1) Classification of `transferPacks45`

Statements (full texts in PREMISES.md). `poolAmount12 u s` (AspisVaultPoolEffects12.lean:23) is about the post-state functions `u ix infos
before` and `s ix infos seeds before`, for instructions whose first data byte is 12 or 18, and states `72 <= length` and
`transferBytes4 (before key) (u ix infos before key)` (and `s`). `transferPacks45 exec token` (AspisKeepTree45.lean:39) is about the abstract call
interpreter `exec` of `Raw6` (`exec ix b = some a`), for instructions with `instructionOp3 (ix, anc) = some (transfer ..)`, i.e.
first byte 3 or 12, and states `72 <= length` and `transferBytes4 (b key) (a key)`.

The clauses `poolAmount12` does not state:

* `execLink46 u s exec` (AspisTransferPacks46.lean:35): `exec ix b = some a` implies `a = u ix infos b` for some `infos`, or `a = s ix infos seeds b` for some
  `infos seeds`. No adopted row relates `exec` to `u`, `s`.
* `tag3Packs46 exec token` (line 41): the conclusion for first byte 3. `transfer_tag46` (line 94) shows that 3 and 12 are the only transfer decodings.

`pack_tag12_of_rows46` (line 112) derives the tag-12 case from `poolAmount12` and `execLink46`; `transferPacks45_of_rows46` (line 129) derives `transferPacks45` from
`poolAmount12`, `execLink46`, `tag3Packs46`. So `spl : transferPacks45` stays a CANDIDATE in `TxClass45.kind`, now with its two missing
clauses named. The tag-3 clause disappears if `spl` is restricted to first byte 12 and that byte is proved for the six kinds
(deposits: the `TransferChecked10` builder; withdrawal: the plan builder); not done.

## (2) The deposit, failed transaction, withdrawal tuple: the shared lane conflicts

The round 23 witness appends one leaf to a lane with `next_leaf_index = 1` (`load_relative14`) and writes the image
`inputs.next_lane_image`, the output of `prepare_deposit_append_v1`, over the whole lane account. The round 25 withdrawal witness
(`relative_whole_and_consistent25`) has `inputs.lane.tree.next_leaf_index = 1#u64`, and `loaded_counter24` makes that index the counter
at bytes [88,96) of the lane account's data before the withdrawal.

* `lane_counter_two46` (AspisSharedLaneConflict46.lean:46): a lane image encoding a tree with index 2 has counter 2.
* `deposit_next_counter46` (line 61): the image returned by `prepare_deposit_append_v1` on a lane of index 1 has counter 2
  (`append_coherent3`, `lane_encode3`, `fixed_pair_empty_chain3`).
* `splice_lane46` (line 107): the deposit's whole-lane write leaves exactly that image in a 768-byte lane account.
* `shared_lane_conflict46` (line 122): if the withdrawal's pre-state lane data is that image and `load_terminal_inputs_v1` succeeds with
  lane index 1, then `False`.

Scope. This is a conflict between the two witnesses' chosen inputs, not a statement that a withdrawal after a deposit is
impossible: the withdrawal's closed targets (`closed_groups25`, `continuation_values_final22c`) take the lane in its first-append
state (`oldIndex : old.tree.next_leaf_index = 1#u64`), so a withdrawal witness over the two-leaf lane needs those targets, and
the registry, master and checkpoint images, for index 2. That is new hash-level work and was not started. The link between
`inputs.next_lane_image` and `prepare_deposit_append_v1` is read from the construction in `load_relative14` (AspisDepositLoad14.lean:55-64),
not re-derived from the success of `load_deposit_inputs_v1`; the premises of `deposit_next_counter46` are the facts `load_relative14` obtains
for its own `prepare` call. The vault images agree by design (the deposit leaves a `TokenImage10` image with amount 1 and the
withdrawal starts from the image with amount 1 and the same head); that agreement was not compiled this round. The round 45 threaded
witness (deposit, failed transaction) stands, the withdrawal is not in a tuple.

## (3) Kind-class witnesses

`TxClass45.kind` (trace, rules, spl proved on the witness root, for every `initial`):

| Kind | Theorem | Root shape |
|---|---|---|
| 1 FreshGenesis, program-owned page | `tx_class46_genesisOwned` (AspisGenesisClass46.lean:24) | Token call, lane write, page-prefix write |
| 2 FreshRollover, program-owned page | `tx_class46_rolloverOwned` (AspisRolloverClass46.lean:35) | same shape; Token accounts are the view `V30` (accounts 5 and 7) |
| 5 withdrawal, V1 registry | `tx_class46_withdrawalV1` (AspisWithdrawV1Class46.lean:28) | readonly verifier call, PDA-signed Token call, four writes |
| 5 withdrawal, V2 registry | `tx_class46_withdrawalV2` (AspisWithdrawV2Class46.lean:27) | same root constructor |

Generic parts: `copies_pack46`, `owned_shape46` (AspisOwnedShape46.lean:33, 77), `swap_pack46`, `withdraw_shape46` (AspisWithdrawClass46.lean:34, 42) and
`withdraw_class46` (AspisWithdrawKind46.lean:26). The three fields are proved for a constructed `writes` and `exec` whose domain is the root's own
call nodes: this shows the three fields and the root's physical facts are jointly satisfiable on real-shaped roots, including the
PDA-signed Token call; it does not say that the validator's own call interpreter satisfies `transferPacks45`. Together with round 45's
ExistingSamePage deposit, kinds 0, 1, 2 and 5 are covered.

Not built, kinds 3 and 4 (FreshGenesis and FreshRollover with a System-created page). The System legs of the round 38 to 40
witnesses are existentially closed (`LegFacts39`, `LegFacts40R`): they fix the frame of the legs and the final page, but not the
owner and state of the page at each leg's atoms. `PoolRules45` at those atoms requires `OwnerRow44 system b c`, i.e. the adopted
RuntimeOwnerChange8 for the page's change from System to the Pool, and `Raw6` requires `exec` to be a function on the legs' (instruction,
state) pairs. A parametrised leg (create account with the page System-owned and empty before, Pool-owned and zero after) would give both; not attempted.

## Hypotheses of this round, with classes

PREMISES.md (full table). New: `execLink46`, `tag3Packs46` (CANDIDATE, named above, used only in `transferPacks45_of_rows46`); for
`withdraw_class46`: `unique`, `own12`, `own13`, `c12`, `c13` (DOMAIN; DERIVED in the V1 and V2 theorems); for the conflict: the premises
listed in PREMISES.md. No hypothesis of any round 42 witness theorem is dropped or added in `tx_class46_*`.

## Not covered

Kinds 3 and 4 in the kind class; the withdrawal after a deposit in one tuple; the first byte 12 restriction of `spl`; the physical
instantiation of `exec`, `Raw6`, `execLink46`, `tag3Packs46` against the validator and the deployed Token program; the frozen-vault row
(round 45); rows S and E; the proof verifier's soundness; release artifacts.

## Validation

Environment X21, pin 25693841f3e, lane overlay first, then the read-only overlays (LEAN-PATH.txt). Nine new Lean modules, each
compiled once in its final form on the build host in a capped slot (MemoryHigh 6 GiB, MemoryMax 8 GiB, swap 0); receipts in
COMPILES.json; largest 7.4 s wall, 6.3 GB peak RSS. No old module was recompiled. `#print axioms`: AXIOMS.md. No raised limits.

## Handoff

Established: `transfer_tag46`, `pack_tag12_of_rows46`, `transferPacks45_of_rows46`, `lane_counter_two46`, `deposit_next_counter46`, `splice_lane46`,
`shared_lane_conflict46`, `copies_pack46`, `owned_shape46`, `swap_pack46`, `withdraw_shape46`, `withdraw_class46`, `tx_class46_genesisOwned`,
`tx_class46_rolloverOwned`, `tx_class46_withdrawalV1`, `tx_class46_withdrawalV2`. Assumptions: PREMISES.md. Remaining blockers: rulings on
`execLink46` and `tag3Packs46` (or the first-byte-12 restriction); a withdrawal witness over the two-leaf lane; parametrised System legs
for kinds 3 and 4.

landing check exits 0.

Status: target not yet established.
