Consumer: Layer 2, through `deposit_layer2_plug11` for the deposit as before; for the rollover mode with the System-created next page the tail is `layer2_of_local26` through the new `deposit_layer2_plug33` (AspisRolloverStatement33.lean), whose Layer 1 input is the proved `deposit_layer1_33`.

Answer (3): **the builder-metas premise is now a contract file with the pinned source quoted; the copy-out row is stated at the occurrence's own arguments and holds on the witness tuple without any statement about the opaque external at other arguments; `rollover_joint_witness33` has no `OkOnlyAt32`.** What the witness still takes is listed below by class.

# Round 33 -- the builder-metas contract projection, the copy-out row at the occurrence, a joint witness without OkOnlyAt32

21 November 2026. Status: target not yet established.

[Receipts](BORROW-FIX-ROUND33-20261118-evidence/COMPILES.json), [ordered search path](BORROW-FIX-ROUND33-20261118-evidence/LEAN-PATH.txt), [premises](BORROW-FIX-ROUND33-20261118-evidence/PREMISES.md), [axioms](BORROW-FIX-ROUND33-20261118-evidence/AXIOMS.md).

## Item 1: contracts/SdkInstructionBuilders_systemMetas33.lean

`AspisContracts.SdkInstructionBuilders.systemMetas33` states, for `create_account`, `transfer`, `allocate`, `assign` (success only, aliases among the key parameters permitted): every meta of the resulting instruction has `pubkey` equal to the payer or the target (to the target alone for `allocate` and `assign`). The read-only metas are included. Same projection form as `unseededWritable6` and `transferWritable`.

The pinned crate source, solana-system-interface 1.0.0 (Cargo.lock checksum 94d7c18c...), `src/instruction.rs`, account-list lines verbatim:

* `create_account`, lines 413-416: `let account_metas = vec![` / `AccountMeta::new(*from_pubkey, true),` / `AccountMeta::new(*to_pubkey, true),` / `];`
* `assign`, line 622: `let account_metas = vec![AccountMeta::new(*pubkey, true)];`
* `transfer`, lines 816-819: `let account_metas = vec![` / `AccountMeta::new(*from_pubkey, true),` / `AccountMeta::new(*to_pubkey, false),` / `];`
* `allocate`, line 1014: `let account_metas = vec![AccountMeta::new(*pubkey, true)];`

Each list is passed to `Instruction::new_with_bincode(ID, &..., account_metas)` as the account list.

What the projection states no more than: `source_lists_satisfy_contract33` (AspisRolloverBuilders33.lean) compiles that the lists above, as `AccountMeta` values built by `new(key, flag)` (`poolAccountMeta`), satisfy it. The projection says nothing about the number or order of the metas, the signer or writable flags, or that the payer and the target occur.

Derivation: `systemBuilderBound_of_contract33 : systemMetas33 → SystemBuilderBound32` and the converse `contract_of_systemBuilderBound33` (the two are the same statement); `antecedent30_of33`.

One further contract file, contracts/SdkInstructionBuilders_systemMetasExist33.lean (`systemMetasExist33`): the payer and the target each occur among the metas of a successful result (the same source lines contain them). It is the existence half the round 32 record isolated; it is used ONLY by the witness, whose execution tree must give the System call metas covering the payer and the page; no Layer 1 theorem uses it.

## Item 2: `LastSystemCopyRow31` without `OkOnlyAt32`

Finding (compiled): `LastSystemCopyRow31` instantiates the adopted copy-out row `copyOneStateAt` with the emitted `account_write.invoke_signed_copy_v1` and quantifies the seeds and the index over ALL values. The adopted row speaks about the reached occurrence: `ReachedCall` fixes the instruction and the infos, and at an occurrence the seeds and the index are those the helper passes. Over all values the row asks the opaque constant to satisfy it at calls the execution never made, and no observation of the call that occurred can give that. `allargs_row_not_from_occurrence33` (AspisRolloverCopyRow33.lean) compiles it schematically: for any function of the shape of the external, the row at the occurrence's own seeds can hold (the call observed, `q.post account.key = copy0`) while the row at other seeds fails, as soon as the two results differ. The real constant is opaque, so this is a statement about the shape of the argument, not about its values.

Form needed, and compiled: `LastSystemCopyRow33 pool system a data root` fixes the seeds to `SignerSeeds30 (PageSeeds30 s next bump)` and the index to `1`, where `s`, `next`, `bump` are the values the emitted `load_deposit_inputs_v1`, `select_deposit_page_mode_v1` and `as_ref` return on the entry (functions of the entry, so unique), for the last call `q` of a System prefix (`PrefixShape26` as premise). Its shape is that of the Token site inside `AtSuccessfulSites26`, which fixes `EmptySeeds10`, `0` and `2`.

* `row33_of_row31`: the old row implies the new one (a weakening, not a different theorem).
* `readback_of33`: `ReadBack30` from `HelperLink31` and `LastSystemCopyRow33`; `Antecedent33` is `Antecedent31` with the new row; `antecedent33_of31`; `antecedent30_of33'` derives `Antecedent30` from `Antecedent33` and `systemMetas33`.
* `deposit_layer1_33`, `deposit_layer2_plug33` (AspisRolloverStatement33.lean): the conclusions of `deposit_layer1_32` and `deposit_layer2_plug32` from `Antecedent33` and `systemMetas33`.
* On the witness: `last_copy_row_witness33` proves `LastSystemCopyRow33` on the round 30 tuple from the observed call and from the three equations of the emitted entry code at the tuple's own values (`inputs`, `pageBump`, the lane key slice); those equations are exported by `rollover_whole33` (AspisRolloverWhole33.lean), the round 30 proof of `rollover_whole_and_consistent30` with its internal `loadOk`, `selectOk`, `asRefOk` added to the conclusion. No statement about the external at any other argument is used.

## Item 3: `rollover_joint_witness33`

On the round 30 tuple (eleven accounts, lane at index 255, 256-root page, one `create_account` call), `HandlerSuccess30`, `Antecedent33` (with `HelperLink31`, proved by `helper_link_witness31`, and `LastSystemCopyRow33`, proved by `last_copy_row_witness33`), `CpiFrames26 root` and `SystemBodies26 system root` hold on the same `root`, together with `ObsConsistent30`. Hypotheses, by class (PREMISES.md has the full list):

* adopted rows: `Fixed10`, `PubkeyBytesTotality14`, `poolSystemTokenDistinct`, `poolCreateAccount` (program id), `poolAccountsAt30` (separation), `poolChunksM31_12`, `PoolBorrowCarried`, `poolAccountInfoClone`;
* projections of an adopted row: `systemMetas33` (bound) and `systemMetasExist33` (existence; witness only);
* identification 4(c): none is a hypothesis of the witness; `HelperLink31` is proved on the tuple from the observations;
* row S: not a hypothesis; `SystemBodies26 system root` holds on the tuple (round 30);
* other: domain conditions and key choices of the tuple (`pool ≠ token`, `pool ≠ system`, `Distinct30`, `tokenKey`, `systemKey`, `NonzeroKeyDomain30`, `nonzeroBindings`, `zeroLamports`) and the observations of the calls the execution makes at their own arguments (`builderEq`, `Obs30`).

Removed: `OkOnlyAt32` and `SystemBuilderAccounts31`. The witness is relative to `Obs30` and these hypotheses; it is not a model of the opaque externals.

## What this round does not establish

Adoption of `systemMetas33` and `systemMetasExist33` as projections of the adopted builder row, and of `LastSystemCopyRow33` as the adopted copy-out row at the occurrence (the lead's classification); candidate row S; the program-owned zeroed rollover preparation; transactions with several roots; other execution kinds; P1-ACC, STATE-RAW and VAULT-CONFIG re-establishments; the corrected failed-transaction relation. No suspension is lifted. The round 32 theorems `deposit_layer1_32` and `rollover_joint_witness32` are unchanged; the latter keeps its `OkOnlyAt32` hypothesis and is superseded as the joint witness by `rollover_joint_witness33`.

## Validation

`origin/future-version` merged (already up to date). Environment X21, pin 25693841f3e, lane overlay first, then the read-only overlays (ordered list in LEAN-PATH.txt, SHA256 `3b1232a43217f861bf52ed1f6cc12444f706e18351ef93b189cc2212480f083a`, the list of round 32). Seven new Lean modules, each compiled in its final form against the objects of its final dependencies; every cited attempt exit 0, capped slot (MemoryHigh 6 GiB, MemoryMax 8 GiB, MemorySwapMax 0, one job at a time, Lean with one worker and 7000 MiB). Peak RSS at most 4,807,800 KiB, cgroup peak at most 458,747,904 bytes, swap 0, wall time at most 2.32 s. No memory kill, no raised limit. Two earlier attempts of changed sources are not cited: `BFIX33-AspisRolloverCopyRow33-01` (before `PrefixShape26` was added to the row; superseded by attempt 03) and `BFIX33-AspisRolloverCopyRow33-02` (exit 1, an elaboration error in the proof of `readback_of33`, repaired in attempt 03); `BFIX33-AspisRolloverStatement33-01` was compiled before the same change and is superseded by attempt 02. Reused unchanged: all round 13 to 32 objects. No byte list, tree or hash was evaluated; no package-wide build or adversarial suite was run.

## Handoff

Established: `systemMetas33` and `systemMetasExist33` with the pinned source quoted; `systemBuilderBound_of_contract33`; the all-arguments form of the copy-out row shown not to follow from the observed call (`allargs_row_not_from_occurrence33`); `LastSystemCopyRow33`, `row33_of_row31`, `readback_of33`, `deposit_layer1_33`, `deposit_layer2_plug33`; `rollover_whole33`, `last_copy_row_witness33`, `rollover_joint_witness33`. Added hypotheses: `systemMetasExist33` (witness only). Removed: `OkOnlyAt32`, `SystemBuilderAccounts31`. Remaining: the lead's classification of the two contracts and of `LastSystemCopyRow33`; adoption decision on row S; the program-owned rollover preparation.

landing check exits 0.

Status: target not yet established.
