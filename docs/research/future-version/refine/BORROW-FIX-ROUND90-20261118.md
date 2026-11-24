# BORROW-FIX round 90 — checkpoint write observations

`checkpoint_run_success90` ([source](../lean/refine/AspisCheckpointRunSuccess90.lean#L16); [full statement](BORROW-FIX-ROUND90-20261118-evidence/STATEMENTS.md)) is a local source-helper theorem. Under its premises it proves a first-checkpoint handler succeeds on the twelve-account table, returns the same runtime, and exposes its pure plan, encodings and account plan. It is not a source-to-model refinement or a composed withdrawal witness.

Compared with `checkpoint_run_success86` in round 89, `writeC` and `writeM` now observe exactly the `checkpoint_image` and `next_master_image` of `actual`. The new premise `actualPlan` says the account planner on this very table returns `actual`; determinism identifies that result with the independently constructed successful plan. Thus no premise specifies a fixed image, but `actualPlan` is an additional planner-success premise. It has not been eliminated. The observations are not derived from item 32, the adopted runtime-call row.

The complete statement lists every premise. Their classes are:

- Adopted contracts: `fixed` packages the pool key, borrow and result-combinator contracts; `asRef`, `eqRow`, `bytesRow` and `wireRow` are SDK/key and shared slice/array contracts. `eachRef` and `mapRow` are item 33, the adopted Array::each_ref and Array::map rows. `boxRow` and `vecRow` are the adopted AllocatorABICompilerSourceToELF plus TrustedStd class instances. Item 32 is the adopted runtime-call row.
- Domain: `unique`, `nonzeroBindings`, `nonzero`, and `positive0`–`positive7`, `range0`–`range7`, `canonical0`–`canonical7`, `nodes0`–`nodes7`, `shape0`–`shape7` constrain account uniqueness, bindings and lane trees.
- Master observations: `masterTable`, `mborrow`, `mread`, `mdecode`, `mkey`, `mpda` identify the initial master, its image, decoder, key and PDA.
- Lane observations: `emptyOk`, `keyBytes`, `owner0`–`owner7`, `writable0`–`writable7`, `signer0`–`signer7`, `executable0`–`executable7`, `borrow0`–`borrow7`, `read0`–`read7` and `pda0`–`pda7` describe the ordered lane inputs. `boxSuccess` observes allocation for the concrete ordered lane vector.
- Checkpoint, payer and system observations: `find`, `ckOwner`, `ckWritable`, `ckExecutable`, `ckSigner`, `ckBorrow`, `ckRead`, `balance`, `exempt`, `payerSigner`, `payerWritable`, `payerExecutable`, `payerOwner`, `systemKey`, `systemOwner`, `systemExecutable`, `systemSigner`, `systemWritable`, `systemId` and `nativeId` describe the table and rent state.
- Planner and write observations: `actualPlan` observes the account plan at this table; `writeC` and `writeM` observe the two primitive writes at its own images. Their joint satisfiability with the other observations is not established as an unconditional runtime fact.

The external constants in the successful axioms output have the trust-row mapping in the [round 89 record](BORROW-FIX-ROUND89-20261118.md); the same constants occur here. Logical axioms are `propext`, `Classical.choice` and `Quot.sound`. [COMPILES.json](BORROW-FIX-ROUND90-20261118-evidence/COMPILES.json) records the attempts and [LEAN-PATH.txt](BORROW-FIX-ROUND90-20261118-evidence/LEAN-PATH.txt) the ordered paths. Attempt 01 failed on equality elimination and namespace closure; the source was corrected before attempt 02. Attempt 03 used the prior round's overlay order. The runner's revision label on attempts 01 and 02 was stale; the base revision in the receipts is the actual checked-out revision. No unchanged compile was repeated under the same environment. The landing check exits 0.

## Item 31 scope

No composed item-31 withdrawal witness has been proved in this round, so no withdrawal execution is covered by a new composed theorem. The round-53 fixture has an uncheckpointed master and checkpoint sequence 1, while the first-checkpoint run writes a checkpointed master and sequence 0. The generalized `relative_whole_and_consistent60` accepts the sequence and checkpointed master parameters, but its generated master and checkpoint images still need to be identified with the images written by this run, and its lane and global-root relations need to be composed with `Global57`, `lane_path57` and `leaf_to_global58`. Those equalities and the later-stage composition remain open; item 31 stays suspended.

Status: target not yet established.
