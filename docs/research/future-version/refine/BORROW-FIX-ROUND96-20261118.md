# BORROW-FIX round 96

Status: target not yet established.

The requested composed witness is not established. The joint observation audit found an inconsistency in the proposed single-snapshot composition. `checkpoint_borrow_conflict96` ([source](../lean/refine/AspisCheckpointBorrowConflict96.lean), line 13; [full statement](BORROW-FIX-ROUND96-20261118-evidence/STATEMENT.md)) is a local source-helper theorem proving `False` from the following simultaneous hypotheses:

- `sameCell`: the pre-write and post-write account observations carry the same data cell;
- `carried`: one `PoolBorrowCarried cells` contract, universally quantified over account arguments;
- `pb`, `pd`, `qb`, `qd`: successful borrow and dereference observations of the pre-write and post-write master images;
- `preDecode`: the pre-write image decodes to `masterValue3`, whose `has_checkpoint` is false;
- `postDecode`: the post-write image decodes to `MasterValue60`, whose `has_checkpoint` is true.

All remaining parameters are the account, guard, release, image, cell interpretation, and master-field values referenced by those hypotheses. The proof applies `carried` to both borrows, uses `sameCell` to equate their byte slices, and uses deterministic decoding and the unequal boolean fields. It does not prove that the observations individually fail, or that the on-chain checkpoint and withdrawal cannot execute sequentially. It identifies an inconsistency in treating observations from two different times as simultaneous observations governed by one snapshot-wide contract. The contract itself explicitly describes a snapshot and has no implicit clock.

Round 91 supplies the pre-write master borrow and decode; the round-60 withdrawal uses the post-write master and `PoolBorrowCarried (Cells18 a images)`, and round 64 supplies its decoder under the codec's stated conditions. Round 91's writable master and the withdrawal's readonly master are different full account arguments, but changing metadata does not prevent the conflict when their data cells are identified: the contract quantifies over both arguments. Image equality and matching keys alone do not resolve this. The theorem is conditional on the two successful post-write observations and their decoder, and on `sameCell`; it is not an existence proof of either account table. The checkpoint-account observations require the same temporal audit. No complete classification or joint satisfier of all remaining premises has been established.

The first-checkpoint path, sequence 0, and the round 94–95 image and root bridges remain the intended path. The round 86 B lane mapping and the deposit-to-selected-lane condition still need to be composed with the actual plan. Item 32's adopted runtime-call row does not derive the write observations; item 33's adopted `Array::each_ref` and `Array::map` rows remain the assumptions used by round 86. Neither is changed by this finding.

## Item 31 scope

Item 31 remains suspended. There is no compiled composed withdrawal witness over the images written by the checkpoint run and no joint consistency proof for the account observations. The next deliverable is a source-faithful temporal account interface that distinguishes pre-write and post-write snapshots while preserving account identity and connecting the successful write to the later read, followed by the specified join and a full premise audit. This finding does not establish a source-to-model refinement or a security theorem.

## Validation

The focused X21 compile of the new module exited 0; [receipt](BORROW-FIX-ROUND96-20261118-evidence/COMPILES.json) and [ordered path](BORROW-FIX-ROUND96-20261118-evidence/LEAN-PATH.txt) give the source hash, checkout parent, attempt, timing, memory, swap and axiom output. Existing compiled dependencies were reused. No unchanged compile was repeated; this is not a dependency-closure replay.

The printed external constants are in the pinned Pool emission. `solana_pubkey.Pubkey` is mapped to SdkTypeModels (HM-A); `alloc.rc.Rc`, `core.cell.Ref`, `core.cell.RefCell`, `solana_account_info.AccountInfo.try_borrow_data`, and `core.cell.Ref.Insts.CoreOpsDerefDeref.deref` map to S2TrustedSdkBorrow; `Slice.Insts.CoreCmpPartialEqArray.ne` maps to CoreArraySliceOps (HM-D), in the Pool externals trust map. The remaining printed axioms are `propext`, `Classical.choice`, and `Quot.sound`. The borrow contract is a hypothesis, not a newly declared axiom.

landing check exits 0.
