# BORROW-FIX round 102

Status: target not yet established.

[checkpoint_write_frame102](../lean/refine/AspisCheckpointWriteFrame102.lean#L10) is a conditional physical-state helper. Its full statement is in the linked source. Given two full-account write occurrences in checkpoint then master order, it proves both resulting data images and that every other account's data is unchanged. The earlier [checkpoint_two_writes98](../lean/refine/AspisCheckpointPhysical98.lean#L11) proved the two images for a constructed post-state; this helper additionally gives the data frame and accepts occurrence-specific states. Neither result connects those occurrences to a checkpoint execution root.

All hypotheses: `distinct` separates the account keys; `clen` and `mlen` fix the pre-state account lengths; `csize` and `msize` match the images to those lengths; `cw` and `mw` are write-success observations at these arguments; and `cocc` and `mocc` are the two occurrence-specific AccountWriteBoundary projections (`WriteAt10`). The remaining parameters specify the accounts, images and three physical states. The occurrences and successes have not been jointly instantiated with the round 91 run. This is a local helper, not a Layer 1 statement or source-to-model refinement.

The outstanding step is an observation at the run's own arguments that links its actual successful source sites to ordered write occurrences in the execution root, with the needed entry lengths. Item 32 adopts runtime-call row R; item 33 adopts the `Array::each_ref` and `Array::map` rows. Neither is used here to assert that missing link. The checkpoint Layer 1 statement, Layer 2 plug, and two-transaction composition remain open. In particular, no consistency between checkpoint and separate withdrawal observations is claimed, and `sequence_solvency58` has not been instantiated.

## Item 31 scope

Item 31 remains suspended. There is no compiled joint witness over the committed images of a real checkpoint run and a separate withdrawal invocation. The next deliverable is the checkpoint Layer 1 statement, including its root frame, followed by the Layer 2 plug and threaded composition.

## Validation

One new module compiled in X21; see the [receipt](BORROW-FIX-ROUND102-20261118-evidence/COMPILES.json). The prior revision is recorded with the new source hash; the runner's stored revision was stale. No unchanged compile was repeated. The printed pinned external constants map as follows: `solana_pubkey.Pubkey` to SdkTypeModels, `account_write.write_account_data_v1` to AccountWriteBoundary, and `alloc.rc.Rc` and `core.cell.RefCell` to S2TrustedSdkBorrow. The other printed axioms are `propext`, `Classical.choice`, and `Quot.sound`.
