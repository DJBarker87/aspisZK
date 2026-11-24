# BORROW-FIX round 98

Status: target not yet established.

`checkpoint_two_writes98` ([full statement](../lean/refine/AspisCheckpointPhysical98.lean#L11)) is a conditional physical-state helper. For two successful full-account writes to distinct keys, in checkpoint then master order, the adopted AccountWriteBoundary post-state function yields the checkpoint and master byte images at those keys. The second write preserves the first account. The theorem does not identify this constructed post-state with a checkpoint transaction's physical post-state, establish invocation observations, or prove a source-to-model refinement or solvency.

All hypotheses are explicit: `row` is the adopted AccountWriteBoundary write projection; `distinct` is the account-key separation required for the second write not to overwrite the first; `clen` and `mlen` are full-account length conditions; `csize` and `msize` give the corresponding image lengths; and `cw` and `mw` are successful write observations at these exact arguments. The remaining parameters name the accounts, sizes, bytes, initial state and post-state interpretation. These assumptions have not been jointly instantiated with the round 91 run or a physical trace.

The next obligation is to link the two ordered write occurrences to the checkpoint transaction's physical trace and post-state, including intervening effects and runtime copy observations. Then instantiate the withdrawal's distinct invocation at the resulting physical pre-state, establish the two-transaction `Transactions13` threading, apply `sequence_solvency58`, and audit the complete premises. Item 32 is the adopted runtime-call row; item 33 adopts the `Array::each_ref` and `Array::map` rows. Neither is used to claim that this helper supplies the missing trace link.

## Item 31 scope

Item 31 remains suspended. The source-shaped checkpoint run and generalised withdrawal witness have not been composed over a threaded two-transaction history. This helper alone does not establish that their observations are jointly satisfiable or that the withdrawal uses the actual post-checkpoint physical images.

## Validation

One new module compiled on X21: [receipt](BORROW-FIX-ROUND98-20261118-evidence/COMPILES.json). Earlier results and receipts were reused; no unchanged compile was repeated. The printed external constants are pinned Pool declarations: `solana_pubkey.Pubkey` maps to SdkTypeModels, `account_write.write_account_data_v1` to AccountWriteBoundary, and `alloc.rc.Rc` and `core.cell.RefCell` to S2TrustedSdkBorrow. The remaining printed axioms are `propext`, `Classical.choice`, and `Quot.sound`. The write row is a hypothesis, not a new axiom.
