# BORROW-FIX round 119

The composed withdrawal witness remains open. This round connects two parts of its selected-lane interface. [Full theorem statements](BORROW-FIX-ROUND119-20261118-evidence/STATEMENTS.md) and [focused compile receipts](BORROW-FIX-ROUND119-20261118-evidence/COMPILES.json) give the exact statements and validation.

- [`checkpoint_selected_state119`](../lean/refine/AspisCheckpointSelectedState119.lean#L12) identifies the entire selected lane state in the eight-element result shape of `checkpoint_decoders_on_table86`, rather than only its root. Its hypothesis `decoded` is that result's explicit list equality. The remaining parameters are values and the chosen index.
- [`checkpoint_selected_keys119`](../lean/refine/AspisCheckpointSelectedState119.lean#L24) derives the selected lane's key inequalities against table entries 9 and 0 from `unique`, injectivity of the table keys, the same account uniqueness condition used for the checkpoint table. The table and index are parameters.
- [`checkpoint_selected_frame119`](../lean/refine/AspisCheckpointSelectedFrame119.lean#L12) specializes the checkpoint endpoint's non-written-account frame to the selected lane. Its hypotheses are the same `unique` and the non-written-account `frame` returned by `checkpoint_run_endpoint109`; the table, transaction and index are parameters. It does not itself instantiate that endpoint.
- [`checkpoint_selected_decode119`](../lean/refine/AspisCheckpointSelectedDecode119.lean#L15) identifies the round-86-shaped selected lane with a withdrawal lane when their encoded reads are equal. Its hypotheses are the decoder's list equality; the adopted `poolSliceArrayNe` contract; nonzero master bytes, lane-id and tree-index bounds, canonical roots and frontier nodes, and successful validation for both lane trees; and equality of the two encoded reads. These are codec domain conditions and the byte-read link, not a joint satisfier. The other arguments are values. The byte equality still needs to be obtained at the selected index from the round-86 borrow observations, the specialized frame, and the separate withdrawal observations using `checkpoint_withdraw_lane_read118`.

All four results are local source-helper theorems, not a source-to-model refinement or a composed execution result. The permitted emitted external constants appearing in the receipts map as follows: `solana_pubkey.Pubkey` to SdkTypeModels; `alloc.rc.Rc` and `core.cell.RefCell` to S2TrustedSdkBorrow; `Slice.Insts.CoreCmpPartialEqArray.ne` to CoreArraySliceOps. The last is used with the explicit contract. Items 32 and 33 are adopted; these helpers do not invoke either directly.

The initial selected-state compile failed at the key-inequality arithmetic proof. The proof was changed to split the finite index; its replacement compiled. No unchanged compile was rerun. The recorded revision is the merged parent; the existing runner's printed revision is stale. Round 118 receipts are reused for its helpers, not recompiled.

Next, connect the selected table account and the eight round-86 borrow/read observations to the selected encoded read, establish its key equality with the withdrawal account, and apply `checkpoint_withdraw_lane_read118` to discharge `reads`. Then instantiate the round-60 class theorem, assemble the two `TxClass58` members, apply `sequence_solvency58`, and construct a real-shaped joint satisfier. The assumptions have not been jointly audited. Item 31 remains suspended; no withdrawal lift is claimed.

landing check exits 0.

Status: target not yet established.
