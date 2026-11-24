# BORROW-FIX round 97

Status: target not yet established.

The composed withdrawal witness is not established. The [temporal audit](BORROW-FIX-ROUND97-20261118-evidence/AUDIT.md) identifies why adding two snapshot interpretations to the current interface is insufficient: `PoolBorrowCarried` is universal over all successful borrow observations, and the emitted borrow and dereference symbols are not indexed by time. Two simultaneously assumed instances agree at every cell with a successful observed borrow. Moreover, the existing compiled `checkpoint_borrow_conflict96` proves `False` from the same-cell master observations and either such universal contract, when the pre- and post-write images decode to the stated uncheckpointed and checkpointed masters. The [round 96 receipt](BORROW-FIX-ROUND96-20261118-evidence/COMPILES.json) is reused; this is not a claim that a real sequential execution fails.

The checkpoint account has the analogous equality consequence for its pre-write zero image and later observed image, conditional on successful reads, same-cell identity and the universal contract. The inequality of those specific images and a complete checkpoint-account contradiction are not proved in this round. The successful write observations at the planned images do not give a post-write state in the present return type. The finite withdrawal consistency result is internal to its own table, so it does not establish consistency across the two stages.

The requested join cannot soundly assert both the current withdrawal contract and the same-cell pre/post observations as a jointly satisfiable witness. Substituting distinct opaque cells might avoid this particular contradiction but does not itself prove that they represent the same physical account across the write. A source-faithful temporal semantics or a proved transport from a state-indexed interface into appropriately scoped observations is still needed; it must connect each successful write to the later read and preserve account identity. A conclusion-shaped transition hypothesis is not a discharge of that obligation.

The premise audit is therefore incomplete. The existing prerequisites fall into adopted SDK, allocator and array contracts; deployment and domain conditions; account, PDA, rent, allocation and write observations; codec and canonicality conditions; and the deposit-to-selected-lane and global-root relations. No joint satisfier for all of them is established. Item 32's adopted runtime-call row does not derive the write observations or the transition. Item 33 supplies the adopted `Array::each_ref` and `Array::map` rows used in the checkpoint work.

## Item 31 scope

Item 31 remains suspended. No theorem in this round composes the source-shaped checkpoint run, written images, selected lane and withdrawal witness, and no cross-stage observation consistency proof is established. The next deliverable is the temporal account interface and its source justification, followed by the specified join and complete premise audit. This finding is neither a source-to-model refinement nor a security theorem.

## Validation

No new Lean theorem was claimed and no compile was launched. The round 86, 91, 94–96 and 60 results and their receipts are reused; no unchanged compile was repeated. The checkout parent is `183d00a88908dc82874a58759849dcf882ad7b1b`.

landing check exits 0.
