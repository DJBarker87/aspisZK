# BORROW-FIX round 125

[`checkpoint_withdraw_class125`](../lean/refine/AspisCheckpointWithdrawClass125.lean#L24) proves the first-checkpoint specialization of `tx_class124_withdrawalV1`: sequence 0, next sequence 1, and both lane-sequence arrays are `laneSequences82 lanes`. It supplies `master_codec64`, the two constant bounds and the common lane-sequence bound. Its inferred proposition, including all quantifiers and conclusions, is written out in [STATEMENT.md](BORROW-FIX-ROUND125-20261118-evidence/STATEMENT.md). The declaration is a proof-valued definition; it is a local source-helper result, not a composed refinement. Its withdrawal input retains the lane bump equality added in round 124.

The remaining hypotheses are the lane-sequence capacity bound; canonicality, tree shape and index, nonzero bindings, bump and delay conditions; account identities and uniqueness, keys, guards, data handles and allocation; and SDK, runtime and transaction observations. The individual hypotheses and their classifications are those of [the round-60 premise audit](BORROW-FIX-ROUND60-20261118-evidence/PREMISES.md) and [the round-124 statements](BORROW-FIX-ROUND124-20261118-evidence/STATEMENTS.md); the specialization discharges the codec and constant sequence facts, without establishing those other premises. The adopted runtime call-site rule is owner item 32 and the array rows are owner item 33. The emitted external axioms are the same as the round-124 class theorem; their trust-row mapping is in the [round-60 audit](BORROW-FIX-ROUND60-20261118-evidence/AXIOMS.md) and [round 119](BORROW-FIX-ROUND119-20261118.md).

The previous explicit specialization exceeded Lean's memory limit in round 124. This version instead partially applies the general theorem and lets Lean infer the proposition, avoiding elaboration of a second large explicit conclusion. The first round-125 attempt used theorem syntax without a result type and failed at parsing; the revised definition compiled. [Compile receipts](BORROW-FIX-ROUND125-20261118-evidence/COMPILES.json) record both attempts and the axiom audit. Existing dependencies were reused; no unchanged compile was repeated.

## Item 31 scope

The strengthened specialized class witness is available, but it has not been joined to `checkpoint_run_endpoint_lanes123` and `checkpoint_selected_withdraw124` over the same selected account and images. The two `TxClass58` members, the `sequence_solvency58` application, and a concrete real-shaped joint satisfier remain open. Item 31 remains suspended. This is not a composed source-to-model or security theorem.

Next, instantiate the selected-read bridge with the lane and bump exposed by this specialized witness and the endpoint's decoded lanes, while identifying both written images. Then construct the two transaction-class members, apply sequence solvency, and prove the joint satisfier with concrete small values.

landing check exits 0.

Status: target not yet established.
