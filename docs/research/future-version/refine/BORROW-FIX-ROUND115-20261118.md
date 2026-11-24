# BORROW-FIX round 115

Status: target not yet established.

No new theorem or compile was completed. The previous round 114 record was absent. The [join notes](BORROW-FIX-ROUND115-20261118-evidence/JOIN.md) identify the quantifier ordering in `tx_class60_withdrawalV1`, the common lane-sequence equality still needed by the two image bridges, and the routed lane identifier that must be tied to the decoded checkpoint lane. They are an interface analysis, not a proof of lemma (A). No assumptions were discharged or added to a theorem.

The source-shaped checkpoint endpoint `checkpoint_run_endpoint109`, the borrow-read connection `withdraw_checkpoint_reads111`, the round-94 and round-95 bridges, and the round-64 master codec were inspected or reused as existing results; no prior compile was rerun. No new validation receipt exists. The account observations and runtime contracts have not been shown jointly satisfiable.

Next, compile lemma (A) alone: instantiate `tx_class60_withdrawalV1` with sequence 0, successor 1, and the common planned lane sequences; identify its master and checkpoint encodings with the planned images, and connect its routed lane and anchor to the checkpoint lanes and global root. Then compile the checkpoint and withdrawal `TxClass58` members, their two-transaction `sequence_solvency58` application, and a concrete real-shaped joint satisfier, in that order.

## Item 31 scope

Item 31 remains suspended. A composed withdrawal witness over images written by a source-shaped checkpoint run and the joint-satisfiability audit are not established. This record proves neither a source-to-model refinement nor a security theorem.

landing check exits 0.
