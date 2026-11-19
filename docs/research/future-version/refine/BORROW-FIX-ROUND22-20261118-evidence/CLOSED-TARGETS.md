# Closed computation targets

`Closed22c` contains exactly these thirteen plain computation targets. Each remains a hypothesis; this round does not prove it. Names printed below are the opaque declarations in the exact definition closure, excluding the three logical axioms. An occurrence in a definition closure is not a claim of a reached external call.

| Target | Opaque declarations reached |
|---|---|
| `AspisRefine.BorrowFix18.WithdrawalRequestBoundedGoal18` | `AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne` |
| `AspisRefine.BorrowFix18.HintSplitGoal18` | none |
| `AspisRefine.BorrowFix18.CheckpointCodecGoal18` | `AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne` |
| `AspisRefine.BorrowFix19.InvariantFrontierGoal19` | none |
| `AspisRefine.BorrowFix18.MarkerEncodingGoal18` | none |
| `AspisRefine.BorrowFix18.MarkerPackGoal18` | none |
| `AspisRefine.BorrowFix21.RegistryImagesGoal21` | `AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne` |
| `AspisRefine.BorrowFix22.WithdrawalResultValidationGoal22` | `AspisX2.core.option.Option.Insts.CoreCmpPartialEqOption.eq` |
| `AspisRefine.BorrowFix18.NextLaneRowGoal18` | `AspisX2.core.option.Option.Insts.CoreCmpPartialEqOption.eq` |
| `AspisRefine.BorrowFix22.AuthenticatedLanePositiveGoal22` | none |
| `AspisRefine.BorrowFix18.ResultEncodingGoal18` | none |
| `AspisRefine.BorrowFix18.TerminalResultCodecGoal18` | `AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne` |
| `AspisRefine.BorrowFix22.WithdrawalWireTagGoal22` | none |

The first four are `ClosedLoad19`, the next two `ClosedMarker21`, followed by `RegistryImagesGoal21`; the five continuation targets form `ClosedValues22c`, followed by the request wire-tag target. The canonical-only `AuthenticatedLaneEncodingGoal18` is refuted, and is absent from `Closed22c`. `InvariantCanonicalGoal22`, `ClosedContinuation22`, `ClosedValues22` and `Closed22` are diagnostic predecessors, not final assumptions.

The row-relative request/checkpoint/registry/terminal codecs take the explicit adopted slice comparison predicate. The validator and next-lane targets take the explicit adopted Option-U64 predicate. No AccountInfo, runtime, successful dispatch, successful verifier helper, handler equation or physical conclusion is hidden in the new continuation targets.

Reuse: POOL-HASH round 3 `master_codec3`, `entry_lane_codec3`, `page_image_decodes3`; round 2 `digest_encoding_success`, `empty_roots_success`, `root_append_bytes_success`, `root_location_success`, and the corrected request results. Their exact-source receipts remain in the corresponding POOL-HASH ledgers. This lane uses the proved fixed-table and initial-tree facts symbolically; it does not evaluate a hash or recurrence.
