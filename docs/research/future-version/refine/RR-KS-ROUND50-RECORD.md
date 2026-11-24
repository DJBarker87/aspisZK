# RR-KS round 50

No new theorem was proved. The nodeC cut-recovery construction, the terminal arm of the failure-or-collision transport, and the D4 campaign theorem remain open. This work advances the D4 campaign theorem obligation by identifying the interface that still needs to be constructed.

Round 40's `terminal_auth` authenticates an accepted terminal opening against a separately recorded path at the same slots and root, or yields a collision. It does not construct that comparison path from the cut. The existing `BinRawByteCutRecovery.recover_at_first_commitment` uses `BinMerkleRecordedLog.nodes` and `BinMerkle32Path`'s earlier node grammar. Its conclusion therefore does not supply the requested nodeC comparison path. A nodeC cut table and a proof constructing a path in it are still needed; no additional assumption about adversarial submissions or queries was introduced here.

The target is the item-29 emission from source c88da9f6fbd, extraction 6e52deafce8 and lexical call-graph check c00a8de6d66. The latter is not a Lean proof. This emission is not yet a pin of record: fixtures and devnet deployment remain owed. The measured public-byte lengths are 1520 for transfer and 1524 for withdrawal.

The campaign interface must charge `capMax` only to the adversary's own reads and use total reads only in collision-type terms. Word alignment, the failure-or-collision theorem with separate masses, the nodeC campaign bound and its requested figures remain open. The deployed-verifier refinement remains paused. The real program and any bit figure are out of scope.

No new theorem hypotheses were added and no compile is cited as evidence. The landing check exits 0.
