Tool record, nothing proved. Node tag pin move: source changed and builds; known-answer tests on old-format proof fixtures fail as expected; cross-version rejection confirmed.

Owner decision item 29 (future-version OWNER-DECISIONS-20261118.md). Branch codex/node-tag-20261123 from 881b95545d0. Source
commit c88da9f6fbd. Written by the landing lead from the worker's final report (the worker could not write this file).

## Change

Every binary Merkle node input of the proof-commitment trees is now exactly the 66 bytes 0x12 || left || 0xFF || right
(new constant BINARY_NODE_SEP = 0xFF), hashed in one call. Sites:
- crates/aspis-r1-cost-probe/src/multiproof.rs: lines 22-24 (constant), 53, 77, 82-83, 273-289, 404-422; test-module
  reference copies at 591, 596 and 794-812.
- crates/aspis-r1-cost-probe/src/host_commitment.rs:736 (test-module PinTree).
- crates/aspis-r1-cost-probe/src/dense.rs:92.
- The on-chain verifier program has no node hashing of its own (it uses the client library's); no program file changed.

Left alone: crates/aspis-core/src/merkle.rs DOM_NODE4 (0x12), which hashes FOUR children into 129 bytes, so the
two-child format does not apply; the worker reports it is not on the R1 path (to be confirmed by the soundness lead).
Leaf hashing (0x10), the 0x18 eight-way hash, the Poseidon note tree and all transcript code are untouched.

## Gates

(a) Builds: the cost-probe examples, the wallet and the SBF verifier build. New verifier ELF sha256
ea243067b5c49bf5935c8b8b4b1771e3032f8b39053ef1eb02a039daf11a8cb9 (956,536 bytes); the same recipe at 881b95545d0 gives
66ee747c61787fffeb22d437dc7bd15b5cf04abd5e9386984c5648eb6ade5156. Not deployed.

(b) Tests: NOT green. Wallet 65 passed, 1 ignored, quiet_panic passes. Verifier program (pool-adapter,
private-leaf-salts): 105/105 at the old commit, 19 failures at the new one; cost-probe library: 5 new-only failures.
All 24 read saved old-format proof fixtures (format-adopt-20261019) and fail with Merkle, as expected for a node-format
change; no test constant was edited. Re-proving the six fixtures needs the old measurement driver and ELFs, which are
not in this tree. pv_r3a_prove_masked_retrying_matches_pinned also fails at the old commit under 8 threads (a
pre-existing flake). pv_r3a_verdict_core_matches_the_check and pv_r4c_boundary_matches_the_check_on_real_attempts were
stopped unfinished at about 2 hours (new) and 1 hour 20 minutes (old baseline, also unfinished); they call no node hash.

(c) End to end: a proof from the new prover is accepted by the new verifier (native and dense); old prover to new
verifier and new prover to old verifier both give Err(Merkle). Driver: node_tag_cross.rs in this directory.

(c2) Public statement length P = 1520 bytes for a transfer and 1524 for a withdrawal (1455 / 1427 are the lengths
without the binding tail).

(d) The four files the redirect-resistance salt lane quotes are byte-identical to 881b95545d0.

Per-run exit status, wall time, peak RSS and swap (0 throughout): receipts.tsv.

## Still owed before this becomes a pin

Regenerated proof fixtures for the 24 known-answer tests; the extraction (PIN3 recipe, added declarations only, plus
the soundness lead's substitution proof against the new node input); a devnet deploy of the new verifier and a devnet
run. Paused on the owner's instruction of 23 November (no new launches).
