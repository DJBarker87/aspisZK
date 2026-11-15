# Delta read of round 2g on aspis-next (bb09a9ad384, 2c262f44f7b, 80a44547ef4)

Method: reading plus git diff and range-diff only; nothing was run. Tool record, nothing proved.

## 1. Rebase (range-diff 568e34ed9c3 on 093bd37aef4 vs bb09a9ad384 on 66997aaeea6)
- range-diff reports only a Metadata/commit-message difference; no hunk differs. Message differences: the "Base:" sentence (now aspis-next 66997aaeea6, "rebased from 568e34ed9c3 ... kept as aspis/r2g-deposit-prerebase-20261115, patch unchanged") and the list of commits carrying the frozen deposit body (adds 43f80fd9d67).
- Code: `git diff 66997aaeea6 bb09a9ad384` is 2 files, +182/-1, same as 093bd37aef4..568e34ed9c3: incremental_merkle.rs +19 at the end; pair_forest.rs line 1091 (`append_one_with_empty_roots` -> `append_one_to_validated_with_empty_roots`) plus test module x2g at the end.
- The changed line sits under `cfg(not(feature = "pair-forest-deposit-invariant-audit"))`; that feature is not in the deployed Pool list, so it is the deployed path.
- Reading of old vs new: old `from_parts` = `validate_with_empty_roots` then `append_one_core_v1`; new = `append_one_core_v1` only. Same TreeFull check (core), same carries. Decoder (check A) runs earlier in `load_deposit_inputs_v1` on the same tree, and the TreeFull check on pair capacity precedes the append. Error order unchanged for lanes the decoder accepts; for rejected lanes A fires first, as before. The encoder's successor validation (D) is kept (pair_forest.rs 1101-1105 at 80a44547ef4).

## 2. Follow-up 2c262f44f7b
- Test (pair_forest.rs 7538, `mod tests`): goes through `process_pair_forest_deposit_with_runtime_v1` on real fixture lanes after 1 and 3 deposits, three corruptions, asserts `Err(InvalidAccountType)` and `Custom(0x4153_2001)` (matches error.rs:6), no runtime calls, lane and page bytes unchanged. Case 0 picks level floor(log2 n), an active slot (bit set). It reaches the handler and asserts the exact error.
- Planted-out claim: reads right. `decode_lane_account_from_program_invariant_v1` is compiled only under source-invariant-audit or deposit-invariant-audit, so the plant works only at the deployed features (README says the crate tests run there). That invariant decoder never rebuilds the root (pair_forest.rs 660-712), so case 0 would be accepted. Cases 1-2 under the plant would fail later with a different error. Plant patch and failing output are recorded; the discarded first run is explained.
- Doc comment (incremental_merkle.rs 1021-1040 region): matches the code. Imprecision: "stored root equals the root rebuilt from the frontier" holds for 0 < n < LEAF_CAPACITY only; at n = 0 it compares with the pinned empty root, at capacity the root is not checked (validate_with_empty_roots, lines ~348-366). The deposit never appends at capacity (TreeFull earlier), so no on-chain effect.
- Gate x (fv_emit_gate_deposit_decoder.py): can fail; regex checks on the Aeneas Funs.lean call graph. Self-test has four text plants, all fire; a real emission of the planted source fires (2 checks). Limits: check 2 keys on "decode" in the callee name; check 4 is reachability only (does not show the comparison is used); not wired into R2F's driver.

## 3. 80a44547ef4
Comment-only. 13 insertions/13 deletions: Pool Cargo.toml 20/20 lines (4 blocks), statement Cargo.toml 2/2, r1-cost-probe lib.rs line 1 (a `//!` comment). Filtering `#` and `//!` lines leaves 0 changed lines in Cargo.toml; no feature list, dependency or profile touched.

## 4. zk-73 claim: confirmed on every part, with one nuance
- Deployed features: Pool Cargo.toml lines 54-55 define source-invariant-audit and source-result-invariant-audit; r1-split-checkpoint -> verifier-lane-invariant-audit -> account-evidence (25, 29). The deposit-invariant-audit feature is NOT in the deployed list. List comes from evidence f3-hostsbf README:52 and host/fv_emit_cfg_pool.json:6 (records, not a rebuilt artifact).
- Settlement decode, 80a44547ef4: `decode_terminal_lane_box_v1` (pair_forest.rs 1931-1951) takes the `cfg(feature = "pair-forest-source-invariant-audit")` arm, `decode_lane_account_from_program_invariant_v1` (598) -> `decode_lane_bytes_from_program_invariant_v1`: canonical digests, inactive slots equal empty roots, n == 0 root equals the empty root; no root rebuild. Successor image: `next_lane_image_box_v1` (2074-2085) takes the `encode_lane_from_authenticated_result_v1` arm.
- Frozen 3d700effcab: same structure: decode_terminal_lane_box_v1 1447-1462, invariant decoder 546-634 (no reconstruct), next_lane_image_box_v1 1589-1596. Only the function form differs.
- Deposit (both texts, deployed features): validating `decode_lane_account` (80a4: 549-587; frozen 500) -> `decode_pool_v1_pair_forest_lane_state_v1` -> `decode_with_empty_roots` -> `validate_with_empty_roots`. So settlement relies on the Pool-write invariant already; the deposit now relies on A alone, and A is also what keeps that invariant inductive on the write side.

## Ranking by on-chain effect
1. Production change is one line, reads as same results and errors; no finding.
2. Gate x gaps and doc imprecision: no on-chain effect.
