# Stream C reading review of round 2f (Pool, reads after a cross-program call)

Status: target not yet established. A reading, plus tests on listed inputs. Nothing proved.

Round: commit 17ac974ab2e (branch aspis/r2f-cpi-read-20261114) on aspis-next cfcb11d3f2a, compared against the frozen deployed text 3d700effcab. Deployed Pool features: r1-split-checkpoint, pair-forest-source-invariant-audit, pair-forest-source-result-invariant-audit.

## Findings, ranked by on-chain effect

F1 (error value changes, reject to reject). `pair_forest_dispatch.rs:121` `read_terminal_dispatch_views_v1` copies the full data of `registry_accounts[0]` and `[1]` (`account_data_or_empty_v1`: `try_borrow_data` then `to_vec`) before the marker CPI and before any owner or key check. The frozen text borrowed that data only after the owner and flag checks. The slots are caller-chosen at that point, and the default `entrypoint!` bump heap is 32 KiB and never frees, so a large account in either slot aborts on allocation where the frozen text returns `InvalidVerifierRegistry`, `InvalidVerifierRegistryAddress` or the entry error. The accept set is unchanged. Found independently by the checkpoint and settlement readers; confirmed by the lead in the source.

F2 (accept to reject, narrow, self-inflicted). `invoke_signed_copy_two_v1(.., 0, 1)` in marker creation, and the creation boundaries in checkpoint, copy the payer's full data and discard it. With the target prefunded (no System transfer) and a System-owned signer payer holding more data than the free heap, the frozen text accepts and the new text aborts. Not in the LiteSVM cases.

Heap headroom (not measured). New allocations on the never-freeing 32 KiB heap: about 9 KiB on initialize's all-created path, and 8,256 B for the deposit page copy. LiteSVM passes, but no high-water figure is recorded.

No other outcome change found; details in initialize.md, checkpoint.md, deposit.md and settlement.md (check-order tables, form-V tables, copy-index tables).

## Borrow overlap (for zk-11)

No finding at the deployed features: see borrow-overlap-r2f.md. Comment `account_write.rs:30-33` overstates (true for the deployed handlers, not for pair_processor).

## Tests against the 2c and 2d gaps

See tests.md (gap table). In brief: sub-function differentials closed on listed inputs; handler differentials, verifier_selection_from_entry_v2, non-zero fresh page, borrowed-account case, checkpoint error values and accepted settlement only partly; withdrawal plan helpers, exact_five_* (compared with itself) and 2d old-body tests open. No panic comparison anywhere in the 2f tests. MockCpi refreshes every passed account, the real runtime only writable non-executable ones. LiteSVM 24/24 covers initialize, deposit and checkpoint only: no rollover deposit and no settlement. Local run at the deployed features: 101 passed with overflow checks off and on.
