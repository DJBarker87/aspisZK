# STATE round 11

Status: target not yet established.

The all-handler preservation and double-spend theorem remain open. The exact partial results, every premise/status, P1-ACC/NULLIFIER/VAULT composition requirements and final hashes are in `docs/research/future-version/refine/STATE-ROUND11-STATEMENTS.md`.

- `compile.py` uploads one new/changed source and runs the exact X21 compile through fv_slot, default 8 GiB/no swap, budget 60. It rejects any already-attempted module/hash pair. All 19 attempts are preserved in STATE-ROUND11-COMPILES.json.
- `collect.py` audits the final source/receipt hashes, limits, literal path and axiom inventories; rejects five planted bad records; hashes reused direct STATE objects against their existing X21 receipts. It does not run Lean.
- `reuse-entry-owner.py` preserves the host-side final EntryOwnerX21 object-copy recipe. P1-ACC round 36's source/hash and clean X21 receipt are reused. The partial-package correction is recorded in STATE-ROUND11-ENTRY-REUSE.json.

No unchanged Lean module was recompiled. No wallet operation, key deletion, Rust/emission change or deployment ran. Only the STATE overlay and normal fv_slot receipts were written on the host.
