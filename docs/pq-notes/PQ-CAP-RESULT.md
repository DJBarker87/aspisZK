Status: 4 files changed (code commit `316dc485d1f`; plus this note and `PQ-PIN-RECORD-DRAFT.md` section 4) | constant `aspis_wallet::relayer::MAX_REQUEST_BYTES = REQUEST_BYTES + PROOF_BYTES + V2_TRANSFER_CIPHERTEXTS_BYTES = 58,259` | other old-size leftovers: 1 (a test literal, not a cap, left as is) | tests added: 2 Rust (`relayer::tests::canonical_body_lengths_and_the_http_cap`, bin `tests::request_reader_accepts_canonical_bodies_and_refuses_larger`) + 1 script (`demo-solflare-browser/test/relay-cap-check.py`), all pass | gates (a) 90+1 passed / 0 failed / 3 ignored (default and `release-quick`), (b) relayer build exit 0, (c) 9/9 `Cargo.lock` unchanged, (d) WrapD 0 code diffs (14 `Source:` comment-only) | lock files unchanged: yes

# `gm-pqcap` Result: Relayer and Front-Server Body Cap

Nothing deployed, no transaction sent, no `cert` directory or key file read, `README.md` and `SELECTION.tsv` untouched. Pushed to `archive wip/pq-pin` only.

## 1. The defect
`PublicationRequest::decode` fixes the body length: `388 + 56,503 + ciphertexts`, with `1,232 + 136` ciphertext bytes for a private transfer (58,259 B) and `136` for a withdrawal (57,027 B). Two HTTP caps still held the old format's `57,200` and refused every new-format transfer ("Relayer unavailable (500)"; withdrawals passed).

## 2. Change (commit `316dc485d1f`)
- `crates/aspis-wallet/src/relayer.rs`: one new `pub const MAX_REQUEST_BYTES` (doc comment: largest canonical body, a private transfer). Nothing else in the library changed (the rest of the diff there is the test).
- `crates/aspis-wallet/src/bin/relayer.rs` `read_http`: `if n > 57200` became `if n > MAX_REQUEST_BYTES`; the constant is imported in the existing `use aspis_wallet::{relayer::{...}}`. `read_http` was testable as written; no refactor.
- `demo-solflare-browser/devnet/demo_server.py`: `self.body(57200)` became `self.body(58259)` with a comment giving the derivation and the link to the Rust constant.

## 3. Old-size leftovers (whole-tree search: 57200, 57179, 57_200, 57,200, 57035, 57180; every `Content-Length` / `.body(` / `take(` / size check in `crates/aspis-wallet`, `demo-solflare-browser` src/web/devnet, `build/proofs/emission/r1-cost-probe/src/bin`; `web/*.js`)
| Hit | Fixed? | Matters? |
|---|---|---|
| `crates/aspis-wallet/src/bin/relayer.rs` (was line 656) `n > 57200` | fixed | yes, rejected transfers |
| `demo-solflare-browser/devnet/demo_server.py` (was line 291) `self.body(57200)` | fixed | yes, rejected transfers |
| `crates/aspis-wallet/src/relayer.rs:394` `[0, 355, 356, 387, 388, 57035, 57180]` in `publication_decoder_rejects_unframed_and_metadata` | no | no: lengths of old-format bodies (57,035 = old withdrawal) and one more; they are still invalid under the new decoder, so the test stays correct |
| `demo_server.py` `/demo/rpc` 65,536; receipts 262,144 | no | no: not payment bodies |
| `demo-solflare-browser/devnet/rpc_forwarder.py:48` 1 MiB | no | no: JSON-RPC, far above 58,259 |
| `crates/aspis-wallet/src/relayer.rs:320` `take(16384)` | no | no: reads the relayer's response, not the request |
| `crates/aspis-wallet/examples/relayer_local_rpc.py:194` | no | no: reads Content-Length with no cap |
| `build/proofs/emission/r1-cost-probe/src/bin/fused_probe.rs:45` `57_607` | no | no: expected length of an unrelated compact S2 proof, not an HTTP cap |
| `demo-solflare-browser/web/*.js` | n/a | no client-side body-size check exists (`flow-worker.js` sends `payment.body()` as is) |
Other hits of `57200` etc. are inside hashes or generated proof data.

## 4. Tests
- `relayer::tests::canonical_body_lengths_and_the_http_cap`: a canonical transfer request is `MAX_REQUEST_BYTES` = `58,259` bytes and decodes; a canonical withdrawal request is `57,027` bytes and decodes (existing `test_delivery` fixtures, new `withdrawal_template`, no new crypto).
- bin `tests::request_reader_accepts_canonical_bodies_and_refuses_larger`: loopback `TcpListener`; a body of exactly `MAX_REQUEST_BYTES` is read; a `57,027` body is read; `MAX_REQUEST_BYTES + 1` is refused.
- `demo-solflare-browser/test/relay-cap-check.py`: fails if the `/relay/` body cap in `demo_server.py` is not `58259` or if the Rust `REQUEST_BYTES`/`PROOF_BYTES` literals change. Run: `ok` at 58259; with the cap temporarily set to 58260 it exited 1.

## 5. Gates (build host, work folder `OFFLOADS/gm-pqcap-20261207`, revision `316dc485d1f`, `systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0`, free disk 75 GiB; `PATH` includes the cargo bin folder)
| Gate | Command | Exit | Wall | Peak RSS (KiB) | Swap | Result |
|---|---|---:|---:|---:|---:|---|
| (a) default | `cargo +1.94.1 test --release --locked --offline --manifest-path crates/aspis-wallet/Cargo.toml --lib --bins --tests` | 0 | 5:12.68 | 661,468 | 0 | lib `90` passed, 0 failed, 3 ignored (was 89); relayer bin `1` passed (new); `quiet_panic` 1 passed |
| (a) quick | same plus `--features release-quick` | 0 | 0:34.56 | 439,828 | 0 | lib `90` passed, 0 failed, 3 ignored; relayer bin `1` passed; `quiet_panic` 1 passed |
| (b) relayer | `cargo +1.94.1 build --release --locked --offline --manifest-path crates/aspis-wallet/Cargo.toml --features release-quick --bin relayer` | 0 | 0:00.10 (up to date; its objects came from the quick test run) | 69,972 | 0 | `relayer` `01c13ba9bdfd3f5760250d9cfd3e1715ce9f20262b4d825d7a34e9822b9af4ed`, `1,371,984 B`. The plan's step 5 has no `--offline`; it is added here because the host is offline. |
| (d) `WrapD` | `recipe/emit.sh` from `archive wip/privacy/pv-release-src` (`4ce2c096c28`), `SRC_DIR` = the exported tree | 0 | 3:05.64 | 726,504 | 0 | LLBC `07d8bb95…`, `has_errors=False`; vs the committed `WrapD`: `0` code diffs; `14` `Source:` line shifts (`Funs` 4, `Types` 5, `FunsExternal_Template` 4, `TypesExternal_Template` 1), the same count as `PQ-PIN-RESULT.md`. `Funs` `7e63b176…`, `Types` `8de5ef11…`. The line shifts come from `prover.rs` line numbers in the pinned prover crate, not from this change. |
(`WrapD`'s own `Cargo.lock` check inside `emit.sh` passed.) The wrapper function lives in `crates/aspis-wallet/src/spend.rs` (`browser_prover`); the re-emission is the evidence that `relayer.rs` does not reach it.

## 6. Lock files and scope
- (c) `sha256` of all 9 `Cargo.lock` files in the tree identical before the runs, after the tests and builds, and after the emission (`LOCKS UNCHANGED`); they match the values in `PQ-PIN-RESULT.md` (e.g. `crates/aspis-wallet/Cargo.lock` `b409571f…`). No dependency added.
- `git diff --stat 1df69864c2b 316dc485d1f`: 4 files (`relayer.rs`, `bin/relayer.rs`, `demo_server.py`, `relay-cap-check.py`); nothing under `programs/` or `crates/aspis-core`, `aspis-statement`, `aspis-prover`, `aspis-pool`. The on-chain programs are not affected.
- Cargo target folders removed from the work folder; logs, scripts and the emitted `WrapD` kept.

## 7. Not done / residual
- The relayer binary and front server were not run against a live devnet (none sent). The reader test covers the byte limit; the full HTTP chain was not rerun.
- The frozen-manifest and the Pool/SBF gates were not rerun: no source in their closure changed.
