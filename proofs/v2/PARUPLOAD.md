# Parallel proof staging in `relayer_v2` (Client R14)

Client R14 restores parallel proof staging in `relayer_v2` and verifies the complete staged account bytes before submitting the verification and settlement transaction. Verification and settlement continue to execute in one Solana transaction against the unchanged [V2-PIN-7](V2-PIN-7.md) on-chain programs, and the wallet flow retains one approval per payment.

## Audit of V2 staging paths

Every V2 spend path routes proof staging through `relayer_v2`. The CLI wallet (`docs/v2-128/cli-wallet/src/main.rs`), the standalone wallet binary (`v2-browser-wallet/src/bin/wallet_v2.rs`), and the browser wallet (`v2-browser-wallet/web/flow-worker.js`) submit deposits directly as single transactions and send every spend proof as an `AS2REL01` payload to `POST /submit/async` on `relayer_v2`. None of those wallet paths writes to `aspis-upload` directly.

In `programs/aspis-upload/src/lib.rs`, the `WRITE` handler (`0x01`) copies the supplied slice directly into `data[offset..offset + bytes.len()]` after checking the `create_with_seed` address and the signer `base`. Because `aspis-upload` keeps no sequence counter or write-order state, out-of-order offset writes and idempotent retries of an identical chunk write the exact same bytes to the target slice.

Across the repository, `relayer_v2.rs` existed in three locations with the same sequential 19-write loop: the shipped `v2-wallet-service/src/bin/relayer_v2.rs` pinned in Client R12 and inherited by Client R13 (`7c72070e`), the hardened H1 to H4 service overlay under `docs/v2-128/hardenwire/service/src/bin/relayer_v2.rs` patched by `docs/v2-128/harden7/` (`d81980e6`), and the historical V2-PIN-5 source under `docs/v2-128/wallet/service/src/bin/relayer_v2.rs` (`2c638704`). Client R14 replaces the sequential loop in the shipped `v2-wallet-service/src/bin/relayer_v2.rs` through [pin22/v2_wallet14.py](pin22/v2_wallet14.py) and applies the matching parallel upload and batched status validation to the hardened H1 to H4 `harden7` service tree through [pin22/harden7_parupload.py](pin22/harden7_parupload.py). The historical PIN-5 and earlier pinned source trees stay untouched so their existing pin checkers continue to pass.

## Parallel staging algorithm

Each V2 payment stages a 66,220-byte blob (848-byte candidate afterstate followed by the 65,372-byte proof) in 19 chunks of up to 3,600 bytes. Stage 1 still funds the per-payment ephemeral session key `base_kp` and creates the upload and verifier checkpoint accounts in one transaction, after persisting the `0o600` recovery record `{base_pk}.base`.

In Stage 2, `stage_proof_parallel` replaces the sequential `send_v1_tx` loop with bounded concurrent dispatch, batched confirmation polling, selective retry, and full account read-back:

1. For each round (up to `UPLOAD_MAX_ROUNDS = 4`), `relayer_v2` fetches one recent confirmed blockhash and builds and signs all remaining unconfirmed chunk write transactions with `base_kp` against that blockhash. Because every chunk carries a distinct byte offset, every transaction in the batch has a distinct message and Ed25519 signature.
2. `relayer_v2` sends all prepared transactions concurrently across a bounded worker pool of at most `UPLOAD_MAX_CONCURRENCY = 19` threads, checking that every returned signature matches the locally computed payer signature.
3. `relayer_v2` polls `getSignatureStatuses` in a single batched RPC call for all in-flight signatures every 200 ms until every transaction confirms or the 25-second round timeout elapses. Each confirmed chunk is recorded once by its chunk index, offset, confirmed signature, and attempt number into the durable status journal (`BoardStore` under `recovery_directory/status/{id}.json`). Out-of-order confirmations are persisted in arrival order without duplicating or misattributing chunk indices.
4. If any chunk fails `sendTransaction`, fails on chain, or remains unconfirmed when the round timeout elapses, the next round fetches a fresh blockhash and rebuilds, signs, and resends only those unconfirmed chunks. Already confirmed chunks are never resent.
5. Once all 19 chunks confirm, `verify_staged_account` reads back the staging account via `getAccountInfo` (`confirmed`, base64) and verifies that the account exists, is owned by `aspis-upload`, has length 66,220 bytes, and matches the blob byte for byte (allowing up to 2 short read-back retries of 250 ms for load-balanced RPC lag). On any mismatch or exhausted retry bound, `relayer_v2` aborts before Stage 3 so the verify-and-settle transaction is never submitted, sets the job outcome to `"failed"`, and executes Stage 4 `cleanup_staging` to close both staging accounts and sweep remaining lamports back to the funding key.

In the hardened H1 to H4 `harden7` overlay, every RPC read and write of `stage_proof_parallel` routes through `QuorumRpc`: blockhash reads, batched `getSignatureStatuses` polls, and the full 66,220-byte `getAccountInfo` read-back require strict-majority provider agreement, while `sendTransaction` broadcasts to all providers and checks signature equality. The response schema check in `v2-wallet-service/src/hardened.rs` now validates batched `getSignatureStatuses` arrays of length 1 to 256, checking every row against the same slot and error schema. Stage 1 still obtains its funding signature from the isolated `signer_v2` Unix socket (H2), Stage 3 retains the hash-chained `TerminalJournal` and finality join (H3), and TLS plus per-IP rate limiting (H4) are unchanged.

## Tests and build-host receipts

All Rust tests and signed LiteSVM runs executed on `BUILD_HOST` in release mode inside capped user systemd scopes (`MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`, `-j2`). Every recorded quantity in the tables below is measured.

| Target | Result | Wall (s) | Peak RSS (KiB) | Swaps |
|---|---|---:|---:|---:|
| Client R14 `cargo test --release -p v2-wallet-service` | 35 passed, 0 failed (13 lib, 4 keeper, 18 relayer) | 89.49 | 547,736 | 0 |
| Client R14 `relayer_v2` release build (Registry V2) | exit 0 | 2.22 | 289,760 | 0 |
| Client R14 `relayer_v2` release build (Registry V1 devnet) | exit 0 | 2.19 | 290,220 | 0 |
| Hardened H1 to H4 `cargo test --release -p v2-wallet-service` | 59 passed, 0 failed (32 lib, 4 keeper, 23 relayer) | 10.11 | 354,160 | 0 |
| Hardened H1 to H4 service binaries (`--bins`) | exit 0 | 5.86 | 331,672 | 0 |
| Live signed LiteSVM suite ([test_parupload_litesvm.py](pin22/test_parupload_litesvm.py)) | 5/5 scenarios passed | 72.77 | 105,628 | 0 |
| Local `pin_check22.sh` and `pin_check21.sh` | 8/8 and full PIN-7 checks passed | - | - | - |

The new unit tests in `parallel_upload_tests` (in both Client R14 and hardened H1 to H4 `relayer_v2.rs`) verify transaction wire decoding, Ed25519 signatures, single-blockhash signing, concurrent dispatch, scrambled three-wave out-of-order confirmation with durable `BoardStore` reload, selective retry of one silently dropped chunk and one send-error chunk against a fresh blockhash (20 total sends), read-back detection of a single flipped byte at offset 39,642, and bounded retry exhaustion. In the hardened H1 to H4 suite, `parallel_upload_through_quorum_checks_agreement_and_readback` also verifies clean parallel staging and corrupted read-back rejection through a two-provider `QuorumRpc` cluster.

The live signed LiteSVM suite ran the compiled Client R14 `relayer_v2` binary and `cli_wallet_v2` against `v2-litesvm-rpc` loaded with the pinned V2-PIN-7 ELFs (`6e7e3627` Pool, `2c304c5d` Verifier, `0ff3ed91` Registry, `cd59a36c` Upload) behind a fault-injecting proxy ([pin22/evidence/litesvm_parupload.json](pin22/evidence/litesvm_parupload.json)):

| LiteSVM scenario | Outcome | Upload sends | Peak concurrency | Staging (s) | Verify CU | Notes |
|---|---|---:|---:|---:|---:|---|
| SOL transfer, out-of-order confirmation | settled | 19 | 11 | 1.86 | 1,247,309 | Chunk 12 confirmed first, chunk 5 last; 19/19 chunks in journal |
| SOL transfer, corrupted chunk 11 read-back | failed (aborted) | 19 | - | - | - | Detected offset 39,617; 0 verify sends; closed and swept 478,098,200 lamports; 0 `.base` orphans |
| SOL withdrawal, chunk 7 dropped on round 1 | settled | 20 | - | 26.64 | 1,248,162 | Only chunk 7 resent (`attempt = 2`); all other 18 chunks `attempt = 1` |
| SPL transfer, clean parallel | settled | 19 | 11 | 1.37 | 1,256,858 | 19/19 chunks confirmed in round 1 |
| SPL withdrawal, clean parallel | settled | 19 | 17 | 1.21 | 1,265,965 | 19/19 chunks confirmed in round 1 |

## Live devnet benchmark against V2-PIN-7 pools

Using [pin22/devnet_parupload_bench.py](pin22/devnet_parupload_bench.py), I measured four payments (SOL and bump-241 SPL, private transfer and withdrawal, fee 37) through the compiled Client R14 `relayer_v2` (with the two-line Registry V1 devnet overlay [pin22/relayer_registry_v1.py](pin22/relayer_registry_v1.py)), `cli_wallet_v2`, `cosigner_v2`, and `keeper_v2` against the live V2-PIN-7 devnet pools from [DEVNET7.md](DEVNET7.md). Traffic routed through `browserdevnet/rpc_throttle.py` (50 ms base spacing) to the public devnet endpoint. All figures below are measured on devnet ([pin22/evidence/devnet_parupload.json](pin22/evidence/devnet_parupload.json)); the baseline column is taken from [DEVNET7.md](DEVNET7.md) (helper sequential staging 43.4 to 54.0 s, mean 50.9 s; CLI wallet total wall time 91.0 to 114.9 s, mean 103.9 s).

| Pool | Payment | Fee | Upload + read-back (s) | Staging Stage 1+2 (s) | CLI approval-to-settled (s) | DEVNET7 CLI wall (s) | Settlement CU | Headroom to 1,300,000 | Out-of-order confirmed | Settlement transaction |
|---|---|---:|---:|---:|---:|---:|---:|---:|---|---|
| SOL | transfer | 37 | 23.48 | 24.63 | 43.05 | 103.2 | 1,243,616 | 56,384 | yes | [`5h2RE2sA…`](https://explorer.solana.com/tx/5h2RE2sACDPuJQ8hWMGmM3VVaJdj6U4w2d7ooUxVQXbi8u3MyQM8Jv1MTbyjKscjMqsCsMzwGVJ89z1itdd9Pgoo?cluster=devnet) |
| SOL | withdrawal | 37 | 2.45 | 3.39 | 31.88 | 102.2 | 1,241,723 | 58,277 | yes | [`z4bPBu5p…`](https://explorer.solana.com/tx/z4bPBu5pD9e47bFXCUUjaYbeDQzsPoPr56pZdEiEJEqoZJ8Tq5PrJ3zo3PXPZU9wzcZP7qgfQds5wkgWviXshUz?cluster=devnet) |
| SPL (bump 241) | transfer | 37 | 12.72 | 13.85 | 32.20 | 91.0 | 1,247,743 | 52,257 | yes | [`52Pt97xY…`](https://explorer.solana.com/tx/52Pt97xYGFvpb28mhnUJCMxhu9uFoFKNucv8whvo3Jov3bXPENFEZyQksEXJTC6K1Pd7RtzzvCRqsxgMVDgjy6sz?cluster=devnet) |
| SPL (bump 241) | withdrawal | 37 | 22.56 | 23.77 | 42.13 | 113.2 | 1,255,709 | 44,291 | yes | [`4agseLB1…`](https://explorer.solana.com/tx/4agseLB1qXUs8juiawDPwqEoc1JBmPdb7W78fSLJ5gggqPLbHxHSxMkcBKdhNywsN4vHk4eENR7ctHxa6TiD3d6j?cluster=devnet) |

Every payment settled on the first attempt (`max_chunk_attempt = 1`, 19/19 chunks confirmed, exact recipient and fee-payout deltas, peak 1,255,709 CU on the bump-241 SPL withdrawal). Out-of-order chunk confirmation occurred on all four live devnet payments. On the SOL withdrawal, where the public devnet endpoint did not throttle the burst, Stage 2 parallel upload plus 66,220-byte read-back completed in 2.45 s and total Stage 1 plus Stage 2 staging completed in 3.39 s (a 15.0× reduction against the 50.9 s DEVNET7 sequential mean). Across all four payments, including 32 public-endpoint HTTP 429 backoffs logged by `rpc_throttle.py` (out of 640 requests total), mean staging time dropped from 50.9 s to 16.41 s, and mean CLI approval-to-settled time (including ~5.85 s proving, keeper checkpointing, and finalized settlement confirmation) dropped from 103.9 s to 37.31 s.

After the four payments, all temporary SPL token accounts were burned and closed and all throwaway SOL keys were swept back to the devnet payer (`11,766,505,047` lamports before, `11,754,678,847` lamports after; net spend `11,826,200` lamports or `0.011826 SOL`, covering 6,000,000 lamports of residual SOL vault principal, four nullifier markers, checkpoints, and transaction fees). Post-run `getProgramAccounts` queries on both the Upload (`6PYiup2nQ8CoYtRSYwzev4YX2t1n9ZY3wXEC7VYZx7Kk`) and Verifier (`nGUzAoXos9Vg7z8JaRkGDq6wqSMv7eruqNW663QxECB`) programs confirmed zero open staging accounts.

## Client R14 pin record and unaffected proofs

`v2-wallet-service/src/bin/relayer_v2.rs` is part of the Client R13 manifest (inherited from `pin18/pin18-client-r12.sha256` at `7c72070e50a505307c0823fc1c6e0e5a39742cef55db485a3b6d312808d01739` and checked by `pin20/pin_check20.sh` and `pin21/check.py`). Client R14 records the updated file under `docs/v2-128/pin22/`:

| Artefact | Pre-image SHA-256 | Post-image SHA-256 |
|---|---|---|
| Client R14 `v2-wallet-service/src/bin/relayer_v2.rs` | `7c72070e50a505307c0823fc1c6e0e5a39742cef55db485a3b6d312808d01739` | `934791848ab8731efe265ba48e6857bf0ca561eccb8a8700af9060f6c8b04204` |
| Hardened H1 to H4 `v2-wallet-service/src/bin/relayer_v2.rs` | `d81980e62927b89b4e5e556726be3d3d2594ad10baba2e8793cb738af6b697a0` | `1e585643fa1648c53b4d96cb8fdb50d050fcc60d65f231832b7996b1a39e1ee4` |
| Hardened H1 to H4 `v2-wallet-service/src/hardened.rs` | `81d763a9d025af77dc0eafb103cdb61704930c3aa6be0917198e3366be0022eb` | `e8dd3c2f3134800c2a53c0199856af870bc68eca6340635614d6ec144c872d5e` |

No on-chain program (`programs/`), no shared cryptographic crate (`crates/`), no file of the 419-file client-proof closure (`xclient6/closure-sources6.sha256`), and no browser wallet or WASM file (`WASM_INTEGRITY` `sha256-txfvMEmew0faQuxxs4T7m4ppXLzwyHhIb8C2rVtpUS8=`) changes in Client R14. The V2-PIN-7 on-chain ELFs, the Aeneas translations (`25c09b9f` Pool, `34321ed9` Verifier, `16506334` Prover), the `closeout7` single-submission and general Pool theorems, and the browser wrapper correspondence proofs (`Rel2RelBrowserV4.lean`, `Split13.lean`) cover on-chain programs, prover/statement crates, and the `AS2REL01` body framing rather than relayer upload scheduling, so all of those proofs carry over unchanged without re-extraction or Lean recompilation.

## Reproduction and provenance

Branch `v2-128-parupload`, base Rust commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc`. From the repository root, run `bash docs/v2-128/pin22/pin_check22.sh .` to verify Client R13 (`pin_check20.sh`), apply Client R14 (`pin22/v2_wallet14.py`) on a disposable tree, confirm byte-identity of `programs/`, `crates/`, `v2-browser-wallet/`, `docs/v2-128/cli-wallet/`, `Cargo.toml`, `Cargo.lock`, and the 419-file client-proof closure, compose PIN-7 master v5 (`vaultbump/client.py`), and verify the hardened H1 to H4 overlay (`harden7/overlay.py` followed by `pin22/harden7_parupload.py`). All build-host target directories created during this work were deleted after testing while all devnet run keys and binaries were retained.
