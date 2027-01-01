# Client R18: the `aspis-pay` library and a thin `cli_wallet_v2`

Client R18 moves the wallet logic of `cli_wallet_v2` into the library crate `crates/aspis-pay` and rebuilds the command-line wallet as a binary over that library. It sits on V2-PIN-9 and Client R17 (main `0313798f83b`). No program, no translated crate and no translation input changed; the browser wallet, relayer and wallet service are byte-identical to R17.

## What moved where

| R17 file (SHA-256) | R18 location |
|---|---|
| `cli-wallet/src/main.rs` (`7d82da68…7e28b0`, 6,034 lines) | Identity and key tree, scanning, deposits, payment preparation and proving, relayer, Kora and self-submission, split payments, history, disclosure: `crates/aspis-pay/src/engine.rs`. JSON-RPC over a `curl` subprocess and a raw `TcpStream` pool: `crates/aspis-pay/src/transport.rs` (`HttpTransport`, `UreqTransport`) behind the engine's RPC client. Unit tests (split planning, relayer lists, submission resolution): `crates/aspis-pay/src/engine/tests.rs`. Argument parsing, key/passphrase/list file reading, phrase confirmation on stdin, split approval prompt, `--keeper` subprocess and printing stay in the binary: `cli-wallet/src/main.rs`. |
| `cli-wallet/src/store.rs` (`4e521965…86664e`, 893 lines) | `crates/aspis-pay/src/store.rs`: `Store` trait, `FileStore`, `MemoryStore`, identity and witness-store sealing (formats unchanged: `ASID` v1, `ASW3` v1), durable nonce log. The file is removed from `cli-wallet`. |
| `cli-wallet/Cargo.toml` (`f64263a7…2dd2851`) | `e3933b8b…90e9c`: depends on `aspis-pay` (features `blocking`; `test-crash-hooks` maps to `aspis-pay/test-hooks`). |
| `cli-wallet/Cargo.lock` (`c71e1dc4…1c1815`) | `fd865c8d…49c4f`. No package version present in the R17 lock changed; added: `aspis-pay`, `ureq`, `ureq-proto`, `rustls`, `rustls-webpki`, `rustls-pki-types`, `ring`, `webpki-roots`, `untrusted`, `http`, `httparse`, `bytes`, `percent-encoding`, `utf8-zero`, `base64 0.23`, and target-specific `windows-*`. |

New library modules: `wallet.rs` (typed async API, `WalletBuilder`, options, result types), `blocking.rs`, `signer.rs` (`Signer`, `Keypair`), `cluster.rs` (`Cluster::{Devnet, Edgenet, Custom}`, deployments, default relayers), `events.rs`, `error.rs` (one `Error` enum), `ctx.rs`, `history.rs`. Every R18 source hash is in [proofs/v2/r18/r18-sources.sha256](../proofs/v2/r18/r18-sources.sha256) (37 files: the 15 unchanged non-CLI R17 files, three `cli-wallet` files, and `crates/aspis-pay` manifests, sources, examples and packaging script); the new `cli-wallet/src/main.rs` is `46f5593f…6a9e`, `engine.rs` `c4c906f5…28ce`.

## Proved code and translation inputs

- `proofs/v2/relocate/closure-sources-main.sha256`: all 419 files equal. That list covers the root `Cargo.toml` and every file of `crates/aspis-core` (91), `crates/aspis-prover` (101), `crates/aspis-r1-cost-probe` (125) and `crates/aspis-statement` (101). It does not cover `Cargo.lock`, the three `crates/aspis-trace-writers` crates, `glue_gen.rs`, `programs/` or `history/`.
- Those are covered by `git diff --quiet 0313798f83b -- programs history xtask .cargo Cargo.toml Cargo.lock` (no difference) and by the fact that the only change under `crates/` is the new `crates/aspis-pay`. `aspis-pay` and `cli-wallet` are standalone workspaces with their own lock files, so the root `Cargo.lock` that the translated builds use is unchanged.
- No moved code was inside a translation's extraction set: the translations build `programs/r1-cost-probe`, `crates/aspis-r1-cost-probe`, `programs/aspis-pool` and their local dependencies (`docs/R17-TRANSLATION-CHECK.md` on archive branch `r17-translation-check`).
- Packaging for crates.io (`crates/aspis-pay/packaging/stage.py`) copies sources byte-for-byte, re-hashes every staged file against the repository and the closure list, and writes generated publish manifests beside them; repository manifests are not edited.

## Behaviour changes

1. **Relayer fee cap.** Automatic selection skips relayers whose fee exceeds the cap (default 50 units, `SpendSettings::max_fee`, CLI `--max-fee`; an explicit `--expect-fee` raises it). If every responsive relayer is above the cap, a withdrawal, or a transfer without a fallback payer, fails with `Error::RelayerFeeAboveCap { cheapest, cap }`; a transfer with a fallback payer self-submits and says so.
2. **Destination-pays check.** After a destination-pays withdrawal of native SOL, the destination's balance change must equal the credited amount minus the fees it paid in the session funding and sweep transactions, read from those transactions (exact match). Only if those transactions cannot be read does the R17 bound apply: within 5,000,000 lamports below the credited amount, never above. Both sides are unit-tested.
3. **Session key persisted.** For self-submission the per-payment session key is sealed (with the wallet's change key, AAD `aspis:v2:session-keys:v1:{owner}:{pool}:{mint}`) into the store as `session-keys.enc` before it is funded, swept back to its funder after settlement, and swept on the next sync if the process died in between.
4. **Checkpoints.** R17 refused to pay while any lane of the pool had notes newer than the latest checkpoint ("lanes have uncheckpointed deposits"), whoever owned them. The protocol requires less: the Pool's terminal check (`programs/aspis-pool/src/pair_forest_w24.rs`, `check_inputs_identity_w24`) requires only that the checkpoint account's sequence equals the request's checkpoint sequence and anchor sequence and that its root equals the anchor root. The proof opens the input note against that root. A checkpoint stores each lane's sequence, and a lane's sequence is its leaf count (`next_leaf_index`); every Pool event appends one pair leaf to one lane. R18 therefore builds the anchor forest from each lane's first `lane_sequences[lane]` events (`anchor_events_at`), while the live forest (used for the output lane's append and the binding's `live_seq`) still uses every event. A payment waits only until the latest checkpoint covers its own input note. The wait is a poll with backoff (library default 60 s, `Event::CheckpointWaiting`; CLI default 0 s, `--checkpoint-wait N`), after which it fails with `Error::CheckpointPending`. `CheckpointPolicy::payer` (CLI `--checkpoint-payer KEY`) sends the permissionless `AS2C` itself; a checkpoint landed first by anyone else counts as success. Live run 2 in the evidence below settled a payment while one newer note was not yet checkpointed.
5. **History.** R17's `history` failed for split-key wallets (every wallet created by `--mode random` since PIN-8, and every restore of one) with "this account has no spend-visibility key", because those wallets write no spend tags. R18 links each on-chain spend to the wallet's own note by nullifier, so a wallet restored from its phrase lists its outgoing payments from chain data alone (live run: restored wallet shows the 25-unit transfer, amount, fee and change). The payee's `aspis1` address is shown only when it is in the local sent log or in the `payees` list.
6. **Deposits** do not checkpoint by default (`DepositOptions::checkpoint`, CLI `--checkpoint`); with it set, the deposit's payer checkpoints if needed. R17's CLI deposit did not checkpoint either.
7. **Watch-only and linkage refusals** happen before any network call (`Error::WatchOnly`, `Error::LinkageNotAcknowledged`), with the R17 messages.
8. **Transport.** HTTPS through `ureq` 3 with rustls (ring provider, webpki roots) instead of `curl`; redirects are not followed; response bodies are capped at 64 MiB; transport errors never contain the URL.

## Validation

| Check | Result |
|---|---|
| `bash proofs/v2/pin_check_r18.sh .` (replaces `pin_check_r17.sh`) | 12 passed, 0 failed |
| `bash proofs/v2/pin_check_main.sh .` (calls `pin_check9.sh` and `pin_check_r18.sh`; `main-files.sha256` refreshed for `cli-wallet/` and `crates/aspis-pay/` rows only, by `proofs/v2/r18/make_r18_manifests.py`) | 9 passed, 0 failed |
| CLI unit tests: 17 before (R17 `cli-wallet`), now in `aspis-pay` with the new tests | 17 passed before; 42 passed after (`cargo test --release --features blocking,test-hooks`), 19 doc tests |
| Signed LiteSVM lifecycle with the V2-PIN-9 ELFs (`proofs/v2/r18/test_wallet_litesvm_pin9.py`: the PIN-8 runner with the PIN-9 verifier hash; `run_cli_litesvm_r18.sh`), R17 and R18 binaries on the build host | both passed with identical balances (Alice 226, Bob 23), FVK/IVK results and phrase and Solflare-password restores; verify CU 1,157,905–1,164,839 ([evidence](../proofs/v2/r18/evidence/)) |
| Live devnet, two runs from a Cargo project outside the repository using the packaged crates | [crates/aspis-pay/evidence/devnet-r18-20261231.json](../crates/aspis-pay/evidence/devnet-r18-20261231.json) |
| `cargo package --workspace` / `cargo publish --workspace --dry-run` of the 11 staged crates | all packaged and verified; dry-run upload aborted as intended |

The R17 Python suites `cli-wallet/test_cli_*.py` assert V2-PIN-6 ELF hashes and were not run against PIN-9 for R17 either; the PIN-9 lifecycle runner above is the current CLI regression.

## Not changed by R18

Edgenet: the library builds Ed25519 legacy/v0 and Transaction V1 transactions only; Edgenet's ML-DSA-44 Solana v2 transactions are built by the browser wallet. `Cluster::Edgenet` offers offline operations and returns `Error::Unsupported` for network operations.

The client build links `aspis-prover` with its `insecure-spend-fixture` feature, enabled through `aspis-r1-cost-probe`'s `prover` feature (as in R17). The feature adds deterministic fixture constructors; no wallet code calls them.
