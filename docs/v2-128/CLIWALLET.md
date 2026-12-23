# Aspis V2 encrypted Rust CLI wallet (`C13`)

This document records the standalone width-24 Rust command-line wallet in [`cli-wallet/`](cli-wallet/), closing the client gap in parity row `C13` of [PARITY2.md](PARITY2.md) and Section 5 of [WALLET-PARITY.md](WALLET-PARITY.md) without editing any translated or pinned source file. The new binary (`cli_wallet_v2`) builds as an isolated Cargo workspace crate that links directly against `v2-browser-wallet`, `aspis-pool`, `aspis-pq-notes`, `aspis-prover`, `aspis-r1-cost-probe`, `aspis-statement`, and `aspis-core`, so `docs/v2-128/pin_check5.sh` and `docs/v2-128/pin_check15.sh` both continue to pass unchanged.

Target not yet established for the complete Aspis V2 objective of more than 128 bits of classical attack-work security without grinding, together with proof verification and Pool settlement in one Solana transaction within 1,300,000 compute units (CU) after proof staging. The work reported here completes the encrypted command-line wallet and durable nonce-reservation path on `V2-PIN-5` and does not alter any on-chain program, proof format, or formal theorem. Remaining formal and deployment obligations are recorded in [V2-PIN-5.md](V2-PIN-5.md) and [PARITY2.md](PARITY2.md).

All quantities below are labelled **measured** (observed from release compilation, unit tests, or signed LiteSVM 0.16.0 runs on `BUILD_HOST` inside `MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0` cgroup scopes with `-j3`, `--offline`, and zero swap) or **proved** (established by source inspection).

## What changed relative to `wallet_v2`

An earlier command-line binary already sat at `v2-browser-wallet/src/bin/wallet_v2.rs` and is frozen inside `docs/v2-128/pin15/folded-client.sha256`. That earlier binary wrote `identity.json` in plaintext (containing `nullifier_key`, `change_key`, and `xwing_seed`), wrote `witness-store.bin` (`ASW2` v1) as plaintext JSON protected only by a SHA-256 checksum, and appended 64-byte `(stmt_hash, seed)` entries directly to `nonces.bin` without a two-phase intent log or per-record checksum. It also had no fee-0 LiteSVM matrix coverage and no crash-recovery test.

The standalone crate at [`cli-wallet/`](cli-wallet/) (`aspis-cli-wallet-v2`) keeps `v2-browser-wallet/src/bin/wallet_v2.rs` untouched and adds three concrete improvements matching V1's `crates/aspis-pool-wallet-v1` and the browser wallet's client proofs (**proved** by source inspection):

1. **Authenticated encryption at rest (`identity.enc` and `witness-store.enc`).** Both files call `v2_browser_wallet::envelope_v2::opfs_seal_bytes` and `opfs_open_bytes` directly, reusing the browser wallet's exact `ASOP` v1 envelope: a fresh 12-byte random nonce from `getrandom::fill`, `kdf_salt = SHA-256("aspis:v2:opfs-cache:kdf-salt:v1" || nonce)`, `HKDF-SHA256` with info `"aspis:v2:opfs-cache:aead-key:v1"`, and `ChaCha20-Poly1305` with domain-separated associated data. For `identity.enc` (`ASID` v1), the caller unlocks with a passphrase (via `--passphrase-file` or `--passphrase-env`, stretched through RFC 8018 PBKDF2-HMAC-SHA256 with a 32-byte random salt, default `200,000` rounds, and enforced bounds `[100,000, 5,000,000]`) or with a `0o600` 32-byte non-zero raw store-key file (`--store-key-file`, matching V1's `NoteStoreCipherV1::from_key_bytes` rule). For `witness-store.enc` (`ASW3` v1), the AEAD key derives from the wallet's `change_key`, and the associated data binds `(owner_hex, pool, mint)` so transplanting a ciphertext across wallets, pools, or mints fails authentication. Individual `pending_changes` entries remain additionally sealed under `chg:<input_cm>`. No plaintext secret key, note salt, commitment, nullifier, or event history touches disk.
2. **Atomic writes and strict file permissions.** The store directory is created with mode `0o700`, and every store file (`identity.enc`, `witness-store.enc`, `nonces.v2.bin`, and `nonces.pending`) is maintained at mode `0o600` under an exclusive POSIX `flock`. Replacements write a `0o600` sibling temporary file, call `sync_all`, rename over the target, and call `sync_all` on the parent directory. Group-readable or world-readable passphrase files and store-key files are rejected before reading.
3. **Browser-compatible two-phase intent-logged nonce store (`nonces.v2.bin` + `nonces.pending`).** `DurableNonceStore` in [`cli-wallet/src/store.rs`](cli-wallet/src/store.rs) implements the exact 80-byte record layout (`stmt_hash(32) || seed(32) || index_le(8) || sha256(0..72)[0..8]`) used by `v2-browser-wallet/web/nonce.js` and modelled by `V2.ClientProof.Store.DurableStorage` (`docs/v2-128/clientproof2/Durable.lean`). Every reservation checks for duplicates in memory, writes and `fsync`s the 80-byte record to `nonces.pending`, writes and `fsync`s the record at `index * 80` in `nonces.v2.bin`, and truncates and `fsync`s `nonces.pending` to zero bytes. On reopen, any surviving 80-byte `nonces.pending` intent is validated and replayed idempotently (covering both an unwritten tail and a torn partial tail), while conflicting intents, invalid checksums, wrong indices, and duplicate records fail closed without mutating the log. If an I/O error occurs during reservation, the handle marks itself failed so the prover receives `false` and returns `Entropy` before attempting to prove.

The CLI supports `init`, `address`, `balance`, `scan`, `deposit`, `transfer`, `withdraw`, `nonce-status`, and `rekey` for both native SOL and legacy SPL pools, reading `--rpc @path` without printing the endpoint, any secret key, any passphrase, or any proving seed. Optional crash-injection hooks (`ASPIS_CLI_TEST_CRASH_POINT`, `test-try-reserve`, and `test-crash-intent`) sit exclusively behind the disabled-by-default `test-crash-hooks` Cargo feature.

## Built artefacts and measured test results

All builds and tests ran on `BUILD_HOST` with `rustc 1.94.1`, `--release`, `--offline`, `-j3`, and `RUSTFLAGS` remapping `$HOME` to `BUILD_HOME` and the source tree to `/aspis-v2`. Each step ran inside `systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0` with zero swap.

| Artefact or suite | Result | Wall time | Peak RSS | Swaps |
|---|---|---:|---:|---:|
| `cli_wallet_v2` (release, no crash hooks) | `3,089,064` B, SHA-256 `bbf60c7ccc41a50155cac9114b1c517c46c02a79d3f2dfe9b733fbc5f6a5495f` | `4.25` s | `327,804` KiB | `0` |
| `cli_wallet_v2-crash` (`--features test-crash-hooks`) | `3,097,960` B, SHA-256 `4e85aa25feb3591500659de01693e6127a1e246ffdec05eeef0810329301dbe6` | `5.14` s | `330,268` KiB | `0` |
| Unit tests (`aspis-cli-wallet-v2`, release build + run) | `5/5` PASS (`0.16` s test exec) | `1:46.50` | `568,112` KiB | `0` |
| [`test_cli_wallet_matrix.py`](cli-wallet/test_cli_wallet_matrix.py) ([evidence](cli-wallet/cli-wallet-evidence.json)) | PASS (8/8 matrix, 9/9 encryption, 4/4 crash, 3/3 negative) | `1:29.92` | `42,988` KiB | `0` |

A `strings` audit of the production `cli_wallet_v2` binary returned `0` occurrences of `/home/`, `0` of `BUILD_USER`, `0` of the workspace directory name, `0` of the build-host address, and `0` of `ASPIS_CLI_TEST_CRASH_POINT` (**measured**).

### Eight-payment signed LiteSVM matrix (measured)

Every transaction ran against the four pinned `V2-PIN-5` sBPF v3 ELFs (`aspis_pool.so` `48502802...`, `aspis_r1_cost_probe_program.so` `72256713...`, `aspis_registry.so` `c0327271...`, and `aspis_upload.so` `aea11f3e...`) with signature verification enabled, a strict `1,299,999`-CU budget, and a `262,144`-byte heap. Each private payment produced a `65,372`-byte proof on attempt `0` and settled with verification in one atomic `[ASC8, ASQ2]` transaction. Deposits measured `738,545` CU (`0.211` s) for direct SOL and `745,594` CU (`0.249` s) for sponsored two-signer SPL via `cosigner_v2`.

| Asset | Kind | Fee | Amount | Proof (s) | Wall (s) | On-chain CU | Headroom below `1,299,999` |
|---|---|---:|---:|---:|---:|---:|---:|
| SOL | transfer | `37` | `500` | `7.018` | `8.562` | `1,246,914` | `53,085` |
| SOL | transfer | `0` | `400` | `6.657` | `8.282` | `1,242,396` | `57,603` |
| SOL | withdrawal | `37` | `200` | `8.444` | `10.104` | `1,247,658` | `52,341` |
| SOL | withdrawal | `0` | `150` | `8.549` | `10.213` | `1,241,809` | `58,190` |
| SPL | transfer | `37` | `500` | `8.189` | `9.824` | `1,255,901` | `44,098` |
| SPL | transfer | `0` | `400` | `7.030` | `8.675` | `1,239,121` | `60,878` |
| SPL | withdrawal | `37` | `200` | `8.130` | `9.789` | `1,264,560` | `35,439` |
| SPL | withdrawal | `0` | `150` | `7.406` | `9.059` | `1,249,633` | `50,366` |

Both pool vaults reconciled identically after all eight payments (`1,584,890,880` lamports for SOL including the `890,880`-lamport rent minimum, and `1,584,000` raw units for SPL), with Wallet A holding `1,063` units and Wallet B holding `513` units on each pool.

### Encryption, permission, and crash-recovery checks (measured)

All nine encryption and permission checks passed in LiteSVM end-to-end execution: directory mode `0o700` and file modes `0o600`, zero plaintext occurrences of secret keys or note metadata inside `identity.enc` and `witness-store.enc`, rejection of a `0o644` passphrase file, rejection of a wrong passphrase without file mutation, rejection of single-bit flips in header, version, nonce, ciphertext, and tag bytes, rejection of bad magic and truncation, rejection of a cross-wallet `witness-store.enc` transplant, `rekey` rotation (old passphrase rejected, new passphrase reading exact balance `513`), and `--store-key-file` mode (rejecting an all-zero key and a passphrase-mode mismatch).

All four crash-recovery checks passed: sending `SIGKILL` (`-9`) to `cli_wallet_v2-crash` after durable nonce reservation and before relayer submission (`6.681` s wall) left a valid checksummed 80-byte record in `nonces.v2.bin` and a zero-byte `nonces.pending`, the restarted wallet refused reuse of that exact `(stmt_hash, seed)`, and retrying the payment committed a fresh seed and settled on chain; sending `SIGKILL` (`-9`) after writing `nonces.pending` and before writing `nonces.v2.bin` left an 80-byte intent that `nonce-status` replayed idempotently (`recovered_intent = true`, `pending_bytes = 0`) and refused to reuse; a synthetic torn 40-byte log tail beside a surviving 80-byte intent was repaired cleanly and refused reuse; and a conflicting intent against a committed record failed closed without mutating `nonces.v2.bin`. Pool-vault and fee-payout withdrawal destinations were rejected, and all stdout and stderr outputs had zero leaks of `rpc_url`, passphrases, secret keys, or proving seeds.

## What remains

`cli_wallet_v2` completes the encrypted command-line wallet, note store, and durable nonce-log requirements of row `C13` against local signed LiteSVM. Items outside this change remain open: uniting `aspis-cli-wallet-v2` into the root Cargo workspace if desired once the current client pin rotates, adding an interactive TTY passphrase prompt alongside `--passphrase-file` and `--passphrase-env`, retiring the older plaintext `v2-browser-wallet/src/bin/wallet_v2.rs` binary on a future client pin, and completing the formal proof, devnet, and production-operations items tracked in [PARITY2.md](PARITY2.md).

## Where this comes from

Added [`cli-wallet/Cargo.toml`](cli-wallet/Cargo.toml), [`cli-wallet/Cargo.lock`](cli-wallet/Cargo.lock), [`cli-wallet/src/store.rs`](cli-wallet/src/store.rs), [`cli-wallet/src/main.rs`](cli-wallet/src/main.rs), [`cli-wallet/test_cli_wallet_matrix.py`](cli-wallet/test_cli_wallet_matrix.py), and [`cli-wallet/cli-wallet-evidence.json`](cli-wallet/cli-wallet-evidence.json) on branch `v2-128-cliwallet` over `V2-PIN-5R9` (`6d54f82d008`, base commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc`). No translated or pinned file was modified. Build-host scratch targets and test workspaces were deleted after recording the measured receipts.
