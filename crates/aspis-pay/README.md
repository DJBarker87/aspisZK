# aspis-pay

Rust library for private payments in the Aspis V2 pool on Solana (V2-PIN-9 programs). It creates and restores wallets, scans the pool, deposits SOL or SPL tokens, pays other Aspis addresses privately (splitting across notes when one note is too small), withdraws to any Solana address, rebuilds history and exports viewing keys. Proofs are generated locally; settlement goes through a relayer, a Kora gateway or the caller's own fee payer. The command-line wallet `cli_wallet_v2` is a thin binary over this crate (client release R18, [docs/ASPIS-PAY-R18.md](../../docs/ASPIS-PAY-R18.md)).

## Install

```toml
[dependencies]
aspis-pay = "0.1"
```

The crate and its ten Aspis dependencies are not on crates.io yet. `packaging/stage.py` stages them as publishable packages (sources byte-identical to the repository); the publish order is listed under [Publishing](#publishing). Until then, depend on the repository path `crates/aspis-pay`.

## Quick start

```rust
use aspis_pay::*;

fn main() -> Result<()> {
    let payer = Keypair::from_file("payer.json".as_ref())?; // funded devnet key
    block_on(async {
        let (alice, _created) = Wallet::builder() // _created.backup_phrase: show once
            .cluster(Cluster::Devnet, Asset::Sol)
            .rpc_url("https://api.devnet.solana.com")
            .file_store("alice-wallet")? // or .memory_store(): nothing on disk
            .unlock(Unlock::passphrase("correct horse battery staple")?)
            .create(SeedMode::Random)
            .await?;
        alice.deposit(&payer, DepositOptions::units(60)).await?; // 0.06 SOL
        alice.pay("aspis1...", 25, PayOptions::default()).await?; // waits for the keeper's checkpoint
        alice.withdraw("<solana address>", 10, WithdrawOptions::default()).await?; // via relayer
        println!("{} units left", alice.balance().await?.units(1));
        Ok(())
    })
}
```

Runnable examples: `examples/quickstart.rs` (offline wallet, optional `--sync`) and `examples/devnet_e2e.rs` (the live run recorded below).

## Feature flags

| Flag | Default | Effect |
|---|---|---|
| `ureq-transport` | on | `transport::UreqTransport`: blocking HTTPS with `ureq` 3, rustls and the `ring` provider, webpki roots. Without it, supply your own `HttpTransport`. |
| `blocking` | off | `blocking::Wallet`: the same calls, returning results instead of futures. |
| `test-hooks` | off | Crash and failure injection used by the CLI's recovery tests. |

## API

| Item | Purpose |
|---|---|
| `Wallet::builder()` → `WalletBuilder` | `cluster`, `deployment`, `rpc_url`, `transport`, `store` / `file_store` / `memory_store`, `unlock`, `kdf_rounds`, `on_event`; then `create(SeedMode)` or `open()` |
| `SeedMode` | `Random`, `RandomConfirmed(callback)`, `Phrase`, `WalletPassword { signer, password }`, `SignatureOnly` (retired mode), `ViewingKey` (watch-only) |
| `info`, `address(i)`, `new_address`, `issue_address` | receiving addresses (`aspis1...`) |
| `sync`, `balance` | scan the pool; balance and notes |
| `deposit(&signer, DepositOptions)`, `deposit_with` | SOL or SPL deposit; any `Signer` pays |
| `pay(to, units, PayOptions)` | private transfer; `Submission::{Automatic, Relayers, Kora, SelfSubmit}`; splitting under `SplitPolicy` |
| `withdraw(dest, units, WithdrawOptions)` | `WithdrawMode::Automatic` (default), `Relayers`, `Kora`, `DestinationPays(signer)`, `PayFromWallet { payer, acknowledge_linkage }` |
| `checkpoint(CheckpointPolicy)` | bring the pool checkpoint up to date; `CheckpointPolicy::checkpoint_if_needed(payer)` |
| `split_status`, `resume_split`, `abandon_split` | unfinished split payments |
| `history(HistoryOptions)` | incoming and outgoing history (restored wallets included) |
| `export_incoming_viewing_key`, `export_full_viewing_key` | `aspisivk2:` / `aspisfvk2:` keys (`ViewingKey`, redacted `Debug`) |
| `relayers`, `set_relayers(Some(list) / None)` | relayer list for Automatic selection |
| `rekey`, `migrate`, `nonce_status`, `disclose_payment`, `disclose_note`, `verify_disclosure` | maintenance and selective disclosure |
| `Signer` trait, `Keypair` | fee payer / depositor / wallet-password signer; external signers (hardware wallets, wallet adapters) implement `Signer` |
| `Store` trait, `FileStore`, `MemoryStore` | wallet storage; secrets reach disk only through a `FileStore` (0700 directory, 0600 files, atomic replace) |
| `HttpTransport` trait | HTTP for JSON-RPC and relayers; swap or mock it |
| `Event` | `Sync`, `CheckpointNeeded` / `Waiting` / `Sent` / `Ready`, `Payment { stage }` (`Preparing`, `Proving`, `Proved`, `Uploading`, `Settling`, `Settled`), split progress, notes |
| `Error` | one `#[non_exhaustive]` enum: `RelayerFeeAboveCap`, `InsufficientFunds`, `CheckpointPending`, `LinkageNotAcknowledged`, `WatchOnly`, `OutcomeUnknown`, `Unsupported`, ... |

Every `Wallet` method returns a `Task`, a future that runs the call on its own thread, so the crate works under any executor or none (`block_on`).

### Clusters

| Preset | Pool (SOL) | Default relayers | Network operations |
|---|---|---|---|
| `Cluster::Devnet` | `HCPGQStV...` | `https://aspis.djbmaths.uk/relay/devnet` | yes |
| `Cluster::Edgenet` | `A1QBiZMf...` | `https://aspis.djbmaths.uk/relay/edgenet` | offline operations only: Edgenet needs ML-DSA-44 Solana v2 transactions, which this crate does not build yet (`Error::Unsupported`) |
| `Cluster::Custom { deployment, relayers, tx_format }` | any | caller's list | yes for `TxFormat::Ed25519` |

### Checkpoints

A deposit becomes spendable once a pool checkpoint covers it. A payment needs only its own input note covered; newer notes of other users do not block it. While the note is uncovered, `pay` and `withdraw` poll with backoff for up to `CheckpointPolicy::wait_secs` (default 60 s, `Event::CheckpointWaiting`); the devnet and Edgenet pools run always-on keepers that cover a deposit within seconds. Checkpointing is permissionless: with `CheckpointPolicy::payer` set the wallet sends the checkpoint itself, and a checkpoint landed first by someone else counts as success. Only after the wait does the call fail, with `Error::CheckpointPending`.

## Platforms

MSRV 1.89 (checked with `cargo +1.89.0 check`, also from a fresh dependency resolution). Built and tested on macOS arm64; `cargo check` passes for `x86_64-pc-windows-gnu` (MinGW cross toolchain); the CLI over this crate builds and runs on Linux x86_64 (build host). `wasm32-unknown-unknown` compiles with `--no-default-features`, but `Task` uses OS threads and `FileStore` uses the file system, so the crate does not run in a browser; the browser wallet uses the `v2-browser-wallet` WASM module.

## Tests

| Suite | Result |
|---|---|
| `cargo test --release --features blocking,test-hooks` (unit, mocked transport) | 42 passed |
| doc tests | 19 passed |
| `cli_wallet_v2` signed LiteSVM lifecycle with the V2-PIN-9 ELFs (build host, Linux x86_64) | R17 and R18 binaries both pass with identical results (docs/ASPIS-PAY-R18.md) |
| Live devnet from a project outside the repository (two runs) | deposit, private pay (1,150,986 and 1,156,562 CU), withdrawal of 12 units to a new empty address via the public relayer (1,154,175 and 1,156,133 CU; destination 0 → 12,000,000 lamports), restored-wallet history: [evidence/devnet-r18-20261231.json](evidence/devnet-r18-20261231.json) |
| `cargo publish --workspace --dry-run` of the 11 staged crates | packaged and verified |

## Publishing

Publish order (each crate depends only on crates above it); all names were free on crates.io on 31 December 2026:

1. `aspis-core`
2. `aspis-r0-writer-copies`
3. `aspis-r0-block-writer-copies`
4. `aspis-r0-poseidon-copy`
5. `aspis-statement`
6. `aspis-prover`
7. `aspis-r1-cost-probe`
8. `aspis-pool`
9. `aspis-pq-notes`
10. `v2-browser-wallet`
11. `aspis-pay`

```sh
python3 crates/aspis-pay/packaging/stage.py . /tmp/aspis-stage
cd /tmp/aspis-stage && cargo publish --workspace --dry-run
```

## License

MIT OR Apache-2.0.
