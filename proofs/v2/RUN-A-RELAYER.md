# Running an Aspis V2 relayer or Kora node

Anyone can submit Aspis V2 payments on behalf of wallets without permission from the protocol authors and without registering an address on chain. Neither the Pool program, nor the Circle STARK verifier, nor the chunk-upload program privileges a particular fee payer. A relayer pays Solana base transaction fees, temporary refundable rent for two staging accounts (175,728,300 lamports, about 0.18 SOL per in-flight payment on devnet), and permanent rent for each 48-byte nullifier marker (453,200 lamports on devnet). When a payment settles with a positive fee, the Pool transfers `fee_amount * unit` directly from the Pool vault to the payout address committed inside the user's proof, in the same atomic transaction that verifies the proof. The relayer never takes custody of shielded user principal, and the Pool rejects any attempt to alter the amount, destination, fee, payout address, or encrypted delivery carrier.

Client R17 standardises on unmodified Solana Foundation Kora v3.1.0 paired with the small Aspis gateway (`kora_aspis_gateway.py`) as the primary relayer stack. The open-source Rust relayer (`relayer_v2`) remains in the repository as a secondary standalone option. Neither stack requires any change to any on-chain V2-PIN-9 program.

## How wallets choose a relayer (Automatic mode and withdrawal privacy)

By default both the browser wallet and `cli_wallet_v2` run in **Automatic** mode, so ordinary users see no relayer settings unless they open **Advanced: submission and relayers**. Each cluster has a built-in, user-editable relayer list that holds Kora gateway endpoints (and also accepts `relayer_v2` endpoints). For testing, Client R17 ships with the always-on public demo gateways for devnet (`https://aspis.djbmaths.uk/relay/devnet`) and Edgenet (`https://aspis.djbmaths.uk/relay/edgenet`). The mainnet built-in list ships empty by design with no owner host embedded; operators or users add mainnet endpoints in settings or via `cli_wallet_v2 relayers --set`.

- **Deposits** are unchanged: the user's connected Solana wallet submits the deposit directly.
- **Private transfers inside the pool** probe every configured relayer's `/fees` endpoint and pick the cheapest responsive relayer. If no relayer responds, the wallet falls back automatically to self-submission from the connected wallet and displays one plain sentence: *"Your Solana paying address is visible on chain when you submit a payment yourself."*
- **Withdrawals** probe every configured relayer and pick the cheapest responsive one, paying the relayer fee out of the shielded note so the destination address may start completely empty (`0 SOL`). Because self-submitting a withdrawal from the wallet that originally deposited links that depositing wallet to the withdrawal destination on chain, the wallet **never** self-submits a withdrawal silently when all relayers are unreachable. Instead, it presents three explicit choices:
  1. **Wait and retry** with a responsive relayer (the default when any relayer is up).
  2. **Destination pays its own fee** (shown whenever the destination already holds enough SOL to cover temporary staging rent and fees). The spend authority is the shielded key, not the depositing Solana address, so the destination address itself can fund an ephemeral session keypair and sweep the staging rent back after settlement. If the destination's SOL came from an unrelated source, the depositing wallet never appears on chain.
  3. **Pay the fee from the connected wallet (or another wallet)**. When the chosen fee payer is a wallet that deposited into the pool or another address the wallet knows is linked to it, the wallet displays a plain warning before proceeding: *"The wallet paying the fee will be publicly linked to the address you withdraw to; use a relayer to avoid this."*

## Primary option: Stock Kora v3.1.0 + Aspis gateway

An operator who already runs Solana Foundation Kora v3.1.0 (`solana-foundation/kora`, tested at commit `ac3b17f807d4165be11c2f3fb1d142e9b3d14f2b`) can serve Aspis V2 payments with one configuration file and one command, without patching Kora or any on-chain program. Client R17 closes the three gaps recorded in `RELAYFACTS.md`: wallets upload chunks concurrently via `signTransaction`, `kora_aspis_gateway.py` enforces paid native-SOL or SPL fees in front of a loopback Kora server, and `kora_orphan_sweeper.py` recovers abandoned staging rent from on-chain history and can rebalance accumulated fees back into the Kora fee-payer account.

### 1. Configure and start stock Kora on loopback

If you do not already have a Kora binary built (Rust 1.97.1 or newer):

```sh
git clone https://github.com/solana-foundation/kora.git
cd kora
git checkout ac3b17f807d4165be11c2f3fb1d142e9b3d14f2b
cargo build --release --bin kora
```

Copy `docs/v2-128/r17/kora.example.toml` and `docs/v2-128/r17/signers.example.toml`. Four settings in `kora.toml` are needed for Aspis V2:

- `allowed_transaction_versions = ["legacy", 0, 1]` enables Solana Transaction V1 messages used for 3,600-byte proof chunks and atomic settlement.
- `allowed_programs` lists the six programs invoked by a payment: System (`11111111111111111111111111111111`), Pool, Verifier, Registry, Upload, and SPL Noop (`noopb9bkMVfRPU8AsbpTUg8AQkHtKwMYZiFUjNRtMmV`).
- `max_allowed_lamports = 600000000` and `[validation.fee_payer_policy.system] allow_create_account = true` permit Stage 1 creation of the two temporary staging accounts.
- `sign_transaction = true` alongside `sign_and_send_transaction = true` allows Client R17 wallets to sign all 19 upload chunks concurrently and send them in parallel.

Keep Kora bound to loopback (`127.0.0.1:8081`) in `price.type = "free"` mode so the Aspis gateway enforces payment policy in front of it:

```sh
export KORA_PRIVATE_KEY="$(cat /path/to/kora-signer.json)"
./target/release/kora \
  --config /path/to/kora.toml \
  --rpc-url https://your-solana-rpc.example \
  rpc start --port 8081 --signers-config /path/to/signers.toml
```

### 2. Write one gateway configuration file

Copy `docs/v2-128/r17/kora-gateway.example.json` and fill in your upstream Kora URL, RPC environment variable or file, fee schedule, and `payout_account`.

> **Separate payout address required**: `aspis-pool` enforces `require_unique_accounts` across all accounts passed to `ASQ2` (`programs/aspis-pool/src/pair_forest_w24.rs:908`). Because the Kora signer is already the fee payer (`accounts[0]`), `payout_account` must be a **different** Solana address from `kora_signer` (for example, a second keypair funded with a `0.002 SOL` rent buffer). `kora_aspis_gateway.py` checks this at startup and refuses to launch if `payout_account == kora_signer`.

```json
{
  "listen": "127.0.0.1:29631",
  "kora_url": "http://127.0.0.1:8081",
  "rpc_url_file_env": "ASPIS_RPC_URL_FILE",
  "pool": "HCPGQStVDi2gTAJmohZGhWgUfUhzxqC3uzppuK7q8ZQ4",
  "mint": "7ZQeDPznstdEYyPSnJAcZ8euB6jPoPFKMmsQFQXZyYZd",
  "registry": "7DSdKPaWmRvboYB1ZjapREFtErRNbkbswGTCf4LFJfip",
  "verifier": "Co3qeU1zWaLvAZoqgLuYRv8gnKtu5cFBhWFWWAtSuKS4",
  "upload": "6PYiup2nQ8CoYtRSYwzev4YX2t1n9ZY3wXEC7VYZx7Kk",
  "carrier_program": "noopb9bkMVfRPU8AsbpTUg8AQkHtKwMYZiFUjNRtMmV",
  "tx_version": 1,
  "asset_id": 1,
  "payout_account": "YOUR_SEPARATE_FEE_PAYOUT_SOLANA_ADDRESS",
  "transfer_fee": 10,
  "withdrawal_fee": 10,
  "cors_allow_origin": "*"
}
```

### 3. Start the gateway (and optional orphan sweeper) with one command

From the repository root, run:

```sh
ASPIS_RPC_URL_FILE=/path/to/rpc-url bash docs/v2-128/r17/run_kora_gateway.sh /path/to/kora-gateway.json
```

The gateway advertises your fee schedule at `GET /fees`, serves private destination-account lookups at `POST /account-facts`, validates the 429-byte `PairForestTerminalRequest24` on `POST /aspis/session` before allowing Stage 1 and Stage 2 staging transactions for that seed, parses every Transaction V1 (or Edgenet v2) wire message sent to `signTransaction` or `signAndSendTransaction`, verifies that `ASQ2` commits to your required `fee_amount` and writable `payout_account` with an unspent nullifier and valid `expiry_slot`, allows Stage 4 close transactions unconditionally because they return rent to your signer, and rejects unpaid or unauthorised transactions with JSON-RPC error `-32001` before they reach Kora. Place the gateway behind HTTPS (such as Caddy, Nginx, or a reverse proxy) for public wallet access.

### 4. Run the orphan-staging sweeper and automatic fee rebalancing

Stock Kora is stateless across requests, so if a client disconnects before closing its two temporary staging accounts (175,728,300 lamports on devnet), those accounts stay open until closed. Run `docs/v2-128/r17/kora_orphan_sweeper.py` on a cron schedule or as a background service (`--watch-interval 120`), or pass `--with-sweeper` to `run_kora_gateway.sh`:

```sh
ASPIS_RPC_URL_FILE=/path/to/rpc-url python3 docs/v2-128/r17/kora_orphan_sweeper.py \
  --signer-keyfile /path/to/kora-signer.json \
  --upload-program 6PYiup2nQ8CoYtRSYwzev4YX2t1n9ZY3wXEC7VYZx7Kk \
  --verifier-program Co3qeU1zWaLvAZoqgLuYRv8gnKtu5cFBhWFWWAtSuKS4 \
  --min-age-seconds 180 \
  --watch-interval 120 \
  --topup-payout-keyfile /path/to/kora-payout.json
```

The sweeper scans recent confirmed transactions of the Kora signer, extracts every `CreateAccountWithSeed` instruction targeting the Aspis upload or verifier program, checks which accounts are older than `--min-age-seconds` and still hold lamports, and closes each orphaned pair in a single transaction back to `kora_signer`. Passing `--topup-payout-keyfile` also transfers accumulated fees from your separate `payout_account` back into `kora_signer` whenever the payout balance crosses `0.05 SOL` (leaving a `0.002 SOL` rent buffer), so the node remains self-funded indefinitely while preserving `payout_account != kora_signer`. Operators who keep their signer inside an external HSM can pass `--signer-pubkey <PUBKEY> --via-kora http://127.0.0.1:8081` instead of `--signer-keyfile`.

### Edgenet ML-DSA-44 note

Solana Edgenet uses Transaction v2 (`0x82`) with ML-DSA-44 signatures (`scheme 0x01`, 2,420-byte signatures and 1,312-byte public keys), which upstream Kora v3.1.0 does not yet sign natively. The repository provides a drop-in Kora JSON-RPC signer for Edgenet (`docs/v2-128/r17/kora_mldsa44_signer.rs`) that speaks the exact same Kora RPC methods (`getPayerSigner`, `signTransaction`, `signAndSendTransaction`, `getBlockhash`, `getVersion`, `liveness`). Point `kora_aspis_gateway.py` at it with `"tx_version": 2`, the Edgenet program IDs, and the Edgenet carrier program (`BnhsW8pPs7ueDwo3z2dKvPyUxSDyuzn1bD326F2Tdrh1`), and pass `--tx-version 2 --via-kora http://127.0.0.1:29711 --topup-pq-ops /path/to/pq_ops` to `kora_orphan_sweeper.py`.

## Secondary option: Open-source standalone Aspis relayer (`relayer_v2`)

The repository retains the standalone Rust relayer (`relayer_v2`) with a one-command launcher (`docs/v2-128/r17/run_relayer.sh`) that reconstructs the pinned Client R17 source tree, builds `relayer_v2` in release mode, and starts the server with zero owner keys or default hosts embedded.

1. Generate a funding keypair (`chmod 0600`) funded with at least 2 SOL and a separate payout address:
   ```sh
   solana-keygen new --no-bip39-passphrase -o /path/to/relayer-funding.key
   ```
2. Copy `docs/v2-128/r17/relayer.example.json` to your working directory, set `rpc_url`, `funding_key_path`, `payout_account`, `recovery_directory`, and `fee_table` (with `"registry_version": "auto"` and `"cors_allow_origin": "*"` for browser wallets).
3. Build and start with one command:
   ```sh
   bash docs/v2-128/r17/run_relayer.sh /path/to/relayer.json
   ```

On startup, `relayer_v2` sweeps any `.base` recovery files left in `recovery_directory` after a crash or reboot and answers `GET /health` and `GET /fees`.

## Pointing wallets at your endpoint

- **Browser wallet**: Automatic mode works out of the box on devnet and Edgenet via the built-in demo Kora gateways. To add, reorder, or replace endpoints (or configure mainnet), open **Advanced: submission and relayers** on the home screen, enter one HTTPS URL per line, and click **Save and check**. Both Kora gateways and `relayer_v2` endpoints are detected automatically from `/fees`.
- **CLI wallet (`cli_wallet_v2`)**: Automatic mode uses the cluster's built-in list unless overridden. Use `cli_wallet_v2 relayers --store <DIR> --set https://r1.example,https://r2.example` to persist a custom list, pass `--relayer <URL>` (repeatable) per command, pass `--payer <KEYFILE>` alongside `--relayer` to permit automatic self-submit fallback on private transfers, pass `--destination-pays --payer <DEST_KEYFILE>` for a destination-paid withdrawal, or pass `--self-submit --payer <KEYFILE> --allow-withdrawal-self-submit` when explicitly opting in to self-submit a withdrawal from another wallet.
