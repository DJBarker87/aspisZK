# DEVNET-A2 runner handoff

Status: target not yet established.

Nothing in this record is a proof. This lane uses only a loopback validator.

The lead sets `ASPIS_RPC_URL` in the process environment at execution time.
Do not put its value in a command, file, CLI configuration, transcript or log.
The adapter reads no environment file or Solana CLI configuration, disables
proxy discovery, and suppresses transport exception text. On-chain simulation
logs are URL-redacted before recording.

Run from the retained build-host workspace, using the already installed Python
with solders. Set `PAYER_KEYPAIR` to the explicit retained payer JSON path and
`NEW_KEY_DIRECTORY` to a fresh absolute directory path. These two variables
contain filesystem paths, never endpoints. The payer must be a standard 64-byte
Solana JSON keypair. Do not use an existing output directory for `--plan`.

```sh
W="$HOME/project-offloads/future-version-20261111"
export PATH="$W/wallet-2/venv/bin:$PATH"
BIN="$W/devnet-a2/target/release/examples/devnet_a2"
"$BIN" --plan "$PAYER_KEYPAIR" "$NEW_KEY_DIRECTORY"
```

`--plan` does not read the endpoint variable or make an RPC request. It creates
and durably retains fresh verifier, mint, token-account and test-owner keypairs,
independent wallet notes, and the device anchor. It prints and saves the account
plan and conservative SOL budget. It does not generate a payment proof. Exact
upload base/PDA and lookup-table addresses are selected during proving; the plan
labels these runtime-derived accounts and expands the deterministic keeper steps.
The output includes a conservative deployment allowance, not a network rent quote.

Before `--run`, the lead must complete the authorized external deployment:

1. Extend the Pool's ProgramData capacity from 340,320 to at least 346,992 bytes
   (6,672 additional bytes) and upgrade it in place to ELF SHA-256
   `9bfa408ab9f819cd75ce765921fda4adc25015d7850588665235207c8728c873`.
   Local Agave 2.3.0 requires `ExtendProgramChecked` (tag 9), with the held
   authority signing. Simulation must determine whether this instruction is
   supported on the lead's target; this lane makes no target RPC query.
2. Deploy the unchanged 956,048-byte verifier ELF SHA-256
   `ef97ff9e3cd5ec96f515a9c4ab7507d0868af4f6c620b44ee68dc8772a7b9cd9`
   using the new program keypair at
   `$NEW_KEY_DIRECTORY/private/verifier.json`. Set ProgramData upgrade authority
   to genuine `None`; a default/all-zero public key is not `None`. If reserving
   extra capacity, the runner currently requires exact verifier ELF length.
3. Reuse the existing registry and upload programs. Their expected ELF hashes
   are enforced by runner preflight. The registry must be immutable. SPL Token
   and the ciphertext carrier must be present at their existing addresses.
4. Ensure the payer has at least 5 SOL after external deployment. Each payment
   session separately authorizes a 2 SOL gross allowance and at most two prover
   calls; the normal runner generates one proof per payment. The plan includes
   separate deployment allowances and does not claim that 5 SOL funds deployment.

After setting `ASPIS_RPC_URL` securely in the process environment, the exact
runner command for the lead's devnet execution is:

```sh
"$BIN" --run "$PAYER_KEYPAIR" "$NEW_KEY_DIRECTORY"
```

The runner does not load, upgrade or finalize any program. It checks deployed
program bytes and verifier immutability before its first transaction, then creates
a new mint and pool, initializes/schedules/activates/freezes that pool's registry,
provisions the keeper history, deposits 1,000 test tokens, transfers 600 privately
with 400 change, and withdraws 250 with 350 change. Keeper deposits use the same
2,000-token minted supply and retain their notes. The registry initialization is
for the new pool; it does not reinitialize any old pool's registry account.

Every transaction is signed with a fresh blockhash, simulated with signature
verification, submitted only after success, and finalized before the next one.
The first failure stops the runner. `public/transactions.json` records signatures,
signed-byte SHA-256, simulation result/logs/CU/slot, finalized slot/CU/fee and outcome.
`program-hashes.json`, `result.json` and `final-balances.json` record the deployment
checks and final inventory. `result.json` is written after the asset/refund checks;
a failed final inventory still makes the process fail. Final completion requires
both result and balance records and exit 0.

Retain the entire directory, including private keys, wallet notes, ledger and
anchor. Records under `public/` are the exportable portion; never copy `private/`
to Git. A partial run is not automatically replayed: inspect finalized outcomes,
funded upload accounts, lookup tables and note ownership before reconciliation.
No key cleanup is implemented or authorized here. Successful proof/base/lookup
refunds go to the retained payer and are individually finalized and checked by the
wallet flow. Mint, pool, vault, keeper notes and other funded accounts are retained.

Compared with `local.rs`, the runner omits program genesis loading, airdrops,
resume modes, the deliberately failed terminal and reproof-budget demonstration.
It chooses the new verifier from its retained keypair, checks the current Pool ELF,
requires explicit payer/output paths, serializes transactions with refreshed
blockhashes, and adds offline planning, strict stop-on-failure and structured results.
The prover configuration and payment/registry instruction construction come from
the pin and existing wallet flow.
