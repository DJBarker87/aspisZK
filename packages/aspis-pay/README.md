# aspis-pay (JavaScript / TypeScript)

Private payments on Solana through the Aspis V2 pool: create a wallet, deposit SOL or an SPL token, pay another Aspis address privately, and withdraw to any Solana address. Proofs are generated on the device by the browser wallet's WebAssembly module, which this package bundles for both Solana devnet (Ed25519) and Edgenet (ML-DSA-44).

- ESM, promise-based, TypeScript declarations in `src/index.d.ts`.
- Browsers (Web Workers + OPFS) and Node.js 20+ (multi-threaded `worker_threads` proving with SharedArrayBuffer; the package supplies the browser APIs the wallet uses).
- No runtime dependencies. Not published to npm (the name `aspis-pay` was free on 31 December 2026).
- Clusters: Solana devnet (V2-PIN-9 deployment, SOL and SPL pools) and Edgenet (ML-DSA-44 v2 transactions, SOL and SPL pools; the ML-DSA-44 WebAssembly artefact is lazily loaded only when an Edgenet deployment or `MlDsa44Keypair` is used).

## Install

```sh
npm install ./packages/aspis-pay        # from a checkout of this repository
```

## Quick start (Node.js)

```js
import {AspisWallet, Keypair, devnet} from 'aspis-pay';

const payer = await Keypair.fromJsonFile('payer.json');            // or any wallet signer
const {wallet, backupPhrase} = await AspisWallet.create({
  rpcUrl: process.env.ASPIS_RPC_URL, storage: './aspis-wallet', deployment: devnet.sol,
});
await wallet.deposit({amount: 30, signer: payer});                  // 30 units = 0.03 SOL
const r = await wallet.pay({to: 'aspis1...', amount: 10,
  onProgress: e => console.log(e.stage, e.uploaded, e.total)});
console.log(r.parts[0].signature, (await wallet.sync()).units);
await wallet.withdraw({to: 'SoLAddr...', amount: 5});               // mode 'automatic': via relayer
```

Examples: `examples/pay.mjs` (Node.js) and `examples/checkout.html` (connects a Wallet Standard wallet or a legacy injected provider, deposits, and pays privately).

## API

| Call | Result | Notes |
|---|---|---|
| `AspisWallet.create({rpcUrl, storage?, deployment?, seed?, maxRelayerFee?, relayers?, readDestinationFromRpc?, checkpointWaitMs?, onProgress?})` | `{wallet, backupPhrase?}` | `storage` (directory) required in Node.js; browsers use OPFS |
| `seed: {mode:'random'}` | 24-word `backupPhrase` | default |
| `seed: {mode:'phrase', phrase}` | | restore |
| `seed: {mode:'password', signer, password}` | | wallet signature of a fixed message + password, matching the browser wallet's wallet-plus-password mode |
| `seed: {mode:'viewingKey', key}` | watch-only wallet | `aspisfvk2:` or `aspisivk2:` key |
| `AspisWallet.restore(opts)` | `AspisWallet` | |
| `AspisWallet.generatePassword(words=6)` | `string` | |
| `wallet.address()` | `aspis1...` | account 0, address 0 |
| `wallet.newAddress()` | `{index, address, fingerprint}` | shares the deposit counter; at most 15 unused addresses ahead |
| `wallet.sync({onProgress?})` / `wallet.balance()` | `{units, unit, notes, warnings, throughSlot}` | `units` is a BigInt |
| `wallet.history()` | `{incoming, outgoing}` | from the last sync |
| `wallet.deposit({amount, signer, feePayer?, cosigner?, sourceTokenAccount?, laneId?, depositLimits?, onProgress?})` | `{signature, units, lane, computeUnits, commitment}` | SPL deposits require a separate `feePayer` signer (Node.js) or `cosigner` URL because `aspis-pool` requires a read-only `source_authority`. `depositLimits` (`'auto'` \| `'on'` \| `'off'`, default `'auto'`) chooses whether to pass the trailing limits PDA from the deployed Pool program and pre-checks limits locally |
| `wallet.pay({to, amount, submission?, signer?, fallbackSigner?, relayers?, maxRelayerFee?, allowSplit?, onProgress?})` | `{kind, amount, to, parts[]}` | `submission`: `'automatic'` (relayer; self-submission only if `fallbackSigner`) or `'self'`; splits across notes when no single note covers the amount (one part per note) |
| `wallet.withdraw({to, amount, mode?, signer?, acknowledgeLinkage?, ...})` | same as `pay` | `mode`: `'automatic'` (relayer only), `'destinationPays'` (signer = destination), `'payFromWallet'` (needs `acknowledgeLinkage: true`) |
| `wallet.exportFullViewingKey()` / `wallet.exportIncomingViewingKey({owners?, issue?})` | `aspisfvk2:...` / `aspisivk2:...` | |
| `wallet.relayers()` / `setRelayers(urls)` / `resetDefaultRelayers()` | `string[]` | defaults: `https://aspis.djbmaths.uk/relay/devnet`, `https://aspis.djbmaths.uk/relay/edgenet` (per cluster) |
| `wallet.recoverSessions()` | `{recovered, session?, close_sig?, sweep_sig?, lamports_returned?}` | runs automatically before a self-submitted spend |
| `Keypair.generate() / fromSeed / fromSecretKey / fromJsonFile` | Ed25519 signer | Node.js scripts and devnet |
| `MlDsa44Keypair.generate() / fromSeed / fromFile` | ML-DSA-44 signer | browsers (page-generated keys) and Node.js on Edgenet |

`parts[]` entries contain `amount, fee, signature, computeUnits, proofBytes, proofSeconds, proverThreads, checkpointWaitMs, seconds, submittedBy, split`.

Progress events have shape `{op, stage}` with stage `initializing`, `scan`, `checkpoint-wait` (`waitedMs`), `proving`, `submit`, `upload` (`uploaded`, `total`), `settling`, or `settle`.

Errors are instances of `AspisError` with `code`: `CONFIG`, `AMOUNT`, `ADDRESS`, `WATCH_ONLY`, `SIGNER_REQUIRED`, `SIGNER_INVALID`, `KEY_INVALID`, `POOL`, `DEPOSIT_LIMIT_REFUSED` (`DepositLimitRefusedError`), `SPL`, `PASSWORD`, `APPROVAL`, `LINKAGE_NOT_ACKNOWLEDGED`, `UNSUPPORTED_CLUSTER`, `RELAYER_FEE_TOO_HIGH` (`RelayerFeeTooHighError`, `offers`), `NO_RELAYER` (`NoRelayerError`), `CHECKPOINT_PENDING` (`CheckpointPendingError`), `SETTLEMENT_CHECK` (`SettlementCheckError`), `FLOW`.

## Signers

The SDK never holds a Solana secret key except inside `Keypair` and `MlDsa44Keypair`. Accepted signer shapes:

| Shape | Detected by |
|---|---|
| @solana/kit `TransactionPartialSigner` | `address` + `signTransactions` |
| @solana/kit `TransactionModifyingSigner` | `address` + `modifyAndSignTransactions` |
| Wallet Standard | `{wallet, account}` with `solana:signTransaction` (`solana:signMessage` for password mode) |
| wallet-adapter / injected provider (Phantom, Solflare, Backpack) | `publicKey` + `signTransaction` |
| bytes | `{address, signTransaction(wire) -> signed wire}` |

Each step asks for at most one signature. Before using a signed transaction, the SDK checks that the message is byte-identical to the approved message and that the signature verifies for the signer (Ed25519 on devnet, ML-DSA-44 v2 on Edgenet). For self-submitted spends, the signer approves one funding transfer (at most 0.6 SOL) to a one-time session key; the session key signs the upload, settle, close, and sweep transactions and returns the remainder to the signer. The session key is stored in the wallet's encrypted store before the funding signature is requested and cleared after the sweep; `recoverSessions()` closes and sweeps a session left by a crash.

## Relayer fee cap and SPL deposits

Automatic selection takes the cheapest responsive relayer whose fee is at most `maxRelayerFee` (pool units; default 50; `Infinity` disables). If every relayer is above the cap, the call throws `RelayerFeeTooHighError` (listing the offers); if none responds or none serves the deployment's asset, it throws `NoRelayerError`. On failure, `pay` uses `fallbackSigner` if provided, whereas `withdraw` in mode `automatic` never self-submits.

As of 31 December 2026, the public devnet relayer at `https://aspis.djbmaths.uk/relay/devnet/fees` advertises `fee_table: [[1, 10, 10]]` (native SOL asset 1 only) and does not serve SPL asset 77 (`devnet.spl`). SPL spends therefore use `submission: 'self'` (or a custom relayer that serves asset 77). Because `programs/aspis-pool/src/vault.rs` requires `source_authority` to be read-only on SPL deposits whereas Solana's fee payer is always writable, `wallet.deposit` on an SPL deployment requires either a separate `feePayer` signer (in Node.js, served through an ephemeral loopback cosigner) or a `cosigner` URL pointing to `cosigner_v2`.

## Destination-pays check

For `withdraw({mode:'destinationPays'})` on native SOL, the SDK reads the destination's balance before and after, reads the fund, settle, and sweep transactions, requires the settle transaction to credit exactly the amount, and requires `before + amount - cost <= after <= before + amount`, where `cost` is the measured fund debit minus sweep credit. The WebAssembly module's own check (unchanged, pinned) accepts a shortfall of up to 5,000,000 lamports.

## Edgenet (ML-DSA-44)

Edgenet deployments (`edgenet.sol`, `edgenet.spl`, default RPC `EDGENET_RPC_URL`) use the ML-DSA-44 WebAssembly module bundled under `wallet-edgenet/`. Both `src/wasm.js` and `src/engine.js` load `wallet-edgenet/` lazily by deployment, so devnet callers and browsers never fetch or compile the Edgenet module. `MlDsa44Keypair` generates FIPS 204 ML-DSA-44 keys directly in the browser page or in Node.js, signs v2 (`0x82`) transactions, and works with the public Edgenet relayer (`https://aspis.djbmaths.uk/relay/edgenet`) and always-on keeper.

## Multi-threaded proving in Node.js

The Node.js shim (`src/node/shims.js`, `src/node/subworker-bootstrap.js`) provides a Web Worker surface over `node:worker_threads` with `crossOriginIsolated = true` and `hardwareConcurrency = os.availableParallelism()`, allowing the unmodified `wallet/prove-subworker.js` SharedArrayBuffer pool to run in parallel. On an 8-core macOS host (Node 23.1), live proof generation dropped from 6.75–6.84 s (1 thread) to 2.65–2.90 s (8 threads).

## WebAssembly modules and upstream patch

Both bundled WebAssembly modules are built reproducibly from this repository with the single canonical recipe `build/programs/build-v2-wasm.sh` (invoked by `scripts/build-wasm.sh` and `proofs/v2/publicdemo/build_public_demo.sh`): `rustc 1.94.1`, `wasm-bindgen 0.2.130`, `CARGO_PROFILE_RELEASE_CODEGEN_UNITS=1`, `LC_ALL=C`, `TZ=UTC`, `SOURCE_DATE_EPOCH=0`, `RUSTFLAGS="--remap-path-prefix=$HOME=BUILD_USER --remap-path-prefix=$SRC=. -C target-feature=+simd128,+bulk-memory"`, `--release --offline`.

| Target | Path | Bytes | SHA-256 | Reproducibility |
|---|---|---|---|---|
| Devnet (Ed25519) | `wallet/pkg/v2_browser_wallet_bg.wasm` | 2,328,180 | `1b79ed5a9fbdf72a74d424764a7691044ec9fe22944592d5c68900e56a2ff171` | 2 clean builds from separate source and target directories, identical `.wasm` and `.js`, 0 host-path leaks |
| Edgenet (ML-DSA-44) | `wallet-edgenet/pkg/v2_browser_wallet_bg.wasm` | 2,264,235 | `60837b8fe03f2c62fd200d3cf5a83c5e134e96e98ba8b1db4c166f4dcb58046f` | 2 clean builds from separate source and target directories, identical `.wasm` and `.js`, 0 host-path leaks |

The earlier R17 browser wallet pin (`f5e204d7...`, 2,451,013 bytes) differed from the first reproducible R17 rebuild (`dc212eb4...`, 2,450,821 bytes) by 192 bytes across 40 `.cargo/registry/src/...` panic strings because a 15-byte `--remap-path-prefix` was used instead of 10-byte `BUILD_USER`. Client R19 removes that divergence by having both this package and `proofs/v2/publicdemo` call `build/programs/build-v2-wasm.sh` directly.

Every browser wallet JavaScript file in `wallet/` and `wallet-edgenet/` is copied byte for byte from `v2-browser-wallet/web`, except `flow-worker.js`, which carries two SDK dispatch patches (`sdk-import` and `sdk-steps`; session-key persistence moved upstream into `v2-browser-wallet/web/flow-worker.js` in Client R19) plus the bundled `WASM_INTEGRITY` constant on Edgenet (recorded in `wallet/VENDOR.json` and `wallet-edgenet/VENDOR.json`, verified by `npm run vendor:check`). The two patches and `sdk-steps.js` are packaged as a clean diff against `v2-browser-wallet/web` in `upstream/flow-worker-sdk-hooks.patch` (`git apply --check packages/aspis-pay/upstream/flow-worker-sdk-hooks.patch` exits 0).

## Package hygiene

Verified on 31 December 2026 via `npm pack` installed into a scratch directory outside this repository:
- Tarball size: 1,759,290 bytes packed (5,454,401 bytes unpacked, 55 files, 0 dependencies).
- Node.js quick start imports and runs from the installed tarball.
- TypeScript `tsc --strict --noEmit --skipLibCheck false` resolves all declarations cleanly.
- Zero-config ESM bundling succeeds in both `esbuild` and `vite` (emitting devnet and Edgenet `.wasm` assets separately).

## Tests

| Test | Command | Result (31 December 2026) |
|---|---|---|
| unit | `npm test` | 43/43 pass (Node 23.1) |
| vendor manifest | `npm run vendor:check` | 32/32 files verified |
| devnet, Node.js | `npm run test:devnet` | pass, 139 s |
| devnet, headless Chromium | `npm run test:browser` | pass, 108 s (Chromium 159, 8 prover threads) |
| devnet, self-submitted withdrawals | `npm run test:self` | pass, 100 s |
| devnet, split SOL + SPL + 8-thread Node | `npm run test:devnet:extra` | pass, 286 s (Node 23.1, 8 prover threads) |
| devnet, `examples/checkout.html` Wallet Standard | `npm run test:checkout` | pass, 147 s (Chromium 159, Edgenet WASM not loaded) |
| Edgenet ML-DSA-44, Node.js | `npm run test:edgenet` | pass, 87 s (8 prover threads, all v2 ML-DSA-44) |
| Edgenet ML-DSA-44, headless Chromium | `npm run test:edgenet:browser` | pass, 68 s (Chromium 159, page-generated keys, devnet WASM not loaded) |

Evidence files under `evidence/`: `devnet-node-20261231.json`, `devnet-chromium-20261231.json`, `devnet-self-submit-20261231.json`, `devnet-split-spl-20261231.json`, `devnet-checkout-20261231.json`, `edgenet-node-20261231.json`, `edgenet-chromium-20261231.json`.

| Run | Step | Signature | CU | Proof s | Checkpoint wait s |
|---|---|---|---|---|---|
| Devnet Node (1 thread) | deposit 40 | `5m9ZRHAE...8ttGu5k` | 747,315 | | |
| Devnet Node (1 thread) | pay 20 (relayer, fee 10) | `62RrnVKs...6gDJQT9Z` | 1,159,741 | 6.75 | 0.6 |
| Devnet Node (1 thread) | withdraw 10 to empty address (relayer, fee 10) | `46rZoiyV...qCK` | 1,160,687 | 6.84 | 0.3 |
| Devnet Chromium (8 threads) | deposit 40 | `5WwZyfVe...vyWBc` | 747,285 | | |
| Devnet Chromium (8 threads) | pay 20 (relayer) | `53W9aw7M...mehaEh` | 1,155,160 | 2.52 | 0.3 |
| Devnet Chromium (8 threads) | withdraw 10 to empty address (relayer) | `3F5dhVdD...gSzR` | 1,159,616 | 2.46 | 5.4 |
| Devnet Node (self-submit) | withdraw 10, `payFromWallet`, empty address | `4aG9PRre...4MvoCsSV` | 1,156,288 | 9.52 | 0.3 |
| Devnet Node (self-submit) | withdraw 10, `destinationPays` | `xxKcKp3D...BwTap` | 1,155,215 | 7.63 | 0.1 |
| Devnet Node (8 threads) | split pay 30 (15 + 15 from 25 + 25 notes, relayer) | `35eRZia8...wUSiY`, `2s7CwytG...GrVJD` | 1,155,268; 1,157,184 | 2.73; 2.68 | 5.5; 0.1 |
| Devnet Node (8 threads) | SPL deposit 20 (`devnet.spl`, separate `feePayer`) | `243SrM32...NPL2W` | 745,424 | | |
| Devnet Node (8 threads) | SPL pay 8 (self-submitted, fee 0) | `4fj4yUf1...EuQr5` | 1,155,955 | 2.68 | 0.3 |
| Devnet Chromium (`checkout.html`) | deposit 20 + private pay 10 (Wallet Standard) | `2Cy9SCN6...rCngK`, `bbbsEd27...2BXFB` | | | |
| Edgenet Node (8 threads, ML-DSA-44) | deposit 40 (4,238 B v2) | `94ca2d11...2fc3` | 742,649 | | |
| Edgenet Node (8 threads, ML-DSA-44) | pay 20 (6,397 B v2, relayer, fee 10) | `f8c62ab4...f459` | 1,157,826 | 2.65 | 0.04 |
| Edgenet Node (8 threads, ML-DSA-44) | withdraw 10 to empty address (5,182 B v2, fee 10) | `2cc55da8...8ffa` | 1,158,739 | 4.74 | 0.04 |
| Edgenet Chromium (8 threads, ML-DSA-44) | deposit 40 (page-generated key, 4,238 B v2) | `ec6a19ad...c39a` | 739,703 | | |
| Edgenet Chromium (8 threads, ML-DSA-44) | pay 20 (6,397 B v2, relayer, fee 10) | `427f2b3a...62b4` | 1,155,477 | 2.60 | 0.04 |
| Edgenet Chromium (8 threads, ML-DSA-44) | withdraw 10 to empty address (5,182 B v2, fee 10) | `c8120f31...2bfc` | 1,162,527 | 2.33 | 0.04 |

Full signatures are in the evidence files. `payFromWallet` net cost to the payer was 573,200 lamports. `destinationPays` measured cost was 573,200 lamports, with settle credit 10,000,000 lamports, passing the tightened bound of 573,200 lamports. Both Edgenet runs left a net +0.010 SOL each (+0.020 SOL total) in the Edgenet pool vault.
