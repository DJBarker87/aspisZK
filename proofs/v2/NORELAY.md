# Aspis V2 Client R17: Relayer Independence, Automatic Mode, and Public Kora Relayers

Client R17 ships on top of the V2-PIN-9 deployment (`V2-PIN-9.md`, `DEVNET9.md`, `EDGENET9.md`) with zero changes to any on-chain program or proving crate. Both the CLI wallet (`cli_wallet_v2`) and the browser wallet (`v2-browser-wallet`) now ship with a single default **Automatic** submission mode, built-in self-submission, explicit withdrawal fee choices with a linkage warning when the chosen payer is linked to a deposit, a destination-pays withdrawal route, Kora plus the Aspis gateway standardised as the primary relayer, and always-on public demo Kora gateways for devnet and Edgenet. The mainnet relayer list ships empty by design with no owner host embedded. Every payment settles verification and pool custody in one atomic transaction below the 1,300,000 CU ceiling.

Measured quantities in this report come from confirmed Solana devnet and Edgenet transactions, release builds, unit tests, and LiteSVM runs recorded under `docs/v2-128/r17/evidence/`. On-chain byte-identity against V2-PIN-9 is verified deterministically by `docs/v2-128/pin_check_r17.sh`.

## 1. What changed in Client R17

Client R17 is a reproducible Python overlay (`docs/v2-128/r17/v2_wallet17.py`) applied after the V2-PIN-9 client R16 stack (`R12 -> R13 -> R14 -> PIN-7 -> R15 -> PIN-8 -> PIN-9 -> R17`), together with an Edgenet browser overlay (`docs/v2-128/r17/edgenet_browser_r17_overlay.py`) for Solana v2 ML-DSA-44 transactions. The core R17 overlay modifies or adds 16 client and relayer files listed in `docs/v2-128/r17/r17-sources.sha256` and leaves all 22 V2-PIN-9 files under `crates/` and `programs/` byte-identical.

1. **Single default mode ("Automatic")**. Users see no submission checkboxes or relayer controls on the main or send screens unless they expand **Advanced: submission and relayers**. In Automatic mode, both wallets probe every endpoint in their editable relayer list, detect Kora gateways and `relayer_v2` servers from `/fees`, and pick the cheapest responsive relayer for transfers and withdrawals. Deposits are unchanged.
2. **Transfer fallback and withdrawal privacy guard**. If no relayer responds for a private transfer inside the pool, Automatic mode falls back to self-submission from the connected wallet and shows one plain sentence before sending and on the receipt: *"Your Solana paying address is visible on chain when you submit a payment yourself."* For a withdrawal, self-submitting from the depositing wallet links that depositing address to the withdrawal destination on chain, so neither wallet ever self-submits a withdrawal silently when all relayers are unreachable. The browser wallet opens a single dialog offering **Wait and retry**, **Pay the fee from `<connected wallet>` (links it to the destination)**, and, whenever the destination already holds enough SOL to cover temporary staging rent and fees, **Destination pays its own fee**. The CLI wallet refuses silent self-submit and prints the exact same three choices (`--destination-pays --payer <DEST_KEYFILE>` or explicit `--self-submit --payer <KEYFILE> --allow-withdrawal-self-submit`).
3. **Destination-pays route and targeted linkage warning**. Because the spend authority is the shielded key rather than the depositing Solana address, any account — including the withdrawal destination itself — can pay the Solana fee. Both `cli_wallet_v2` (`--destination-pays`) and the browser wallet handle destination-paid withdrawals by funding a fresh ephemeral session keypair from the destination account in one transaction, running the 22 staging, upload, settlement, and close transactions with that ephemeral keypair (which satisfies `aspis-pool`'s `require_unique_accounts` invariant at `programs/aspis-pool/src/pair_forest_w24.rs:908` without any on-chain change), and sweeping all remaining lamports back to the destination. `verify_settlement_24` in `v2-browser-wallet/src/local_payment_v2.rs` accepts the exact bounded native-SOL tx-fee and marker-rent deduction when `destination_pays_fee` is set, while keeping strict equality for all other withdrawals. Both wallets record every Solana address used to deposit (`knownLinkedAddresses` in `localStorage` and `deposit_payers` in the CLI store) and show the linkage warning (*"The wallet paying the fee will be publicly linked to the address you withdraw to; use a relayer to avoid this."*) only when the chosen fee payer is a depositing or linked wallet.
4. **Kora standardised as the primary relayer**. Both wallets speak Kora natively (`self_submit_v1.rs` exposes `kora_init`, `kora_build_open`, `kora_build_chunk`, `kora_build_settle`, and `kora_build_close` to both CLI and WASM, with parallel Stage 2 chunk uploads). On the operator side, `docs/v2-128/r17/kora_aspis_gateway.py` wraps an unmodified loopback stock Kora v3.1.0 server (or `kora_mldsa44_signer.rs` on Edgenet) to enforce paid native-SOL or SPL fees, advertise `/fees`, serve private `/account-facts` lookups, require a distinct `payout_account != kora_signer`, and reject unpaid or unauthorised transactions with JSON-RPC error `-32001`. `docs/v2-128/r17/kora_orphan_sweeper.py` recovers abandoned staging accounts from on-chain history (for both V1 and Edgenet v2) and optionally rebalances accumulated fees from `payout_account` back into `kora_signer`. `docs/v2-128/r17/run_kora_gateway.sh` starts the gateway (and optional sweeper) from one config file and one command. The open-source Rust relayer `relayer_v2` remains available as a secondary option (`docs/v2-128/r17/run_relayer.sh`, with Registry V1/V2 auto-detection and CORS support). Plain-English operator guides for both stacks live in `docs/v2-128/RUN-A-RELAYER.md`.
5. **Built-in relayer lists**. For live testing only, the built-in devnet list contains `https://aspis.djbmaths.uk/relay/devnet` and the built-in Edgenet list contains `https://aspis.djbmaths.uk/relay/edgenet`. The built-in mainnet list is empty (`[]`) in both `relayer-config.js` and `cli_wallet_v2`, with no owner host baked in.

## 2. Always-on public demo relayers (`/relay/devnet` and `/relay/edgenet`)

Two always-on demo Kora gateways run on `BUILD_HOST` under `systemd --user` with `Restart=always`, explicit memory caps, and `MemorySwapMax=0`, using keys stored in the existing gitignored devnet and Edgenet key directories and a private devnet RPC endpoint loaded through an environment file (never printed or committed). Each gateway uses a separate fee-payout address from its Kora signer to satisfy `require_unique_accounts`, and its companion sweeper service rebalances accumulated fees from the payout account back to the signer whenever the payout balance exceeds `0.05 SOL`, keeping both relayers self-funded from fees.

| Public endpoint | Cluster / tx wire | Kora signer | Separate fee payout account | Fee (`transfer` / `withdrawal`) | `systemd --user` units |
| --- | --- | --- | --- | --- | --- |
| `https://aspis.djbmaths.uk/relay/devnet` | Devnet V1 (`0x81`, Ed25519) | `EtyH7jPdGx3FUMpVH58DFWgQRnNFUMDDuCKGNvYXKbdY` | `EB8jeX2ovrfs5A5pTYX1A1nxqxnUcM7uQkiwqfpXe2FQ` | `0.010` / `0.010` SOL (`[1, 10, 10]`) | `aspis-v2-kora-devnet`, `aspis-v2-gateway-devnet`, `aspis-v2-sweeper-devnet` |
| `https://aspis.djbmaths.uk/relay/edgenet` | Edgenet v2 (`0x82`, ML-DSA-44) | `DfafNtyZQ8HzxkbFNybRZ4dxjMT56i8edJNgzkbrRMrz` | `HzLb5SPRAoTXxETJ2qBNe7xMoZbdcZusaboeokPoDvNs` | `0.010` / `0.010` SOL (`[1, 10, 10]`) | `aspis-v2-kora-edgenet`, `aspis-v2-gateway-edgenet`, `aspis-v2-sweeper-edgenet` |

Because the site's Cloudflare Tunnel already routes `^/(demo|relay)(/.*)?$` to the existing demo server while sending all other site routes to the static site server, adding reverse-proxy handlers for `/relay/devnet` and `/relay/edgenet` in the demo server exposed both endpoints over HTTPS without touching the static site server, its Content-Security-Policy headers, or the legacy `/relay/fees` route. Before editing, the demo server script was backed up to `demo_server.py.bak-20261231-v2relays` alongside the installed binary on `BUILD_HOST`.

## 3. Measured public-HTTPS end-to-end verification (devnet and Edgenet)

All tests below ran against the live public HTTPS endpoints (`https://aspis.djbmaths.uk/relay/devnet` and `https://aspis.djbmaths.uk/relay/edgenet`) exactly as an end user connects, using zero on-chain changes. Receipts are committed under `docs/v2-128/r17/evidence/` (`devnet_cli_auto_r17.json`, `browser_devnet_public_r17.json`, `browser_edgenet_public_r17.json`).

### 3.1 Devnet CLI Automatic mode (`devnet_cli_auto_r17.json`)

| Step | Scenario | Relayer / fee payer | Devnet tx signature | Slot | Settlement CU | Wall time | Verified outcome |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 1 | Automatic transfer (built-in devnet list, no `--relayer` flag) | `https://aspis.djbmaths.uk/relay/devnet` (`EtyH7jPd...`) | [3AA4xAAL...](https://explorer.solana.com/tx/3AA4xAALQ6Xw4aGD5zDsfFqC88jUukhZffchZiD9zXow3Nuh9RkX292ADis4N9z56eaF4e9AmJakftaWUCr4Uztg?cluster=devnet) | 539106222 | 1,155,753 | 32.31 s | Kora payout `EB8jeX2o...` credited `+10,000,000` lamports (`0.010 SOL`) |
| 2 | Automatic withdrawal to empty (`0 SOL`) destination | `https://aspis.djbmaths.uk/relay/devnet` (`EtyH7jPd...`) | [4QzEpfyr...](https://explorer.solana.com/tx/4QzEpfyr74YweEUKWCY2uZUjc7gbvP5ET558AbLH1Wt49A8i7TCgRVPdrLSQ8aTBPynt3KyVPv2ds1VQf6njgrmS?cluster=devnet) | 539106380 | 1,160,743 | 32.98 s | Empty destination `Fdncauu4...` balance `0 -> 30,000,000` lamports |
| 3 | Cheapest responsive relayer (`[dead, local relayer_v2 fee 25, public Kora fee 10]`) | Picked `https://aspis.djbmaths.uk/relay/devnet` | [5VbyyB34...](https://explorer.solana.com/tx/5VbyyB34TABZxzrgAeCyaGq6fX3Czqq3wFgbvVvS82ZW8BXvohTJk4h9VBycXtM4L3C9hrqMCqdc4gz3BCSnpQUb?cluster=devnet) | 539106527 | 1,159,380 | 29.80 s | Skipped dead and fee-25 relayers; picked fee-10 public Kora |
| 4 | All relayers down -> Automatic transfer fallback | Self-submit (`HeuPMX5v...`) | [3NvuLwUa...](https://explorer.solana.com/tx/3NvuLwUap4YeqNaq5jhXAiRX6eBswjdaXS5CNHCc5BzVnJ2idKnbquDRscvYX8t91K6ssKRixHHCLRfm2kqAEKH1?cluster=devnet) | 539106657 | 1,149,340 | 29.00 s | `fallback_to_self_submit: true`; privacy notice printed on stderr |
| 5 | All relayers down -> Automatic withdrawal | Refused (exit `1`) | none | n/a | n/a | < 1 s | Refused silent self-submit; listed retry, `--destination-pays`, and `--allow-withdrawal-self-submit` |
| 6 | Withdrawal `--self-submit` from depositing wallet without opt-in | Refused (exit `1`) | none | n/a | n/a | < 1 s | Refused with linkage warning; required `--allow-withdrawal-self-submit` |
| 7 | `--destination-pays --payer dest_B` withdrawal | Funded by `EwWFHBac...`, ephemeral settle payer `8L8fwh6x...` | [5xYjBmPn...](https://explorer.solana.com/tx/5xYjBmPnUcRmWWuDZu5WCbDyzUS4sQxGhCD7HrqECTJBrKUygJEdX8vjBHR6fzwiG5tFLtaZxhZgwqAFWo392Rk4?cluster=devnet) | 539106811 | 1,158,339 | 35.55 s | Net destination delta `+24,426,800` lamports (`25M - 573,200`); depositor `HeuPMX5v...` absent from both fund and verify signers; `linkage_warning: false` |

Recipient Wallet B scanned `80` units (`0.080 SOL` = `40 + 20 + 20` across the three transfers) at the end of the run.

### 3.2 Devnet browser Automatic mode via public HTTPS (`browser_devnet_public_r17.json`)

Headless Chromium loaded the production R17 WASM bundle (`v2_browser_wallet_bg.wasm`, `2,451,013` B, SRI verified), received `0.250 SOL` via deposit [49gGX9qs...](https://explorer.solana.com/tx/49gGX9qsiPP8wKqHyCRkv1G41aEdTcgW8F59ZyeXx4gnEocp1C1MaABCerx2zovjiJs3LnVnqZPfppUoDTagprw3?cluster=devnet), and recorded `0` page exceptions across all four flows:

| Step | Browser scenario | Relayer / fee payer | Devnet tx signature | Slot | Settlement CU | Wall time | Verified outcome |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 1 | Automatic transfer (built-in public Kora) | `https://aspis.djbmaths.uk/relay/devnet` (`EtyH7jPd...`) | [4bg2b21V...](https://explorer.solana.com/tx/4bg2b21V3LTaUERgbfJKxQDJHXKYTXKM2Yx89G1YkXWugfNZAiGNfQ98MXkeLdfmPKRvqj47mBgYGPwHBfkaRCnP?cluster=devnet) | 539107362 | 1,158,741 | 17.53 s | `mode: "auto"`, `relayer_protocol: "kora"`, proof `3.28` s |
| 2 | Automatic withdrawal to empty (`0 SOL`) destination | `https://aspis.djbmaths.uk/relay/devnet` (`EtyH7jPd...`) | [u7pVq8c9...](https://explorer.solana.com/tx/u7pVq8c9P1YtFmgjaEX5y5rzvqYRkhC9nekisX97WLGwizQy9Kpkp4Q5ub29t3fZTMwstUA1WhWKYsMkvqBt1Mg?cluster=devnet) | 539107471 | 1,156,934 | 23.04 s | Empty destination `BTeXRJdX...` received `30,000,000` lamports |
| 3 | Relayer-down Automatic transfer fallback | Self-submit (`3883gPYo...` ephemeral funded by user) | [kRG9JJzB...](https://explorer.solana.com/tx/kRG9JJzBp2PYz7saL2guVPfvotGE6PfP19snWkzz3vccKgWNfBm8pERmZfL8mnULSzPKx57Bwbf7jkUmBAouC2d?cluster=devnet) | 539107564 | 1,153,980 | 22.53 s | Privacy notice shown on send screen and receipt; staging closed and swept |
| 4 | Relayer-down withdrawal dialog -> **Destination pays its own fee** | Funded by `8LYpdoNm...` ([5Suwn93A...](https://explorer.solana.com/tx/5Suwn93AAYTaCEYcdRf69jbm4KibS7jCdFDESrR9yd259pPYFpjSUHQSwz8n1GXRE3JFxGKkGNxCJ4CQbfWirYkK?cluster=devnet)), settle payer `da5tHbjN...` | [4i8k1RQ6...](https://explorer.solana.com/tx/4i8k1RQ6ESiZ6mdS4L1rQvpBq1qDGDmSye6f38vPsYYVpBB1ehpBLvHcYBxpGpKSwzjaPL8znHxSxxQPQ4AVtD8p?cluster=devnet) | 539107673 | 1,158,535 | 20.03 s | Dialog opened with linkage warning for depositing wallet `2Bgk...tpnW`, Retry, and Destination-pays visible (`dest_balance: 600,000,000`); net delta `+19,426,800` lamports (`20M - 573,200`); depositor absent from both fund and verify signers |

### 3.3 Edgenet ML-DSA-44 browser Automatic mode via public HTTPS (`browser_edgenet_public_r17.json`)

Headless Chromium loaded the Edgenet PQ WASM bundle (`2,383,301` B, SHA-256 `6e6d4572...`), received `0.250 SOL` via ML-DSA-44 v2 deposit (`342330bc21314ead...`, slot `3563165`, `739,692` CU, `4,238` B wire), and completed all four checks with `0` page exceptions. Every confirmed transaction was wire-audited at `maxSupportedTransactionVersion: 2`: `version == 2`, `all_mldsa44 == true`, and `ed25519_signers == 0`.

| Step | Edgenet ML-DSA-44 scenario | Relayer / fee payer | Edgenet tx signature | Slot | Settlement CU | Wire bytes | Wall time | Verified outcome |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 1 | Automatic transfer (built-in public Edgenet Kora) | `https://aspis.djbmaths.uk/relay/edgenet` (`DfafNtyZ...`) | `3fe219f90c936a8c08e95adafc0e1ba92989bc9273da3283288aa8cf7d353ade` | 3563221 | 1,153,175 | 6,397 B | 9.02 s | 16 parallel ML-DSA-44 upload chunks; 100% ML-DSA-44 v2 |
| 2 | Automatic withdrawal to empty (`0 SOL`) ML-DSA-44 destination | `https://aspis.djbmaths.uk/relay/edgenet` (`DfafNtyZ...`) | `356f8aeac362552a44b73da169ba3a5cce40a88ff6ee1d07e1f6dec218b04dab` | 3563290 | 1,157,590 | 5,182 B | 10.02 s | Empty destination `DxRrfdEF...` received `30,000,000` lamports |
| 3 | Relayer-down ML-DSA-44 transfer fallback | Self-submit (`2EwiRyCb...` ephemeral funded by ML-DSA-44 user) | `a1dd1b7243d55d90adcee126cecb66717f7f1979affafc3ade34e861d6e8bea4` | 3563356 | 1,153,487 | 6,331 B | 10.02 s | Fund (`3,902` B), settle (`6,331` B), close, and sweep all 100% ML-DSA-44 v2 |
| 4 | Relayer-down withdrawal dialog (low-balance destination `0.030 SOL`) | Dialog shown, never silently submitted | none | n/a | n/a | n/a | < 1 s | Dialog shown with linkage warning for `13oE...nuUF` and Retry; Destination-pays button hidden because `30,000,000 < 180,000,000` |

### 3.4 Standalone `relayer_v2`, parallel Kora, negative `-32001`, and orphan sweeper (`devnet_cli_r17.json`, `devnet_browser_r17.json`)

The earlier R17 devnet verification runs remain committed in `docs/v2-128/r17/evidence/` and establish the standalone `relayer_v2` path, the free-mode parallel Kora speedup (`38.00` s vs `85.28` s sequential, `12.20` s upload stage), the paid-mode gateway negative rejection (`-32001` on an unauthorised transaction), the orphan-staging sweeper closing two abandoned staging accounts in one transaction (`5uskfEEp...`, recovering `175,723,300` net lamports = `175,728,300 - 5,000`), and the empty-list (`relayers: []`) browser self-submit path (`3NV5KCc6...`, `1,152,309` CU).

## 4. Verification suite and resource log

All Rust release builds, unit tests, LiteSVM checks, and devnet/Edgenet runners executed on `BUILD_HOST` inside `systemd-run --user --scope` with `MemorySwapMax=0` (`MemoryHigh=6G` / `MemoryMax=8G` for builds and tests, `3G` / `4G` for network runners, `-j2`), recording zero swap usage across every step (`docs/v2-128/r17/evidence/runs-r17.tsv`).

| Step | Exit | Wall time | Peak RSS | Swap | Summary |
| --- | --- | --- | --- | --- | --- |
| `kora_build_r2` | 0 | 440.82 s | 1,417,844 KiB | 0 | Upstream stock Kora v3.1.0 (`ac3b17f8`) release binary |
| `kora_mldsa44_build` | 0 | 3.87 s | 212,544 KiB | 0 | Edgenet ML-DSA-44 Kora RPC signer (`kora_mldsa44_signer`) |
| `wallet_unit2` | 0 | 80.33 s | 550,992 KiB | 0 | `v2-browser-wallet --lib` release unit tests |
| `relayer_unit2` | 0 | 42.95 s | 457,536 KiB | 0 | `relayer_v2` unit tests (CORS and Registry auto-detect) |
| `cli_unit2` | 0 | 62.30 s | 564,764 KiB | 0 | `cli_wallet_v2` unit tests (Automatic, cheapest relayer, withdrawal guards, destination-pays) |
| `build_service2` | 0 | 4.45 s | 300,924 KiB | 0 | Release build of `relayer_v2`, `setup_v2`, `keeper_v2`, `cosigner_v2` |
| `build_cli2` | 0 | 6.47 s | 449,260 KiB | 0 | Final release build of `cli_wallet_v2` |
| `build_wasm_prod2` | 0 | 9.74 s | 429,816 KiB | 0 | Final stable `+simd128,+bulk-memory` production WASM build |
| `bindgen_prod2` | 0 | 0.10 s | 131,396 KiB | 0 | `wasm-bindgen` production output (`2,451,013` B, `0` leaks) |
| `build_wasm_pq` | 0 | 96.90 s | 647,316 KiB | 0 | Edgenet ML-DSA-44 browser WASM build (`2,383,301` B, `0` leaks) |
| `bindgen_pq` | 0 | 0.10 s | 134,468 KiB | 0 | `wasm-bindgen` Edgenet PQ output |
| `wallet17_litesvm` | 0 | 24.96 s | 117,720 KiB | 0 | Full LiteSVM lifecycle on V2-PIN-9 ELFs (`1,164,713` / `1,162,437` / `1,167,614` CU) |
| `devnet_cli_auto` | 0 | 301.09 s | 44,204 KiB | 0 | All 7 devnet CLI Automatic, cheapest-relayer, fallback, guard, and destination-pays checks |
| `browser_devnet_public` | 0 | 148.94 s | 104,856 KiB | 0 | Headless Chromium devnet public-HTTPS Automatic + fallback + destination-pays (`0` exceptions) |
| `browser_edgenet_public` | 0 | 70.02 s | 105,412 KiB | 0 | Headless Chromium Edgenet ML-DSA-44 public-HTTPS Automatic + fallback + dialog (`0` exceptions) |

Locally with Node v22, `docs/v2-128/pin_check_r17.sh` passed `9 / 9` checks (reconstructing all 16 files in `r17-sources.sha256`, confirming all 22 V2-PIN-9 `crates/` and `programs/` files are byte-identical, confirming mainnet default relayers are empty with zero owner hosts in relayer/gateway/sweeper/templates, running all 9 browser JavaScript unit suites with `42 / 42` tests passing, and cross-checking every committed receipt). `docs/v2-128/pin_check9.sh` also passed `7 / 7` checks unchanged.

## 5. Client R17 artefact hashes

Every client binary below was built from the exact source tree pinned by `docs/v2-128/r17/r17-sources.sha256` on top of V2-PIN-9 (`docs/v2-128/r17/evidence/native-bins-r17.tsv`, `docs/v2-128/r17/evidence/wasm-prod-r17.tsv`).

| Artefact | Bytes | SHA-256 | Notes |
| --- | --- | --- | --- |
| `cli_wallet_v2` | 4,210,688 | `3db75b397e9af957ff56f0cfb930cbea26c40bfe3b1b79b7a4949487b54174ce` | Release CLI with Automatic mode, Kora, `--destination-pays`, linkage guard |
| `relayer_v2` | 2,417,640 | `a6f1f57c6ddc7bf1a30fbf35ca600262c4a04c0439102ceb26db479c0f0f6157` | Release open-source relayer (secondary option; Registry auto-detect, CORS) |
| `setup_v2` | 1,091,560 | `1e666530e744b5b665045f8f7c47024609c07246bbf5c72ea4e8c4797802d0f8` | Release pool setup binary |
| `keeper_v2` | 1,338,624 | `f56cb5645212542bd8de0592f443dc5daf5860353bdb5fe2b9b48289825e53e7` | Release keeper binary |
| `cosigner_v2` | 1,259,696 | `07cd5e9024c39d26e1a7267d3fc06fdd829ca372ec7786a509504299e3b4aa2b` | Release cosigner binary |
| `v2_browser_wallet_bg.wasm` (devnet/prod) | 2,451,013 | `f5e204d70d5d94ee9ac79d6c8392ac9d2b121d869e60ae337bdab735e4747f2d` | Production WASM, SRI `sha256-9eIE1w1dlO6ax51sg5KsnSsSHYaeYK4ze9q3NeR0fy0=` |
| `v2_browser_wallet_bg.wasm` (Edgenet PQ) | 2,383,301 | `6e6d4572ef6c91c277100dbdaf544a3b0620fbcc38d4eae919eba0c5ded5db23` | Edgenet ML-DSA-44 WASM, SRI `sha256-bm1Fcu9skcJ3EA29r1RKOwYg+8w41OrpGeugxd7V2yM=` |
| `kora` (upstream v3.1.0 `ac3b17f8`) | 48,797,112 | `4b1da55655fd815fa28670da39ab618e718bc428539c2d7eb45462552c96c5b7` | Unmodified Solana Foundation Kora binary serving `/relay/devnet` |
| `kora_mldsa44_signer` | 1,055,904 | `4747041d3461732af0fc3b6493f2b63238f3333623ed63a69529bd813b16aa47` | ML-DSA-44 Kora RPC signer serving `/relay/edgenet` |

## 6. Where this comes from

- **Reproducible overlays and checkers**: `docs/v2-128/r17/v2_wallet17.py`, `docs/v2-128/r17/edgenet_browser_r17_overlay.py`, `docs/v2-128/r17/r17-sources.sha256`, `docs/v2-128/pin_check_r17.sh`, and `docs/v2-128/pin_check9.sh` (built on pinned base commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc` plus V2-PIN-9 overlays).
- **Client and Kora operator tools**: `docs/v2-128/r17/self_submit_v1.rs`, `docs/v2-128/r17/relayer-config.js`, `docs/v2-128/r17/relayer-config.test.mjs`, `docs/v2-128/r17/kora_aspis_gateway.py`, `docs/v2-128/r17/kora_orphan_sweeper.py`, `docs/v2-128/r17/kora_mldsa44_signer.rs`, `docs/v2-128/r17/run_kora_gateway.sh`, `docs/v2-128/r17/run_relayer.sh`, and templates `kora.example.toml`, `signers.example.toml`, `kora-gateway.example.json`, `relayer.example.json`.
- **Operator documentation and background**: `docs/v2-128/RUN-A-RELAYER.md` and `docs/v2-128/RELAYFACTS.md`.
- **Verification runners and receipts**: `docs/v2-128/r17/run_devnet_r17_auto.py`, `docs/v2-128/r17/run_browser_devnet_public_r17.py`, `docs/v2-128/r17/run_browser_edgenet_public_r17.py`, `docs/v2-128/r17/run_devnet_r17.py`, `docs/v2-128/r17/run_browser_r17.py`, and `docs/v2-128/r17/evidence/`.
