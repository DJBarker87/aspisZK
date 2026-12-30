# V2-PIN-8-EDGENET: split-key wallet payments and watch-only verification on Edgenet

This record covers the [V2-PIN-8](V2-PIN-8.md) split-nullifier-key deployment and client R16 wallet run on Anza's Edgenet (`solana-core` 5.0.0-alpha.2, genesis `AE5oKD8UMTERYvmqBFaUepp6YFXUHzaeZfsxm4swKqFC`, `https://edgenet.solana.com`) using throwaway keys. The deployment puts a fresh upgradeable V2-PIN-8 verifier and a fresh upgradeable Pool program on chain while reusing the verified Registry, Upload, and carrier programs from [EDGENET7](EDGENET7.md), because those binaries are unchanged and share no mutable state across distinct Pool program IDs. The Pool binary differs from V2-PIN-8 only in one 32-byte constant naming the Edgenet delivery carrier program, as in [EDGENET2](EDGENET2.md) and [EDGENET7](EDGENET7.md). The SPL pool uses a freshly generated SPL mint whose derived Pool vault authority PDA has canonical bump 241, exercising the stored-bump settlement path on chain. Nothing under `pin24/` was altered, and no Edgenet key or transaction touched devnet or mainnet.

Quantities below are measured on Edgenet unless marked as derived by arithmetic or taken from a LiteSVM reference. All builds, deployment steps, and wallet services ran on `BUILD_HOST` inside `MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0` scopes with `-j 2` (and `4G`/`6G` scopes for deployment and program closure). Every JSON-RPC call from deployment, setup, wallet, service, and closure processes passed through [edgenet8/rpc_throttle.py](edgenet8/rpc_throttle.py), a loopback forwarder to `https://edgenet.solana.com` with 0.15 s spacing (0.30 s for `getTransaction` and `getSignaturesForAddress`), recording 2,109 requests with zero retries and zero HTTP 429 responses. The metadata CLI requires websockets and spoke to the Edgenet endpoint directly.

## 1. Result

On both the native SOL pool and the bump-241 SPL pool, wallet A (`--mode random`, `scheme = split-v1`, `note_format = v2-pin8`) deposited 2,000 units and sent wallet B two private transfers (500 units at relayer fee 37 and 400 units at fee 0), and wallet B withdrew twice (200 units at fee 37 and 150 units at fee 0), all under `--expiry-window 900`. Each settlement verified the 65,372-byte split-key proof and updated pool custody in one transaction after proof staging, with the carrier instruction (`ASC8` version 2, 1,608 bytes for transfers and 360 bytes for withdrawals) placed directly ahead of the Pool instruction. Wallet B's `scan` recovered both delivered notes on each pool (900 units, `skipped_payloads` 0, zero warnings), and empty stores reinitialised from the 24-word recovery phrases recovered A = 1,063 and B = 513 (with 2 spent notes each) on both pools from chain data alone.

On both pools, wallet A exported its `aspisfvk2:` full viewing key and initialised a separate watch-only store (`split-watch-fvk`, `watch_only = true`). Each watch-only store matched wallet A's receiving address, issued v4 receiving address `k = 0` (`aspis1...`, 2,024 characters), and refused `deposit`, `transfer`, and `withdraw` (exit code 1 on all three attempts per pool, vault balance unchanged). After wallet A completed both transfers, scanning with the watch-only store recovered the exact unspent balance (1,063 units) and detected both spent notes by recomputing nullifiers locally (`spent_status = "tracked by nullifier (full viewing key)"`, `spent_notes = 2`, `skipped_payloads = 0`).

Peak measured compute across all eight settlements was `1,255,209` CU on the bump-241 SPL fee-37 withdrawal, leaving `44,791` CU below 1,300,000.

| Item | SOL pool | SPL pool (authority bump 241) |
|---|---|---|
| Master version bytes (offsets 4 and 20) | 5, 5 | 5, 5 |
| Master byte 50 (`vault_authority_bump`) | 0 | 241 |
| Wallet B after receiving (`scan`, before withdrawals) | 900 (500 + 400) | 900 (500 + 400) |
| Watch-only `aspisfvk2:` scan (unspent / spent detected) | 1,063 / 2 | 1,063 / 2 |
| Wallet A, fresh store, phrase rescan | 1,063 (2 spent) | 1,063 (2 spent) |
| Wallet B, fresh store, phrase rescan | 513 (2 spent) | 513 (2 spent) |
| Destination of the fee-37 withdrawal | 200,000,000 lamports | 200,000 raw units |
| Destination of the fee-0 withdrawal | 150,000,000 lamports | 150,000 raw units |
| Vault after the main run | 1,584,890,880 lamports | 1,584,000 raw units |

The SPL vault holds `(8 + 2000 - 37 - 200 - 37 - 150) × 1,000 = 1,584,000` raw units (derived, including the 8 units provisioned across the eight lanes during setup), and the SOL vault holds the same count in units of 1,000,000 lamports plus 890,880 lamports of rent minimum.

## 2. Programs and pools

Explorer links use `https://explorer.solana.com/address/ADDRESS?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com`. All six programs remain upgradeable under one throwaway payer and upgrade authority (`CoszfFxN7jMJaoSxupBJySjZbF7F2X3oyugKVNF6PJaR`), so both pools use the Registry V1 verifier policy branch (`IMMUTABLE_REGISTRY` only) and deployment domain `8200b5a37070e66283f8e05197534257ec9abe2c80b761bb1b6167e681ed9d64` (`SHA-256("aspis:v2-pin8:nksplit:deployment-domain:v8")`).

| Program | Status | Program ID | ELF bytes | ELF SHA-256 | PIN-8 SHA-256 (prefix) |
|---|---|---|---:|---|---|
| Pool (carrier variant) | Fresh | [`DCYbg7orCQXxXf1Dp6v1gf43zfovaLDKnR4w9gfCYpCH`](https://explorer.solana.com/address/DCYbg7orCQXxXf1Dp6v1gf43zfovaLDKnR4w9gfCYpCH?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com) | 313,712 | `b8d21d27ced28fb7d0ec5130300744f2fc8a52e7432d1cd567cba0e99a6c2382` | `6e7e3627` |
| Verifier (ID-bound, profile N) | Fresh | [`8rmjPd2WHTAjfwMT6wWVKHUFq4x5NckJj6XDftSdJJkK`](https://explorer.solana.com/address/8rmjPd2WHTAjfwMT6wWVKHUFq4x5NckJj6XDftSdJJkK?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com) | 984,848 | `262119606f231fc9823088832de2c491af553efa0c8621458c1725de64358dc7` | `391ae187` (unbound) |
| Registry (profile N) | Reused from EDGENET7 | [`7FxMeg77MsboCXZo5fdnyWC5pFvu1FynGvoYN1YedqaB`](https://explorer.solana.com/address/7FxMeg77MsboCXZo5fdnyWC5pFvu1FynGvoYN1YedqaB?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com) | 179,312 | `0ff3ed91a16fe3b3a30e5a3a6eec09dba9f4d10827c04fc4ec0966d97d01c328` | `0ff3ed91` (identical) |
| Upload (profile N) | Reused from EDGENET7 | [`J9CZ4iZEWp7Zzto7EYBDL4nHVxDNHvgrgiZeouiJA9Kk`](https://explorer.solana.com/address/J9CZ4iZEWp7Zzto7EYBDL4nHVxDNHvgrgiZeouiJA9Kk?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com) | 19,512 | `cd59a36ca0425310b96e25a7908f2bdd6bb848af65ac9b324bcea10c7ac7071f` | `cd59a36c` (identical) |
| Carrier (`spl-noop` 1.0.0) | Reused from EDGENET7 | [`8S1SeaovDNeKLjb7TjbRmJPBsDhbLeobbLBsf8QjLwSu`](https://explorer.solana.com/address/8S1SeaovDNeKLjb7TjbRmJPBsDhbLeobbLBsf8QjLwSu?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com) | 15,408 | `36fc201be75f111077449c2b9e49928e01e0c44bf4612963992bc0634875953b` | outside pin |

The second copy of `spl-noop` at `FQrLj7aN5xb8vWxqbZ22FgBJntocSWyTnqj1hUBuCzbg` serves the `wrong_carrier` negative. The SOL pool master is `AETN5yJFfRKJodvbGhk77gKeKbfr6gfR5FBRvHpqfHJZ` (vault `8sg66CYHfYUHbmKYEAYAXf5q9J1thdxGGDEownCrSeCb`). The SPL pool master is `3n414ZC7b5qsHcZ9VMNvpf1csvkcpLLNUPv6TAHQrJ5X` (vault `5StpBFfp4ncFdu8B2gxWucs5HEZGAZV9hrvbG1zfjqLw`, mint `DT59NC3T2toTGfjBCcyqpMXmp7e2aA4eb7aJrjEVquRb`, vault authority `66fGeu9GhuUNmsvHw5qLFT9wKsB6c4SGN7iFkGfbURQq`, canonical bump 241 found in 37,377 trials by [devnet7/grind_mint_bump241.py](devnet7/grind_mint_bump241.py) and recorded in [edgenet8/evidence/spl_mint_241.json](edgenet8/evidence/spl_mint_241.json)).

I patched the pinned V2-PIN-8 Pool source with [edgenet2/edgenet_carrier_overlay.py](edgenet2/edgenet_carrier_overlay.py) unchanged. The source diff touches only the 32-byte carrier array and its comment line in `delivery_digest.rs` ([edgenet8/evidence/carrier_constant.diff](edgenet8/evidence/carrier_constant.diff)), and the compiled Pool ELF differs from the pinned V2-PIN-8 Pool binary (`6e7e3627`) in 32 bytes. Rebuilding the unbound verifier from `src8n` under profile N reproduced `391ae187cd982b8e549980a03da15470a81ebce8fa7376c2bb27f1abd5f1a59b` (984,848 bytes, zero frame diagnostics) bit for bit, and binding `ASPIS_R1_POOL_PROGRAM_ID` and `ASPIS_R1_REGISTRY_PROGRAM_ID` modified bytes solely inside the 64-byte binding window at file offsets `0xf0` to `0x12f` (63 differing bytes because one byte coincided with the unbound constant, zero frame diagnostics). All six programs were dumped from chain and matched the local ELFs both after deployment ([edgenet8/evidence/verify_elfs.log](edgenet8/evidence/verify_elfs.log)) and again after writing program metadata ([edgenet8/evidence/verify_elfs_postmeta.log](edgenet8/evidence/verify_elfs_postmeta.log)).

Deploying the fresh Pool and Verifier took 37.24 s (manifest in [edgenet8/evidence/deploy_manifest.json](edgenet8/evidence/deploy_manifest.json)). Pool setup (`setup_v2`, Registry V1 lifecycle, activation delay 400 slots) measured `AS2I` at 106,682 CU (SOL) and 136,824 CU (SPL), `AS2D` provisioning peak at 750,536 CU (SOL) and 755,083 CU (SPL), and `AS2C` checkpoint 0 at 265,593 CU (SOL) and 267,080 CU (SPL). Reading both master accounts after setup confirmed 384-byte `ASM8` headers with version 5 at offsets 4 and 20 and `vault_authority_bump` 0 (SOL) and 241 (SPL) at offset 50 ([edgenet8/evidence/masters_check.json](edgenet8/evidence/masters_check.json)).

## 3. Edgenet-only client overlays

Each overlay asserts exact match counts on a disposable copy of the pinned V2-PIN-8 and client R16 source tree (reconstructed through `pin18/v2_pin6.py --mode client`, `pin20/v2_wallet13.py`, `pin22/v2_wallet14.py`, `vaultbump/client.py`, `pin23/v2_wallet15.py`, and `pin24/v2_wallet16.py`, verified against all 38 entries in `pin24/pin24-sources.sha256`). The combined client diff is [edgenet8/evidence/client_edgenet.diff](edgenet8/evidence/client_edgenet.diff).

| Overlay | Purpose |
|---|---|
| [edgenet3/edgenet_wallet_overlay.py](edgenet3/edgenet_wallet_overlay.py) | Replaces the SPL Noop program ID constant with the deployed Edgenet carrier ID in the statement crate, the three wallet-side copies, and `cli-wallet` |
| [edgenet8/edgenet_cli_overlay8.py](edgenet8/edgenet_cli_overlay8.py) | Replaces `getProgramAccounts` (Edgenet returns `-32601`) with `getMultipleAccounts` on the eight lane PDAs, derives spent nullifiers from finalised `ASQ2` transactions so both spending and watch-only `aspisfvk2:` scans match on-chain markers, and answers `verify_settlement_24` via a single `getAccountInfo` on the expected marker PDA using `self.commitment()` |
| [edgenet8/edgenet_relayer_overlay8.py](edgenet8/edgenet_relayer_overlay8.py) | Uses Registry V1 and Entry V1 address derivation in `relayer_v2`, and simulates return data when `fetch_meta` is set and Edgenet transaction metadata omits `returnData` |
| [edgenet8/edgenet_setup_overlay8.py](edgenet8/edgenet_setup_overlay8.py) | Runs the Registry V1 setup lifecycle with `IMMUTABLE_REGISTRY` only and loads `private/spl_mint.key` when present so `setup_v2` creates the bump-241 SPL mint directly |

As in EDGENET7, the Edgenet CLI overlay reveals one nullifier-marker address per spend to the RPC node in place of the bulk marker scan.

## 4. Payments (measured, one transaction each after staging)

Chain CU is `computeUnitsConsumed` from `getTransaction` at `finalized` commitment, and wall time covers the full CLI invocation. Raw outputs and collected chain records live in [edgenet8/evidence/results8.json](edgenet8/evidence/results8.json) and [edgenet8/evidence/edgenet8_evidence.json](edgenet8/evidence/edgenet8_evidence.json), with binary hashes in [edgenet8/evidence/bins.sha](edgenet8/evidence/bins.sha).

| Pool | Operation | CU | Headroom to 1,300,000 | Proof (s) | Wall (s) | Slot | Signature |
|---|---|---:|---:|---:|---:|---:|---|
| SOL | deposit 2000 | `742,925` | `557,075` | - | 5.153 | 2656547 | [`4o68CTXkjhXhg8zy…`](https://explorer.solana.com/tx/4o68CTXkjhXhg8zy8b9cLEpsAFFaYZuvMQsf4WTPR33RhF6498Q67u7brnvvVCPy3n9Bp5Mv3Sc2krqQkDzBHMNv?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com) |
| SOL | transfer fee37 500 | `1,239,192` | `60,808` | 5.981 | 11.790 | 2656637 | [`b7vYUBidqopFBBub…`](https://explorer.solana.com/tx/b7vYUBidqopFBBuborjuA8a2szRLKjB8N28RtsNDk6a5jqB5xanGVtWuFfyqnQrJJHfkrpH1RKKugupbB5GK4fz?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com) |
| SOL | transfer fee0 400 | `1,237,487` | `62,513` | 5.884 | 12.409 | 2656715 | [`ZoWSTVjevjHNF5jq…`](https://explorer.solana.com/tx/ZoWSTVjevjHNF5jqhbxZc1hZTxtssMZ8EW3wk9t2xXQpv1unFmPCveb9e6KNTG3sQ4q8oz9nMei12LzKNdLCw8r?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com) |
| SOL | withdraw fee37 200 | `1,245,566` | `54,434` | 5.915 | 12.193 | 2656817 | [`2EFRFAbzd2vpwGyc…`](https://explorer.solana.com/tx/2EFRFAbzd2vpwGych4vxSZNHN6KBYMBAY5dk4HNwCDafPo79krE1kFHzjBnT42HhMxfgunrMYX4yEWssN8geLUi7?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com) |
| SOL | withdraw fee0 150 | `1,240,934` | `59,066` | 5.936 | 12.186 | 2656974 | [`2HaxgqtmYY9AWLfS…`](https://explorer.solana.com/tx/2HaxgqtmYY9AWLfSKzvCAxupT67JXusxp58mLUJALUk4KGvS9BhgYz5xPEeDsapqybVKtcVSjbtzGYbUdU3ssV6B?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com) |
| SPL | deposit 2000 | `751,404` | `548,596` | - | 5.916 | 2657115 | [`bjLHFYWxCe6GXxRc…`](https://explorer.solana.com/tx/bjLHFYWxCe6GXxRcLYWPYNLWBMGaKTDEGLALPPkKURT14NQgNBw3sCWzEMFWsEShABdU6aRVfyCaR3y3iiGccDU?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com) |
| SPL | transfer fee37 500 | `1,250,616` | `49,384` | 5.851 | 11.631 | 2657285 | [`5QcyXU8HY5Kn6jCx…`](https://explorer.solana.com/tx/5QcyXU8HY5Kn6jCxerLEobNWgiY8PsRqgDpd7E8xT2xhJrXV23Cb3TAvY1YU3aigzeMqWjPWvq7WGcjm7fUwBqqP?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com) |
| SPL | transfer fee0 400 | `1,237,952` | `62,048` | 5.949 | 12.154 | 2657362 | [`5TiSu8CidP5ZajcU…`](https://explorer.solana.com/tx/5TiSu8CidP5ZajcUzuXFx3DAQk2q371PYuduDpFV2Dc3fBWUP45hk1PPFA2h1M2Ftz7wKyDhKESE94qCAz8yDKv3?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com) |
| SPL | withdraw fee37 200 | `1,255,209` | `44,791` | 5.863 | 11.711 | 2657462 | [`58P1Y3CP29jKrtEe…`](https://explorer.solana.com/tx/58P1Y3CP29jKrtEeah4CqfZKjV8fJyt1eGDbmdzYM8Kb5gn9fUKGXXGsxfyksZW66tu2M1yzjcDfzmTCQeEez7vJ?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com) |
| SPL | withdraw fee0 150 | `1,247,563` | `52,437` | 5.851 | 11.863 | 2657537 | [`45c8BbV7FCmaKABm…`](https://explorer.solana.com/tx/45c8BbV7FCmaKABm9WCjYARd88vgkdPrvrz648ZeYFrSRX7mAEmBU9mHfU3S3Bqydr431S86cWgwcBdmwygdLX6U?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com) |

All eight settlements fall below the V2-PIN-8 bump-241 LiteSVM Registry V1 peak of `1,261,157` CU (LiteSVM reference, [V2-PIN-8.md](V2-PIN-8.md)). Every transfer carried two X-Wing ciphertexts (1,608-byte `ASC8` v2 carrier) and every withdrawal carried one (360-byte `ASC8` v2 carrier), placed immediately before the Pool instruction. Client R14 parallel staging and R15 fast-payment overlap brought settlement CLI wall times down from 22.34–24.59 s in EDGENET7 to 11.63–12.41 s here.

### Watch-only `aspisfvk2:` wallet check (measured)

On both pools, wallet A exported its `aspisfvk2:` key immediately after initialisation, created a separate watch-only store (`split-watch-fvk`), issued v4 receiving address `k = 0`, attempted all three spend operations (`deposit`, `transfer`, `withdraw`), and scanned after wallet A's two private transfers had settled.

| Pool | Scheme | Receiving address match | Issued v4 address (`k=0`, len) | Spend refusals (`dep`/`tr`/`wd`) | Vault unchanged | Watch-only `scan` unspent | Spent detected by nullifier | `skipped_payloads` |
|---|---|---|---|---|---|---:|---:|---:|
| SOL | `split-watch-fvk` | yes | `aspis1qj8x4pcr99…` (2,024) | 1 / 1 / 1 | yes | 1,063 | 2 | 0 |
| SPL | `split-watch-fvk` | yes | `aspis1qjr65k6k9v…` (2,024) | 1 / 1 / 1 | yes | 1,063 | 2 | 0 |

## 5. Negatives and retired width-8 instructions

Payment negatives ran through [edgenet8/neg8.py](edgenet8/neg8.py) against a separate relayer built from [edgenet8/edgenet_negative_relayer_overlay8.py](edgenet8/edgenet_negative_relayer_overlay8.py), which sets `skipPreflight = true` in `send_v1_tx_inner` and reads an optional carrier override from `ASPIS_NEG_CARRIER`. On each pool, a fresh wallet deposited 600 units, its store was cloned three times, and each copy attempted a 100-unit transfer at fee 0. Before and after every rejected transaction, lamports and SHA-256 digests of the master, eight lanes, and vault remained identical (`protected_unchanged = true` in [edgenet8/evidence/neg8.json](edgenet8/evidence/neg8.json)). Error `0x4153203B` (`1095966779`) is `PaymentExpired`, and `0x41532038` (`1095966776`) is `InvalidDeliveryCarrier`.

| Pool | Case | Error | CU | State unchanged | Signature |
|---|---|---|---:|---|---|
| SOL | `expiry` | `1095966779` (`0x4153203B`) | `14,037` | yes | [`59ejywpteQr7xibS…`](https://explorer.solana.com/tx/59ejywpteQr7xibSnPqz6vDxXQzs7akh2WwkrB47PKCgsYBq4ki3uE3pEdy4MAko6d9SVFFZJUEaHsoXfVzcdG37?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com) |
| SOL | `wrong_carrier` | `1095966776` (`0x41532038`) | `17,467` | yes | [`3DtzV66ZuXCj6kMp…`](https://explorer.solana.com/tx/3DtzV66ZuXCj6kMpQiYTs93pTay668rAQFMm55c4zjnoSY4bva8MWcLVLXKnWTv9jPvbPQEsdb4kCHdZFXh7c8Mm?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com) |
| SOL | `old_noop_carrier` | `ProgramAccountNotFound` | `0` | yes | [`37UW4Y6sMKGyQfzB…`](https://explorer.solana.com/tx/37UW4Y6sMKGyQfzBF1LwaJ1WSkacj1BENLuqALrgBqPRvYwbJhu7JXACLjsZzj13W13swiajwWfaTPDXcmUUSJ3z?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com) |
| SPL | `expiry` | `1095966779` (`0x4153203B`) | `14,134` | yes | [`2GgTGxFg6eCfhmPh…`](https://explorer.solana.com/tx/2GgTGxFg6eCfhmPhZEXUVqoYkQCjZePsaXZxn5GEf9zNTvwMYM2DmnHgKwfdsz6nw8pV5zETjji6M45yGiYt3NGJ?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com) |
| SPL | `wrong_carrier` | `1095966776` (`0x41532038`) | `17,548` | yes | [`5WDDNdXywJav5fJ5…`](https://explorer.solana.com/tx/5WDDNdXywJav5fJ5p33oge2XVmNCkVw9nJknjTtvz8VUTBHWM4QxrfncLz365Djc3bj7mc6gcqxjUwpG6u7zPFN7?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com) |
| SPL | `old_noop_carrier` | `ProgramAccountNotFound` | `0` | yes | [`4tSBPNDZDWdka6yX…`](https://explorer.solana.com/tx/4tSBPNDZDWdka6yXSkBji8pA5Df1W7it23iYhKw1F7srnSMYMjTRjadnaFj15L99zTCUh2t5zNVHus2Mn3A3kdoR?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com) |

Retired width-8 instructions ran on chain against the SOL pool and the V2-PIN-8 verifier through [edgenet8/retired8.py](edgenet8/retired8.py) ([edgenet8/evidence/retired8.json](edgenet8/evidence/retired8.json)). All seven cases failed with `InvalidInstructionData` and left protected accounts unchanged.

| Case | Error | CU | State unchanged | Signature |
|---|---|---:|---|---|
| `retired_pool_as8i` | `InvalidInstructionData` | `2,578` | yes | [`5gbcEwYZu91hE28h…`](https://explorer.solana.com/tx/5gbcEwYZu91hE28hRd4djcC4foZTR213wyGMFCSTpSPWFRBPGwjxxw8wy6PC5f9TGGvPJTxjz2tAxwTWymB8UR8r?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com) |
| `retired_pool_as8c` | `InvalidInstructionData` | `2,594` | yes | [`nxbd7kJWCTKud9La…`](https://explorer.solana.com/tx/nxbd7kJWCTKud9LazeU6LEeMGrcdmGm5y1NJ8Ky3pVj483bKtadqMDkDFvDB9DR31ova21eJMzqmGJ8zThpftzP?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com) |
| `retired_pool_as8d` | `InvalidInstructionData` | `1,518` | yes | [`3CP7fM6rRjeKgnZ4…`](https://explorer.solana.com/tx/3CP7fM6rRjeKgnZ4epvWX1vRZPCbTUDXzcazPaV8gLCnZxPUc81SNLMcbhWZZdZfuXncKN98hY8aAeCPMkmBZwoa?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com) |
| `retired_pool_asq8` | `InvalidInstructionData` | `3,124` | yes | [`jTHZwjb6Z8Ak3MvK…`](https://explorer.solana.com/tx/jTHZwjb6Z8Ak3MvKGAvpBHcMWnEyvNXU3BKFsFLLZYcjy4sLMVe8MwVDqaweGdWrAFoubmqwzPCq8wEPAoEy4zi?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com) |
| `retired_verifier_stage1_3_10` | `InvalidInstructionData` | `28` | yes | [`394GbJAwYYhZQCz2…`](https://explorer.solana.com/tx/394GbJAwYYhZQCz26NttkSmbeYxVw8ZWDJDcxeE4w982y1Ycr3AQMC3t6BZSiboxQQkdPuLsJMUjCACckhujgHJr?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com) |
| `retired_verifier_stage1_3_11` | `InvalidInstructionData` | `28` | yes | [`5mr4TxiSG78qDv2f…`](https://explorer.solana.com/tx/5mr4TxiSG78qDv2faAZNusJAoLsZvyrgfkS58ZtHg4jGK6rc5b4nNvTY7653Gj1xJvxaT23km8WWi5i5SEGjL8Fn?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com) |
| `retired_verifier_asq8` | `InvalidInstructionData` | `36` | yes | [`4NmJKEgZ3vcZ58mU…`](https://explorer.solana.com/tx/4NmJKEgZ3vcZ58mUKUMH1KxYhWkEYM5VyZ2JbVoUmuTfswM6nMpVpNiv4ifsJGc7iqpc2nLbcpoctmp49VmUe1EU?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com) |

No new on-chain code path was introduced relative to V2-PIN-8 (the Pool and verifier differ from the pinned binaries only in compiled constants). The remaining on-chain checks and split-key circuit negatives of V2-PIN-8 are covered in LiteSVM ([V2-PIN-8.md](V2-PIN-8.md)) and on devnet ([DEVNET8.md](DEVNET8.md)).

## 6. Program metadata

The two newly deployed programs (V2-PIN-8 Verifier and Pool) received canonical `security` metadata accounts under the Program Metadata program (`ProgM6JCCvbYkfKqJYHePx4xxSUSqJp7rh8Lyv7nk7S`), written with the upgrade authority via `@solana-program/program-metadata` 0.11.2. Each account carries the program name, `project_url` (`https://github.com/DJBarker87/aspisZK`), `source_code` (`https://github.com/DJBarker87/aspisZK/tree/main`), `contacts` (security contact on chain only, matching EDGENET7), `policy` (repository URL), and `preferred_languages` (`en`), while the JSON source files remain outside this repository. All five accounts (the two fresh accounts and the three reused EDGENET7 accounts) were fetched back with `program-metadata fetch`, decoded cleanly, and matched the written JSON ([edgenet8/evidence/metadata_accounts.json](edgenet8/evidence/metadata_accounts.json)); re-dumping all six program ELFs confirmed zero byte changes.

| Program | Name on chain | Status | Metadata account | Size (bytes) | Rent (lamports) |
|---|---|---|---|---:|---:|
| Verifier | Aspis V2 Verifier (Edgenet test) | Fresh | `nNuUwXu5JQoPN8uEjRjcQGagAJiNcXfXpzmibciQL3Q` | 282 | 2,853,600 |
| Pool | Aspis V2 Pool (Edgenet test) | Fresh | `33M8NaBGTKwfSW8CciGpJkVuLVybwHkJRXPCcZ1mdG2K` | 278 | 2,825,760 |
| Registry | Aspis V2 Registry (Edgenet test) | Reused | `5t7CxHKYNzc2qm6zmdYWwotcnz4cYiVVjSyUoUmeEN9w` | 280 | 2,839,680 |
| Upload | Aspis V2 Upload (Edgenet test) | Reused | `2zZ2SYYHpzwzTF2L7EaaYvmLRj6ECWrzfeSetGgJDxM3` | 278 | 2,825,760 |
| Carrier | Aspis V2 Carrier (Edgenet test) | Reused | `4wEJbf6yviiAYNJTA11tBstejxWc8yUx8f6Ry2a77WN5` | 278 | 2,825,760 |

## 7. Superseded V2-PIN-7 Edgenet programs closed and SOL audit

Once all V2-PIN-8 payments, watch-only checks, negatives, retired-instruction checks, and metadata writes had settled, I closed the two superseded upgradeable V2-PIN-7 Edgenet programs (the PIN-7 Verifier and PIN-7 Pool) via `solana program close`, while leaving the reused Registry, Upload, Carrier, and second no-op programs open and executable. Closing both programs returned `9,006,466,640` lamports (`9.006467` SOL) net to the payer (`9,006,476,640` lamports of ProgramData rent less `10,000` lamports in transaction fees), leaving the two 36-byte program shells (`1,141,440` lamports each) on chain under Loader V3 rules ([edgenet8/evidence/pin7_rent_ledger.close.json](edgenet8/evidence/pin7_rent_ledger.close.json)).

| Program | Closed PIN-7 ID | ProgramData returned net (lamports) | Close transaction |
|---|---|---:|---|
| Verifier | `Hkx3wVe59Lhv2NGP1f2TPBopLDTGEuzcHahSDvQxfVwh` | `6,821,832,040` | [`55wkFuhbPhMpMavw…`](https://explorer.solana.com/tx/55wkFuhbPhMpMavwAEWg59hhkyxx6cggDFEghngjFLi7xsGb541VJKhRS3CbzFg2LVkPPSW8TYsxcZZWAtjUzaF?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com) |
| Pool | `FEUQpFZKo7SwgtWbhF2iRVpWMazeXEDT2WTKEPMcTKgN` | `2,184,634,600` | [`3DuiWmT2wbcGdBfq…`](https://explorer.solana.com/tx/3DuiWmT2wbcGdBfq9qY3Fswz4xKS3sSitECY5yniQmL6wHYCqN5N12aUJNfodd1CKJzzJQvgatFHv5fWXC51AeEt?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com) |

Every tracked deploy buffer from both PIN-7 and PIN-8 was verified closed (`getAccountInfo` null), and all six active PIN-8 programs were verified executable after closure ([edgenet8/evidence/final_audit.json](edgenet8/evidence/final_audit.json)). Starting from `204.587030` SOL in the reused throwaway payer (`CoszfFxN7jMJaoSxupBJySjZbF7F2X3oyugKVNF6PJaR`), the seven throwaway wallets hold `201.576516` SOL in total after the run and PIN-7 closure (payer `119.764006`, governance `3.000000`, funding `39.988520`, user `37.399990`, payout `1.074000`, destination 0 at `0.150000`, destination 37 at `0.200000`), giving a net outlay of `3.010514` SOL (derived) after offsetting `9.006467` SOL recovered from PIN-7 against `9.042669` SOL locked in the two fresh PIN-8 programs (Pool `2.185781`, Verifier `6.856888`), `0.005679` SOL in the two new security metadata accounts, pool PDAs, vaults (`1.584891` SOL in the native vault plus the 600-unit negative deposit), and fees. All six active programs hold `10.650345` SOL in total (`1.250357` Registry, `0.138149` Upload, `0.109585` Carrier, `0.109585` Carrier2, `2.185781` Pool, `6.856888` Verifier), all left open and upgradeable.

## 8. Scope and provenance

This run does not cover the browser wallet, Registry V2 (which requires immutable programs and precludes writing metadata through an upgrade authority), or altered-proof, replay, wrong-destination, and split-key circuit negatives on Edgenet (which are covered on devnet in [DEVNET8.md](DEVNET8.md) and in LiteSVM in [V2-PIN-8.md](V2-PIN-8.md)).

Branch `v2-128-edgenet8`, base Rust commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc`, V2-PIN-8 source check `bash docs/v2-128/pin_check24.sh .` (6 passed, 0 failed). SBF builds used `cargo-build-sbf` tools v1.57, arch v3, `--offline --locked -j 2` (Pool 46.03 s, 656,452 KiB peak RSS; unbound verifier 41.83 s, 649,348 KiB; ID-bound verifier 43.18 s, 649,216 KiB; zero swaps). Services and CLI used Rust 1.94.1, `--release --offline -j 2` (services 92.04 s, 548,052 KiB; CLI 102.67 s, 569,336 KiB; negative relayer 90.46 s, 544,324 KiB; zero swaps). On-chain runs in capped scopes: deployment 37.24 s (26,428 KiB), `setup_sol` 88.90 s (11,440 KiB), `setup_spl` 93.03 s (11,264 KiB), `run_edgenet8` 214.39 s (43,976 KiB), `neg8` 1,278.85 s (44,064 KiB), `retired8` 24.13 s (29,216 KiB), PIN-7 closure 38.94 s (25,528 KiB), all exit 0 with zero swaps. Scratch source and Cargo build target directories on `BUILD_HOST` were deleted after completion; keys, ELFs, binaries, ledgers, logs, and evidence remain. Drivers and collectors: [edgenet8/run_edgenet8.py](edgenet8/run_edgenet8.py), [edgenet8/collect_edgenet8.py](edgenet8/collect_edgenet8.py), [edgenet8/neg8.py](edgenet8/neg8.py), [edgenet8/retired8.py](edgenet8/retired8.py).
