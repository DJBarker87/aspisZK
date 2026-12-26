# Aspis V2-PIN-5 browser wallet on Solana devnet

On 23 December 2026 we ran the Aspis V2 browser wallet (client pin V2-PIN-5R9) end to end against the live V2-PIN-5 devnet deployment described in [DEVNET5.md](DEVNET5.md). A headless Chromium instance loaded the wallet page from the pinned demo server, proved in a multi-threaded WebAssembly worker, and drove thirteen on-chain operations through the pinned relayer and cosigner services: three deposits (two on the native SOL pool, one on the SPL pool), three private transfers and seven withdrawals, with relayer fees of 0 and 37 units on both pools (the SPL private transfer was run at fee 37 only). Every transaction finalised on devnet through the public endpoint `https://api.devnet.solana.com`. The largest verification and settlement transaction used `1,259,850` compute units (`CU`), `40,149` below the `1,299,999` limit set on each transaction. Browser proving took between `3.18` s and `5.47` s per proof, and a payment took between `87.8` s and `103.5` s of step time as reported by the wallet from the start of the flow to the settled result, the remainder being relayer staging of the `66,220`-byte proof through twenty devnet transactions and finalisation of the settlement (the phases were not timed separately, so that split is an estimate from the receipt structure). A fresh Chromium profile with an empty origin-private file system and an empty server index recovered exactly the unspent notes of both wallet accounts in `69.2` s.

This run shows that the pinned wallet and services operate against the deployed programs and that the single-transaction CU bound holds on devnet for the notes and proofs it produced. It does not establish the security target of more than `128` bits of classical attack-work security without grinding. The open obligations are the ones listed in [DEVNET5.md](DEVNET5.md) and [V2-PIN-5.md](V2-PIN-5.md): refinement proofs over the V2-PIN-5 extractions, the rank certificates, the multi-submission campaign bound, and compiler and runtime correspondence.

## 1. What ran

The source tree is the branch `v2-128-browserdevnet` at commit `61da3863c8e`. Before any other step `bash docs/v2-128/pin_check5.sh .` passed `38/38` and `bash docs/v2-128/pin_check15.sh .` passed `10/10`. The services and the WebAssembly module were built on `BUILD_HOST` from a copy of that tree in `systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0` scopes with `-j3`, release profile, `cargo +1.94.1 --offline --locked` for the services and `cargo +stable` with `wasm-bindgen` for the client, using the recipe recorded for the folded client. The service build took `76.9` s (`543,832` KiB peak RSS), the WebAssembly build `71.8` s (`644,704` KiB) and the binding step `0.09` s, all with zero swaps. The driver and Chromium ran in a scope capped at `MemoryHigh=10G`, `MemoryMax=12G`, `MemorySwapMax=0`.

| Artefact | SHA-256 (prefix) | Pinned value in `pin15/artifacts.tsv` |
|---|---|---|
| `v2_browser_wallet_bg.wasm` | `939c083d` | `939c083d` (identical) |
| `v2_browser_wallet.js` | `2717c071` | `2717c071` (identical) |
| `setup_v2` | `1464d805` | `1464d805` (identical) |
| `keeper_v2` | `fc435e12` | `fc435e12` (identical) |
| `cosigner_v2` | `efdab107` | `efdab107` (identical) |
| `relayer_v2` | `eec04921` | `06c136dc` (differs by the overlay in section 2) |

The four on-chain programs are the deployed ones at the addresses in [DEVNET5.md](DEVNET5.md) section 1: Pool `E8BrFNn5eYHaBY7z78u8MBpS7ow3XKtQ3jkSu5AzEC2e`, the ID-bound verifier `GqLmXAwZ8zkGCYdp1uWcoqwzphaZQnYQC9Rc7qLPtSfp`, Registry `9YrmdX14pTYVCmdTbnFEF9bSpABYod2JNZ1Zo3RcijyP` and Upload `DvVHkSfvYg8URQGEF8mhowRU22DVQNgJbD7LtCbQXC9y`. The wallet used the existing SOL pool master [`3t9v6MfmtD2f5PQw3C2MzxKPUtd5reKB4z3omKAQC2s4`](https://explorer.solana.com/address/3t9v6MfmtD2f5PQw3C2MzxKPUtd5reKB4z3omKAQC2s4?cluster=devnet) and SPL pool master [`Hx3fbS6VxZkBVDAM8C9mwAX12HdUfAjSzxvh62p7mfnk`](https://explorer.solana.com/address/Hx3fbS6VxZkBVDAM8C9mwAX12HdUfAjSzxvh62p7mfnk?cluster=devnet) with their frozen Registry V1 accounts. Nothing was redeployed and no pool was created.

The page signed with the wallet's own test provider, which holds a throwaway key supplied by the local demo server, and each action needed exactly one provider signature. A Solflare extension was not driven, because the headless build has no extension host. The run therefore covers the wallet's own signer path and leaves the Solflare and hardware-wallet part of parity row C11 open.

The demo server (`demo_server_v2.py`), `relayer_v2`, `cosigner_v2` and `keeper_v2` ran from the pinned sources. The hardened service configuration of [HARDENWIRE.md](HARDENWIRE.md) was not used. It requires an RPC quorum of at least two independent endpoints and a TLS terminator, and this job was authorised for a single public endpoint, so the only way to start the hardened services would have been the insecure development switch, which removes the properties being tested.

The services reached devnet through a loopback forwarder (`browserdevnet/rpc_throttle.py`) that sends requests only to the public endpoint, spaces them, and retries HTTP `429` with backoff, because the pinned services do not retry. Up to its restart (the five main phases, the drains and a first, stalled scan attempt) the forwarder carried `2,733` requests, of which `225` were retried after a `429`. The public endpoint limits each method to ten calls per window, and other processes on `BUILD_HOST` share that address, so a second sequence of transaction reads has to wait for the window.

All keys other than the devnet payer were generated for this run: a relayer funding key (`1.2` SOL), a deposit sponsor and checkpoint payer (`0.8` SOL), the user key behind the test provider (`1.2` SOL), a fee payout owner, two withdrawal destinations, and four SPL token accounts (user source holding `5,000,000` raw units minted by the payer, payout, and two destinations). The devnet payer file was copied to a `0700` directory on `BUILD_HOST` for the run and removed afterwards; the throwaway keys stay in the `0700` run directory. No key material is in the repository.

## 2. One deviation from the pinned relayer

The two devnet pools select the Registry V1 branch of the verifier policy (only `POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_REGISTRY` is set, because the programs remain upgradeable). The pinned `relayer_v2.rs` names the Registry V2 and Entry V2 accounts in the terminal instruction, which is the branch used by the LiteSVM suites. `browserdevnet/relayer_registry_v1.py` checks that `relayer_v2.rs` still has its pinned SHA-256 (`ef7ce462...`) and replaces the two address derivations with `pool_v1_verifier_registry_address` and `pool_v1_verifier_entry_address`, the choice `v2_devnet5_helper.rs` makes for `immutable_deployment = false`. No other line changes. The overlay runs on a scratch copy and the release tree is untouched.

This changes which accounts the relayer passes to the unchanged Pool program, and the Pool verifies those accounts against the policy stored in the pool master. No on-chain program was modified, so there is no new on-chain check to port and no new on-chain negative test. The twelve on-chain negative cases of [DEVNET5.md](DEVNET5.md) section 3 apply to the same program binaries.

## 3. Operations

Each row is one operation driven through the page. The CU column is `computeUnitsConsumed` of the finalised main transaction as returned by `getTransaction`, which for payments is the single transaction that verifies the proof and settles the pool state. For deposits the browser wallet signs and sends one `AS2D` transaction; on the SPL pool the cosigner sponsors the fee and rent. The amounts are in the pool's display unit (SOL or SPL tokens with three decimals), and a fee of 37 units is `0.037` of that unit.

| Phase | Operation | Fee (units) | Amount | CU (RPC) | Browser proof (s) | Step (s) | Signature |
|---|---|---:|---:|---:|---:|---:|---|
| sol37 | shield_sol | - | 0.3 | 741,494 | - | 2.7 | [`3VkzRGazRKu3USNKRRNtkwhzEWCgqrtf1K9xurhMx534wyf2Uckfn95unySsN6UKzejKnLJdDpK5hfxQ1eGELgrF`](https://explorer.solana.com/tx/3VkzRGazRKu3USNKRRNtkwhzEWCgqrtf1K9xurhMx534wyf2Uckfn95unySsN6UKzejKnLJdDpK5hfxQ1eGELgrF?cluster=devnet) |
| sol37 | transfer_sol_fee37 | 37 | 0.1 | 1,239,137 | 3.84 | 89.1 | [`2zaVnQ7W9LLguC6Xuv3VLq6BPTzQcodGcWifhrLBVfnwemoBACX5HhocR2tjBxAcYXrN8zjpworVqLN9nWMLtAiC`](https://explorer.solana.com/tx/2zaVnQ7W9LLguC6Xuv3VLq6BPTzQcodGcWifhrLBVfnwemoBACX5HhocR2tjBxAcYXrN8zjpworVqLN9nWMLtAiC?cluster=devnet) |
| sol37 | withdraw_sol_fee37 | 37 | 0.05 | 1,239,546 | 3.20 | 88.8 | [`2L9pApjJ42U2DJyJPAstUQC9GwaY5Wsw1r7U32uxcTvYvGdBZfJVpwGSB9yGfU22Q5PpMNJEF7EZJ6ch9LtoD5K1`](https://explorer.solana.com/tx/2L9pApjJ42U2DJyJPAstUQC9GwaY5Wsw1r7U32uxcTvYvGdBZfJVpwGSB9yGfU22Q5PpMNJEF7EZJ6ch9LtoD5K1?cluster=devnet) |
| sol0 | shield_sol_2 | - | 0.1 | 741,472 | - | 2.7 | [`28eGziKmhYPusYnyDaVMHeW3MbqovXFENYxr9HjAW6GGaHs4aTUGwUph1h1dwtEVARQB1RXfgEevuKtw8qLsXThZ`](https://explorer.solana.com/tx/28eGziKmhYPusYnyDaVMHeW3MbqovXFENYxr9HjAW6GGaHs4aTUGwUph1h1dwtEVARQB1RXfgEevuKtw8qLsXThZ?cluster=devnet) |
| sol0 | transfer_sol_fee0 | 0 | 0.02 | 1,237,070 | 5.47 | 103.5 | [`3rzGgpV4mNz6zvp6v9S4CbQqBuUckTRpF65nRRg1Ede31YSRpuW8FcTWQLHpNg8iYigWCrUEk5ce4MN64Hc16YRL`](https://explorer.solana.com/tx/3rzGgpV4mNz6zvp6v9S4CbQqBuUckTRpF65nRRg1Ede31YSRpuW8FcTWQLHpNg8iYigWCrUEk5ce4MN64Hc16YRL?cluster=devnet) |
| sol0 | withdraw_sol_fee0 | 0 | 0.03 | 1,236,568 | 3.18 | 87.8 | [`54HCWjxYDntd8Y2qzvei9PNFjATDAPZf4FFdUToWmWC3PPYNRhxGm5WfzgDfqpkPjqGMpoGZW3HdGnphjScansyQ`](https://explorer.solana.com/tx/54HCWjxYDntd8Y2qzvei9PNFjATDAPZf4FFdUToWmWC3PPYNRhxGm5WfzgDfqpkPjqGMpoGZW3HdGnphjScansyQ?cluster=devnet) |
| spl37 | shield_spl | - | 1 | 750,050 | - | 3.2 | [`5uBhUHp17KcMFPLsgtrn6b83QamgeRw4zVLK5hbMcFBHEUXv4MZC4XevjZUyhL8KoA2rJHgkBUsrZLJrFirzpywb`](https://explorer.solana.com/tx/5uBhUHp17KcMFPLsgtrn6b83QamgeRw4zVLK5hbMcFBHEUXv4MZC4XevjZUyhL8KoA2rJHgkBUsrZLJrFirzpywb?cluster=devnet) |
| spl37 | transfer_spl_fee37 | 37 | 0.3 | 1,254,147 | 4.13 | 99.7 | [`28DMr8PZonEZ3XL1sQEnwkzcJPVnkqsidTxFWmaBzs677hyzstKGi5ZdLgHD6bjDQ2HYXGFeprp2jXnnYQ9LqPJa`](https://explorer.solana.com/tx/28DMr8PZonEZ3XL1sQEnwkzcJPVnkqsidTxFWmaBzs677hyzstKGi5ZdLgHD6bjDQ2HYXGFeprp2jXnnYQ9LqPJa?cluster=devnet) |
| spl37 | withdraw_spl_fee37 | 37 | 0.2 | 1,259,850 | 4.10 | 90.1 | [`4Ysnx4f6kxtTC6nDkRHiHqpXtfLPhdLK6GZwnQZjN5wnK3viqA3d1MVePQKqNSa9QGfWTFF23Lr1Pb7htofKxqHi`](https://explorer.solana.com/tx/4Ysnx4f6kxtTC6nDkRHiHqpXtfLPhdLK6GZwnQZjN5wnK3viqA3d1MVePQKqNSa9QGfWTFF23Lr1Pb7htofKxqHi?cluster=devnet) |
| spl0 | withdraw_spl_fee0 | 0 | 0.1 | 1,252,118 | 3.43 | 99.6 | [`4pDi3DWgKDNLSi3MGNPUAp6CYoJYggAQX6MTPuoPeLuDStLJzQUN44ef4kkvfM5YzNmRL1jzF4Bn4FaFsKXqNiMt`](https://explorer.solana.com/tx/4pDi3DWgKDNLSi3MGNPUAp6CYoJYggAQX6MTPuoPeLuDStLJzQUN44ef4kkvfM5YzNmRL1jzF4Bn4FaFsKXqNiMt?cluster=devnet) |
| drain_sol | drain_sol_fee0 | 0 | 0.076 | 1,234,214 | 3.30 | 88.3 | [`5y8yCdBq27BevNSmLXxj6sKKpEB6kgVZKBxPZ4w2mMcoVC7yqoituanedHLPLrFtRxUY7qJaJ278wXKnuYEkGV1u`](https://explorer.solana.com/tx/5y8yCdBq27BevNSmLXxj6sKKpEB6kgVZKBxPZ4w2mMcoVC7yqoituanedHLPLrFtRxUY7qJaJ278wXKnuYEkGV1u?cluster=devnet) |
| drain_sol | drain_sol_fee0 | 0 | 0.050 | 1,235,999 | 3.54 | 89.5 | [`3cm7pLRvENXWQ3BQAUFw7Cq4ipb6DEui2VNbiZwGcVzA6HyYPkzgyH4B7QQuAtSVhhizECTsg7p4cGrrdLaJrjca`](https://explorer.solana.com/tx/3cm7pLRvENXWQ3BQAUFw7Cq4ipb6DEui2VNbiZwGcVzA6HyYPkzgyH4B7QQuAtSVhhizECTsg7p4cGrrdLaJrjca?cluster=devnet) |
| drain_spl | drain_spl_fee0 | 0 | 0.326 | 1,249,954 | 5.02 | 89.8 | [`NrWf6QajyWQFMEixkHMYpjL4BnQCVqNjh8ECgA3JE5X8TsJXakrrtvwYvXieakDTPrPSDKAnRR3i5Rocu13Ung5`](https://explorer.solana.com/tx/NrWf6QajyWQFMEixkHMYpjL4BnQCVqNjh8ECgA3JE5X8TsJXakrrtvwYvXieakDTPrPSDKAnRR3i5Rocu13Ung5?cluster=devnet) |

The ten payments (rows with a browser proof time) all produced a `65,372`-byte proof (`prover_mode = sab-mt`, eight threads), staged `66,220` bytes through twenty relayer transactions listed in the receipt, and settled in one Transaction V1 transaction. The `drain` rows withdraw the full value of each remaining unspent note of account 0 at fee 0 so that the pools do not keep the run's funds.

| Measured quantity | Value |
|---|---|
| Browser proof time, 10 proofs | `3.18` s to `5.47` s, median `3.69` s |
| Step time of a payment, 10 payments | `87.8` s to `103.5` s |
| Step time of a deposit, 3 deposits | `2.7` s to `3.2` s |
| Verification and settlement CU, 10 payments | `1,234,214` to `1,259,850` |
| Deposit CU (`AS2D`) | `741,472` and `741,494` (SOL), `750,050` (SPL) |
| First connect and sync of the existing pool history | `58.2` s |

The proof times were measured with `BUILD_HOST` at a one-minute load average between `4.05` and `5.30` at the start of the four main payment phases, from unrelated jobs, on a machine with `22` hardware threads. The time outside proving is spent in relayer staging and finalisation on devnet; the browser did not time those phases separately. The payment CU range overlaps the `1,235,273` to `1,263,744` range of the eight payments in [DEVNET5.md](DEVNET5.md) section 2. Different public statements give different Fiat-Shamir query sets and therefore different numbers of batched Merkle hash calls, so the figures differ from case to case. The fee-37 SPL withdrawal, the case with the highest CU in that matrix, used `1,259,850` here against `1,263,744` there.

## 4. Delivery to the recipient and rescan from scratch

On the SOL pool the main account sent `0.100` SOL to wallet 2 through its `aspis1` post-quantum address with relayer fee 37, and wallet 2 scanned the pool, decrypted the X-Wing envelope and displayed `You received 0.100 SOL`. A second transfer of `0.020` SOL at fee 0 went to wallet 2 by account selection. After the fee-0 phase the main account held unspent notes `[76, 50]` units and wallet 2 held `[100, 20]` units.

The rescan used a new Chromium profile (empty origin-private file system and local storage), a new demo-server process with an empty index cache, and the same test provider seed. It connected and synchronised in `69.2` s, including re-fetching the full pool history from devnet, and found main notes `[76, 50]`. Scanning wallet 2 took `1.0` s and found `[100, 20]`. Both lists equal the lists recorded from the first profile, and the duplicate-nullifier warning stayed hidden. The origin-private file system audit of the first profile found no V1 bridge directory, no session rows, no plaintext key or salt rows, and `21` encrypted rows.

On the SPL pool the main account sent `0.300` SPL to wallet 2 at fee 37. After the run, a second fresh Chromium profile connected to the SPL pool in `69.2` s and showed no unspent notes for the main account, which agrees with the full-value drain withdrawal. Scanning wallet 2 took `2.5` s and displayed `You received 0.300 SPL` with unspent notes `[300]` units. The two fresh-profile connections (SOL and SPL) each measured `69.2` s to the recorded precision.

## 5. Conservation and reconciliation

The native vault held `110,329,600` lamports before the run and `230,329,600` after it. Deposits added `300,000,000` and `100,000,000`; withdrawals took out `50,000,000`, `30,000,000`, `76,000,000` and `50,000,000`; the two fee-37 payments paid `74,000,000` to the payout account. The difference of `120,000,000` lamports is the `0.100` and `0.020` SOL notes of wallet 2. The SPL vault went from `110,000` to `410,000` raw units: deposit `+1,000,000`, fees `-74,000`, withdrawals `-200,000`, `-100,000` and `-326,000`, leaving the `300,000` raw units of wallet 2's note. The wallet spends only from account 0, so these two notes of wallet 2 stay in the pools. Their keys derive from the throwaway user key, which remains in a `0700` directory on `BUILD_HOST`.

The SPL payout token account received `74,000` raw units, the two SPL destination accounts received `200,000` and `426,000`, and the two SOL destinations and the payout owner received `50,000,000`, `156,000,000` and `74,000,000` lamports, each equal to the sum of the corresponding withdrawals and fees.

At the end `browserdevnet/devnet_sweep.py` burned the remaining test tokens, closed the four token accounts with their rent going to the devnet payer, and swept the throwaway keys. No relayer recovery record or staging account remained: the recovery directory held no `.base` file after the last payment.

| Line item | Lamports | Status |
|---|---:|---|
| Devnet payer before the run | `10,830,988,881` | measured |
| Devnet payer after funding the throwaway keys and creating the token accounts | `7,627,915,981` | measured |
| Returned by the sweep (six keys `3,065,722,000`, four token accounts `3,017,900`, less `40,000` of fees on the closing transactions) | `+3,068,699,900` | measured |
| Devnet payer after the sweep | `10,696,615,881` | measured |
| **Net spent** | **`134,373,000`** (`0.134373` SOL) | derived |
| Wallet 2 notes held in the SOL vault | `120,000,000` | measured by vault balance |
| Ten new nullifier markers (`48` B, `453,200` lamports each) | `4,532,000` | measured by program account scan (`18` markers now, `8` before) |
| Ten new checkpoint accounts (`200` B, `844,600` lamports each) | `8,446,000` | measured by program account scan (`12` now, `2` before) |
| Transaction fees | `1,395,000` | derived by subtraction, `279` signatures at `5,000` |

The fee line is checked independently. `browserdevnet/fee_audit.py` lists every transaction since slot `536139000` that mentions a throwaway key, the devnet payer, or the Upload, Pool or verifier program, fetches each one, and sums the fee in its metadata. It found `260` transactions with `279` signatures, a total fee of `1,395,000` lamports, and no failed transaction (slots `536140935` to `536149528`). The sum equals the residual of the table, so the lamport ledger closes exactly with the measured pieces and no unexplained lamports. The relayer's ephemeral staging keys appear in this count through the Upload and Pool program address lists.

## 6. What failed and what was repaired

The first build of the services stopped because the copy of the tree omitted `docs/v2-128/hardening`, a path dependency of `v2-wallet-service`; adding it fixed the build. A first attempt to scan the SPL pool from a fresh profile stalled behind devnet rate limits shared with other processes on `BUILD_HOST` and was stopped and rerun after the forwarder was changed to space `getTransaction` calls by about one second. The forwarder change is the only difference between `rpc_throttle.py` as used for the payments and as committed. The driver gained the `drain_sol`, `drain_spl` and `scan_spl` phases after the first five phases had completed, and the committed driver contains all of them. No operation failed or was repeated.

## 7. Where this comes from

All scripts are in `docs/v2-128/browserdevnet/`: `relayer_registry_v1.py` (the overlay), `rpc_throttle.py`, `devnet_prepare.py` (keys, funding, token accounts, `demo.json` records), `devnet_browser_run.py` (Chromium driver, phases `sol37`, `sol0`, `rescan`, `spl37`, `spl0`, `drain_sol`, `drain_spl`, `scan_spl`), `devnet_sweep.py`, `fee_audit.py` and `make_receipt.py`. The merged results, with every signature, slot, CU, timing and audit value, are in `browserdevnet/browserdevnet_receipt.json`. The driver is adapted from `v2-browser-wallet/v2_wallet_e2e.py`, which is unchanged, and all of the client sources named in `pin15/folded-client.sha256` match their pinned hashes.
