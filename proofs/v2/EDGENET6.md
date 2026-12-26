# V2-PIN-6-EDGENET: wallet payments with note delivery on Edgenet

Label: **V2-PIN-6-EDGENET, not the proven pin.** This record concerns a deployment of the V2-PIN-6 program set ([V2-PIN-6.md](V2-PIN-6.md)) and of client R12 on Anza's Edgenet (solana-core 5.0.0-alpha.2, `https://edgenet.solana.com`), with throwaway keys funded by the Edgenet faucet. The Pool differs from V2-PIN-6 in one constant, the program ID of the delivery carrier, as in [EDGENET2.md](EDGENET2.md). Nothing under `pin18/` was changed, no V2-PIN-6 artefact is replaced, and nothing was sent to devnet or mainnet. The record covers deployment and runtime; the security target and the Lean obligations are those of [V2-PIN-6.md](V2-PIN-6.md).

Quantities are measured unless marked. Builds and the wallet stack ran on `BUILD_HOST` in `MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0` scopes with `-j3` or less. Every RPC call of the programs went through [edgenet6/rpc_throttle.py](edgenet6/rpc_throttle.py), a loopback forwarder with 0.15 s spacing (0.3 s for `getTransaction` and `getSignaturesForAddress`) that forwards only to the Edgenet endpoint. The metadata tool needs websockets and used the endpoint directly.

## 1. Result

Wallet A deposited 2,000 units, sent 500 units with relayer fee 37 and 400 units with fee 0 to wallet B, and wallet B withdrew 200 units with fee 37 and 150 units with fee 0, on a native SOL pool and an SPL pool, all with `--expiry-window 900`. Each of the eight settlements, verification and pool update included, was one transaction after proof staging, with the carrier instruction (`ASC8` version 2, 1,608 data bytes for transfers and 360 for withdrawals) directly in front of the Pool instruction. Wallet B's `scan` recovered both delivered notes on each pool (900 units, `skipped_payloads` 0, no warnings), and fresh stores created from the same identity seeds recovered A = 1,063 and B = 513 on both pools by a full rescan. Peak compute use was `1,258,077` CU (SPL withdrawal, fee 37), `41,923` below 1,300,000.

| Item | SOL pool | SPL pool |
|---|---|---|
| Wallet B after receiving (scan, before withdrawals) | 900 (500 + 400) | 900 (500 + 400) |
| Wallet A, fresh store, full rescan | 1,063 | 1,063 |
| Wallet B, fresh store, full rescan | 513 | 513 |
| Destination of the fee-37 withdrawal | 200,000,000 lamports | 200,000 raw units |
| Destination of the fee-0 withdrawal | 150,000,000 lamports | 150,000 raw units |
| Vault after the main run | 1,584,890,880 lamports | 1,584,000 raw units |

The SPL vault equals `(8 + 2000 - 37 - 200 - 37 - 150) x 1000` raw units (8 units provisioned by setup), and the SOL vault the same count in units of 1,000,000 lamports plus 890,880 lamports of rent minimum.

## 2. Programs

Explorer links use the form `https://explorer.solana.com/address/ADDRESS?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com`. All five programs are upgradeable under one throwaway authority; the Pools therefore use the Registry V1 branch of the verifier policy (flag `IMMUTABLE_REGISTRY` only), as DEVNET5 did.

| Program | Program ID | ELF bytes | ELF SHA-256 | pin18 SHA-256 (first 8) |
|---|---|---:|---|---|
| Pool (carrier variant) | `DDUFFfrcdmM5EbcepGqf9B4R746PZiD93ouo3GSjqxQA` | 313,088 | `52aecc90dcfdeb614c0a6e66f176b6e549ac551710c54810dfdfd2c9b2b6a445` | `74863c57` |
| Verifier (ID-bound, variant N) | `5FE23G2rBuJP7WAHas21C9iQGK5SBVf188jiSEq92S6M` | 979,976 | `75dbb4d9aeef0548d0e63a241ad108ece9b7a845998e9721ebc3050ff2b00c32` | `e164995b` (IDs unset) |
| Registry (variant N) | `DG3bSwKEi7APk3uL2o7vXBeJsFUDw8Hiz3y2SWC2jvT` | 179,312 | `0ff3ed91a16fe3b3a30e5a3a6eec09dba9f4d10827c04fc4ec0966d97d01c328` | `0ff3ed91` (identical) |
| Upload (variant N) | `8W2jZeCbfb66Rt3oDaYMWbzdrH9vjzSFDj44np9yaZoG` | 19,512 | `cd59a36ca0425310b96e25a7908f2bdd6bb848af65ac9b324bcea10c7ac7071f` | `cd59a36c` (identical) |
| Carrier (`spl-noop 1.0.0`) | `AEh1JVQwTyE7ZbGpmjbYXf6iczHWjB3omZgV2V8qu6RJ` | 15,408 | `36fc201be75f111077449c2b9e49928e01e0c44bf4612963992bc0634875953b` | not part of the pin |

A second copy of the no-op program at `244st2HtXZtyykKYc6btG5xccxT8ST7ifediKczs2Jaf` serves the wrong-carrier negative. Pool masters: SOL `98MwQx754y7FPdsZPinVMePTdpAR1EQw3Hyf7RRK48qm`, SPL `DJPFrMfqnYg1aZgkRgrNeVgB5eGrQzCfLUuHqboYXLkr` (mint `9KPqzHyqfDsdERprJfA6AgYg6ijja41PvvwvkYLYEF4Q`).

Diff from pin18. The tree was rebuilt from the pinned base with `pin5/prepare_v2_pin5.sh` and `pin18/v2_pin6.py` (its hash list equals `pin18-sources.sha256`, 848 files; `pin_check18.sh` passed 7/7 and `pin_check5.sh` 38/38 before any other step), then [edgenet2/edgenet_carrier_overlay.py](edgenet2/edgenet_carrier_overlay.py) was applied unchanged. The source diff is the 32-number array and one comment line of `delivery_digest.rs` ([edgenet6/carrier_constant.diff](edgenet6/carrier_constant.diff)). The Pool ELF differs from the pin18 Pool in 32 bytes (`cmp`), the carrier immediates. Registry and upload rebuilt bit for bit equal to pin18. The verifier built without IDs reproduces `e164995b`; the deployed one embeds the Pool and Registry IDs through `ASPIS_R1_POOL_PROGRAM_ID` and `ASPIS_R1_REGISTRY_PROGRAM_ID` and differs from it in 63 bytes. Deployed programs were dumped from the chain and match the local ELFs ([edgenet6/verify_elfs.log](edgenet6/verify_elfs.log)); this was repeated after the metadata step, which does not change any ELF. [edgenet6/deploy_manifest.json](edgenet6/deploy_manifest.json) lists the program data accounts; deployment of the four programs took 54 s with `ops/deploy_v2.py` (`--no-finalise-*`), the carrier was deployed with `solana program deploy`.

Setup (`setup_v2`, Registry V1 lifecycle, activation delay 400 slots, 91 s and 98 s): `AS2I` 109,651 / 100,827 CU, `AS2D` provisioning peak 747,543 / 750,489 CU, `AS2C` checkpoint 0 268,575 / 267,060 CU for SOL / SPL.

## 3. Edgenet-only changes

All patches are Python overlays that refuse to run unless each old text occurs exactly once, applied to copies of the client tree (the repository tree with `v2_pin6.py --mode client`; all 75 files of `pin18-client-r12.sha256` match except `flow-worker.js` and `test_cli_wallet_matrix.py`, which the recorded list takes from the browser build and which the binaries here do not use). The combined diff is [edgenet6/client_edgenet.diff](edgenet6/client_edgenet.diff).

| Overlay | Change |
|---|---|
| `edgenet3/edgenet_wallet_overlay.py` (unchanged) | carrier ID in the statement constant and in the three wallet-side copies of the SPL Noop ID string |
| [edgenet6/edgenet_cli_overlay6.py](edgenet6/edgenet_cli_overlay6.py) | the EDGENET3 replacement of `getProgramAccounts` (Edgenet answers `-32601`) by `getMultipleAccounts` on the eight lane PDAs, the spent set from the stored set plus the nullifiers of scanned `ASQ2` requests, and a single-marker read in `verify_settlement_24`; the last hook is adapted to the R12 call site that wraps the RPC in `DestinationViaRelayer` |
| [edgenet6/edgenet_relayer_overlay6.py](edgenet6/edgenet_relayer_overlay6.py) | `edgenet3/edgenet_relayer_overlay.py` (simulated return data, because Edgenet metadata has no `returnData`) plus the Registry V1 and Entry V1 address derivation |
| [edgenet6/edgenet_setup_overlay6.py](edgenet6/edgenet_setup_overlay6.py) | `setup_v2` registry init, schedule, activate and freeze in their V1 forms, and pool policy flags without `IMMUTABLE_DEPLOYMENT` |

As in EDGENET3, the CLI reveals one nullifier-marker address per spend to the RPC, and "spent" is derived from finalised settlements; each settlement was also checked through its marker account by `verify_settlement_24`.

## 4. Payments (measured; one transaction each after staging)

Chain CU is `computeUnitsConsumed` from `getTransaction`. "Wall" is the whole CLI invocation. Raw data: [results6.json](edgenet6/results6.json), [edgenet6_evidence.json](edgenet6/edgenet6_evidence.json). Binary hashes are in [bins.sha](edgenet6/bins.sha).

| Pool | Operation | CU | Below 1,300,000 | Proof (s) | Wall (s) | Slot | Signature |
|---|---|---:|---:|---:|---:|---:|---|
| SOL | deposit 2000 | `742,906` | `557,094` | - | 4.551 | 572751 | [`4eLK4YMQxChoLG6A...`](https://explorer.solana.com/tx/4eLK4YMQxChoLG6AeMoVFc5ZjJGuMjmLgsbK77RtmNe76TCY16LJmwYG9JEDwsHAfdnqvWLSAGyWHPrRNgu93KJG?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com) |
| SOL | transfer fee37 500 | `1,240,605` | `59,395` | 5.935 | 22.506 | 572969 | [`4eT1U4CU9RTXBVd3...`](https://explorer.solana.com/tx/4eT1U4CU9RTXBVd3bBzrkgSrUPaW3tvuwaRpwcmS1iviW8PGiJJaRoU5Pre7wmknkJMk2R9NL98wXwFRZFdrADDk?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com) |
| SOL | transfer fee0 400 | `1,236,928` | `63,072` | 6.282 | 22.537 | 573097 | [`2ii9MzsskokJfmxi...`](https://explorer.solana.com/tx/2ii9MzsskokJfmxiKVVjuVhTFT28N8YfJaoVsUXFvVLpcBPjjHrsdg2B8PiYsLDSx8Z2wjt4RMQrbBLgJPDAp6kt?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com) |
| SOL | withdraw fee37 200 | `1,242,814` | `57,186` | 5.92 | 23.552 | 573254 | [`2XGW88TBHA1cEeqL...`](https://explorer.solana.com/tx/2XGW88TBHA1cEeqLqbuhv2tkaXe2A9kFx16LmTMe5sou3Rr4GPh3kgVnPUGtEWGdrp3MeZB1YVP674GGx8iRpXPU?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com) |
| SOL | withdraw fee0 150 | `1,240,804` | `59,196` | 6.075 | 23.06 | 573465 | [`2p7NWTcBH6ZxJEvN...`](https://explorer.solana.com/tx/2p7NWTcBH6ZxJEvNZJxAnUcbPZPyCfMHaERMK14GotLxxqoTEq9z1mug2iJRXr75aKjvgck4WFeQfWawqCX8iQsX?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com) |
| SPL | deposit 2000 | `746,931` | `553,069` | - | 5.454 | 573576 | [`335WTLCBzZbgCmoz...`](https://explorer.solana.com/tx/335WTLCBzZbgCmozozcmCGrLJuyFcSFX6ztPpoxL611Ht5FEgBGHLm6r5tDSAXrqJMW5Djtfkw3HUKJWriA5zw9T?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com) |
| SPL | transfer fee37 500 | `1,252,070` | `47,930` | 6.323 | 23.634 | 573742 | [`PvA8R9dbAba9hcPK...`](https://explorer.solana.com/tx/PvA8R9dbAba9hcPKk4HN9DpJAkfPorMpo58RfFoKJ8Zi5EW84T9GvarYEuBHsam8EPFZdyA5ZjF5J6yNKs46B2h?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com) |
| SPL | transfer fee0 400 | `1,236,987` | `63,013` | 5.868 | 25.354 | 573966 | [`R6Mup5YkheyCgFCa...`](https://explorer.solana.com/tx/R6Mup5YkheyCgFCaAt9x5UkYs4aZsJRCyyAJsRWLaCHJREV3y3Kdo9ZpdtG1rb5RUB1PD4SsvLfnVTusdTxXpTk?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com) |
| SPL | withdraw fee37 200 | `1,258,077` | `41,923` | 6.239 | 23.592 | 574125 | [`2xTVvX1C9eVwNvnd...`](https://explorer.solana.com/tx/2xTVvX1C9eVwNvndVSHMKTGUr6KUfZ7JGayi4AA1Md21b1oheKgVY21o8e9oED4rekuZaazQGGYPTz5c13rFSKjR?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com) |
| SPL | withdraw fee0 150 | `1,249,313` | `50,687` | 5.888 | 23.789 | 574259 | [`3jjm3iL5pQckTfhB...`](https://explorer.solana.com/tx/3jjm3iL5pQckTfhBZ3ZXntAzcKwdYvJcMxy2pd4j3w26eytCh7uaq4UCx3bgKsTA5gpfmppkaixNY1HJDJpGix6v?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com) |

The LiteSVM figures of V2-PIN-6.md (peak 1,268,670 with variant N) are higher than all eight Edgenet settlements. The expiry slot of each payment was the confirmed slot read before proving plus 900; all eight settled.

## 5. Delivery, decryption and rescan

Each transfer carried two ciphertexts (recipient and change), each withdrawal one (change). Wallet B, holding only its own identity seed, ran `scan` after the two transfers on each pool and reported a total of 900 units. After the withdrawals, empty stores initialised from the same seeds and scanned from chain data alone reproduced the live balances (section 1).

## 6. Negatives

Each case is one transaction landed on chain (for the payment cases through a relayer built from [edgenet6/edgenet_negative_relayer_overlay6.py](edgenet6/edgenet_negative_relayer_overlay6.py), which sets `skipPreflight` and can place another program in the carrier position; this binary was used only here). A fresh wallet deposited 600 units, its store was copied, and a 100-unit transfer at fee 0 was attempted from each copy. "State unchanged" compares lamports and data hash of the master, eight lanes and vault before and after. Error codes: `0x4153203B` is `PaymentExpired`, `0x41532038` is `InvalidDeliveryCarrier`.

| Pool | Case | Error | CU | State unchanged | Signature |
|---|---|---|---:|---|---|
| SOL | expiry | `1095966779` (0x4153203B) | `14,126` | yes | [`5QqYubyGtH5yi6WS...`](https://explorer.solana.com/tx/5QqYubyGtH5yi6WSWxE8W2eevAoxRN5gYa7dWRHnadoGX9mRaDKPWg5siLq8KdrZN5z7ZiBaH9vSt4SYTg9B7HVR?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com) |
| SOL | wrong_carrier | `1095966776` (0x41532038) | `17,557` | yes | [`2oz7ZU6aHVQ1ub4q...`](https://explorer.solana.com/tx/2oz7ZU6aHVQ1ub4q7AZzxwD4VxZ2h1r5A8vPd37yELwHPCnzAQBLMWTqKkkGoFkbBNbatnWbLaBe2oy3W5V4FxDs?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com) |
| SOL | old_noop_carrier | `ProgramAccountNotFound` | `0` | yes | [`4yyPHjisbrwaNL7t...`](https://explorer.solana.com/tx/4yyPHjisbrwaNL7t4b1PYBgBba2A7swk7HcbWn6SHzmLCv2DSTjeok1CSdz9op4yfd4YHcBXKzjWcrgTfmjM9nJQ?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com) |
| SPL | expiry | `1095966779` (0x4153203B) | `14,126` | yes | [`5U69fZdGdFt9chtM...`](https://explorer.solana.com/tx/5U69fZdGdFt9chtM4sKvpU68L7Gzi9rp3ku9hPsD9L1fPE9x9AGhK2d1cPtUXZhd3nByUJgruhPXqM1n6Xambr38?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com) |
| SPL | wrong_carrier | `1095966776` (0x41532038) | `17,541` | yes | [`3u6fz8QTUjJSeUJN...`](https://explorer.solana.com/tx/3u6fz8QTUjJSeUJN5UPPvULnFd4pwVa1Q6XDXJW8LojybzJzJKnA6tib42iZsegW7dE9RmYmf9HX8wkqn52ZuaPh?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com) |
| SPL | old_noop_carrier | `ProgramAccountNotFound` | `0` | yes | [`3MgrTGr3reYZJw3g...`](https://explorer.solana.com/tx/3MgrTGr3reYZJw3gmLQgjrr8csRz1QFzRW2RndEqnwmqfnLgke9bsdzD9NPiKbJrAX6B1SAZbbswnFPVrn4ZsvYb?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com) |

`expiry` uses `--expiry-window 0`, so the statement expires at the slot read before proving and the Pool refuses it before any state change. `old_noop_carrier` puts the SPL Noop ID in the carrier position; Edgenet does not hold that program, so the transaction is rejected at program load with `ProgramAccountNotFound`, which shows the old address is absent and is not a Pool check. The wrong-carrier case is the Pool check against the compiled constant.

Retired width-8 instructions, called on chain on the SOL pool and the verifier ([edgenet6/retired6.py](edgenet6/retired6.py), [retired6.json](edgenet6/retired6.json)). The four Pool cases reuse the instruction body and accounts of a real `AS2I`, `AS2C`, `AS2D` and `ASQ2` of the pool with the magic replaced (the ASQ2 ephemeral signer replaced by the payer); the verifier cases call the routes directly.

| Case | Error | CU | State unchanged | Signature |
|---|---|---:|---|---|
| retired_pool_as8i | `InvalidInstructionData` | `2,578` | yes | [`MqLsQNQHb8fRrvfM...`](https://explorer.solana.com/tx/MqLsQNQHb8fRrvfMMsmPivkCsoj7Mrr4mSw6GFHnCdqjJ8msrizCqhpv9V7hwY88nhr2LDsED3HEwuY89KznQLj?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com) |
| retired_pool_as8c | `InvalidInstructionData` | `2,594` | yes | [`4RwQ6GwGib4nHqBm...`](https://explorer.solana.com/tx/4RwQ6GwGib4nHqBmPcyT2QavoyTQf7NF5iFJJrAeGGXSBWn7TuhThs97JzFj3K5aGzrNTvgfMKkf4nB1AVDWpMmS?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com) |
| retired_pool_as8d | `InvalidInstructionData` | `1,518` | yes | [`4RbPPUWSUKQ9PLW1...`](https://explorer.solana.com/tx/4RbPPUWSUKQ9PLW1B5JebMf68wgcMnsDhkB19PtEYYeWq4Fxph3AesLhPfyC6zdx6d39R5c27fmBgqqwtiNEuh83?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com) |
| retired_pool_asq8 | `InvalidInstructionData` | `3,124` | yes | [`5CafNGJfPGCMAW6V...`](https://explorer.solana.com/tx/5CafNGJfPGCMAW6VyNyUyXYpJ6nB4MygBz3viJtgrZUb5wPpvQzGty69Q42yXaXFLDLgUTLW9LtDM9P3r7UgU9BT?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com) |
| retired_verifier_stage1_3_10 | `InvalidInstructionData` | `28` | yes | [`2L6sdiSLj8qP3zVx...`](https://explorer.solana.com/tx/2L6sdiSLj8qP3zVx2zYLjp4gCbGiFnUSuzp3935J7nhF38P4KyLt6ciCwQKogzd2uEHQ5isfp1AmGyJdnwXgKrUA?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com) |
| retired_verifier_stage1_3_11 | `InvalidInstructionData` | `28` | yes | [`FFtJZ1bmqn4YdEyr...`](https://explorer.solana.com/tx/FFtJZ1bmqn4YdEyrn7FaW7YjiSRq91niRb4iJMoNR9UNR8LXRHvfLbQw6N5uGZmFBGsAxjpvAPi1odN2hYXBnFu?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com) |
| retired_verifier_asq8 | `InvalidInstructionData` | `36` | yes | [`eZP8tA3daUwg6Tc5...`](https://explorer.solana.com/tx/eZP8tA3daUwg6Tc5siEbC5JXbpfF6Kr1gqX8qXPWDpnwaUiJrmUBB2k7pWEhpAB4grGryPkCmpeVaxmBTGLzPzN?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com) |

No new on-chain code path was added: the Pool and the verifier differ from V2-PIN-6 only in constants, so no release check needed porting. The release checks exercised here are the expiry check, the carrier check and the retired-instruction rejection; the other negatives of V2-PIN-6.md remain LiteSVM results.

## 7. Program metadata

The Program Metadata program (`ProgM6JCCvbYkfKqJYHePx4xxSUSqJp7rh8Lyv7nk7S`) exists on Edgenet. Each of the five deployed programs received a canonical `security` metadata account, written with the upgrade authority through `@solana-program/program-metadata` 0.11.2 (JSON with name, project URL, source code URL, owner email (on-chain only), policy URL and preferred language `en`). The JSON files stay in the run directory outside the repository. Each account was read back with `fetch` and decodes to the JSON that was written; the program ELFs were dumped again afterwards and are unchanged.

| Program | Name on chain | Metadata account |
|---|---|---|
| Verifier | Aspis V2 Verifier (Edgenet test) | `9okBJypLU3fKWry5tKG5LrDSarH5mVdbCs2ot39BEriC` |
| Pool | Aspis V2 Pool (Edgenet test) | `D2h79S3i2CTEh1cagTG9YU5gj1M75K6BvutJ9RKQFBux` |
| Registry | Aspis V2 Registry (Edgenet test) | `Ewa9NmecpD5gZH4o57nsXRpZHK8cA6rMC19pV82yJnYf` |
| Upload | Aspis V2 Upload (Edgenet test) | `BbYpyAuGEq8L2s51DiC5mnp4bRwfhUimvthvPSxCbSZw` |
| Carrier | Aspis V2 Carrier (Edgenet test) | `6CiPSnNVDMJsfeLcUb55aQDygSgFavtuJz1HSc2ed78v` |

## 8. SOL used

The payer received 300 SOL from the faucet (three requests of 100). After the run the seven throwaway wallets hold 286.40 SOL in total (payer 204.59, funding 39.99, user 37.40, governance 3.00, payout 1.07, the two withdrawal destinations 0.35), so 13.60 SOL went to rent, fees and pool vaults. The program accounts hold: Pool 2.180, Verifier 6.822, Registry 1.249, Upload 0.137, Carrier 0.108 and the second no-op copy 0.108 SOL (10.60 SOL in total, recoverable by closing the upgradeable programs; not closed). Edgenet rent is about 6,960 lamports per byte, 2.7 times the 2,575 rate in V2-PIN-6.md.

## 9. Not covered

- Altered proof, replay and wrong-destination on chain. The relayer verifies the proof and reads the nullifier marker before it spends anything, so a tampered body or a replay is refused with HTTP 400 or 409 and never reaches the chain; these three negatives of EDGENET2 were not repeated. A tampered expiry is covered in LiteSVM (V2-PIN-6.md).
- The browser wallet, and the ML-DSA-44 stretch of EDGENET2.
- Registry V2: it requires immutable programs (EDGENET3 section 3), whereas this deployment is upgradeable so that metadata can be written.

## 10. Provenance

Branch `v2-128-edgenet6`, base `archive/128-bit` at `0b890c5743c`; base Rust commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc`. SBF builds: `cargo-build-sbf` tools v1.57, arch v3, offline, locked, `-j3` (Pool 38 s, verifier 35 s, registry 31 s, upload 17 s, each below 0.65 GiB peak); services and CLI with Rust 1.94.1, `--release --locked --offline -j3`. Keys: throwaway payer, governance, funding, payout, user, destination and program keys generated for this job; no other key was used. Build output directories on the build host were deleted afterwards (deploy buffer key files, already consumed by the deployments, were deleted with them); keys, binaries, ELFs and results remain. Driver and collector: [edgenet6/run_edgenet6.py](edgenet6/run_edgenet6.py), [edgenet6/collect_edgenet6.py](edgenet6/collect_edgenet6.py), [edgenet6/neg6.py](edgenet6/neg6.py).
