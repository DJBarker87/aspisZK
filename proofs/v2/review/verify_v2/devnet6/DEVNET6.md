# Aspis V2 on devnet: V2-PIN-6 deployment and acceptance run (DEVNET6)

This record covers the V2-PIN-6 programs (client R12) deployed to Solana devnet on 24 December 2026, the signed eight-payment matrix, the expiry and negative cases, a CLI-wallet matrix, a headless-Chromium run of the browser wallet in phrase mode, the closing of the V2-PIN-5 devnet deployment, and the on-chain metadata written for the four programs. Every number below is read from a file under `devnet6/evidence/`; the label after each figure says whether it was measured on devnet, derived from measurements, or taken from a LiteSVM reference.

## 1. Programs and pools

All four programs are upgradeable (not finalised) and sit at the exact ELF byte lengths of the V2-PIN-6 pin (`pin18/pin18-elf.tsv`). The verifier is the variant-N build with the Pool and Registry program IDs bound into its two 32-byte statics, as in DEVNET5; the canonical (unbound) verifier hash is `e164995bde7cf163…` and rebuilds bit-for-bit. The bound ELF differs from the canonical one in 63 bytes, all inside file offsets `0xf0` to `0x12f` (the two w24 ID statics; PIN-6 has no width-8 adapter statics).

| Program | Program ID | ELF bytes | ELF SHA-256 |
|---|---|---:|---|
| Pool | `G21L5ochZzvYjKVsKzfZtEjNFeRsvAp96btu7MqNS3Rt` | 313,088 | `74863c578f1540bac3dc79c7c8a798a07fda93dcb5c1b74b90993026d5892486` |
| Verifier (variant N, ID-bound) | `8xXgAmwNjJm6oqWvzGf9mD9tNRko7yXuvvyxsQ2NnLSV` | 979,976 | `09d206e91faf296ca50ec4ee2931e6e0410c495582e76d085f81fd29817a4785` |
| Registry | `E8nfoB5sfQFtsMBFJm4hvLjsyWZJDez4XB8Urn1NHL1z` | 179,312 | `0ff3ed91a16fe3b3a30e5a3a6eec09dba9f4d10827c04fc4ec0966d97d01c328` |
| Upload | `BHqdDLPZoMv9MN31MqfWEZ3P3gCJGzSrHyaN72u4fB5q` | 19,512 | `cd59a36ca0425310b96e25a7908f2bdd6bb848af65ac9b324bcea10c7ac7071f` |

Upgrade authority and payer: `CVZJcAv97von8njTJSyLVQ9X33NAKQYbEXFKnAYvst9t` (every program). Registry governance: `2uGMHUpWUCNbAdkhpPRzCT18V1YZUX3HGAd3M6mU49u7`. Domain: 32 bytes of `0x55`. Registry branch: V1 (`Initialize`, `ScheduleProfile`, `Activate`, `Freeze`).

| Pool | Mint | Master | Vault |
|---|---|---|---|
| SOL (asset 1, unit 1,000,000 lamports) | native | `9BVEVMMXi5zHQ2KUPu8G9JCC8E7LbxggrFmHmj2rGNgo` | `3mLfRGg5EQjgR5hY4ExsDBZwwLLT3ffyD1igraP3Xmrt` |
| SPL (asset 77, unit 1,000 raw) | `6mEVaLGE18m1XEoToCVQH6z3VbdnBwW8oU3kP3m7zhNW` | `3xbwyPTE1kxAMoqrQSwZ8eCnvAiv51PXZ3mscRNovU94` | `GELphHgr95XRxkVDdhSLoqeqdVfB8Xsa7QsHDYs6pQKs` |

Genesis hash `EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG` (devnet). Solana core on the cluster: 4.5.0. All devnet traffic went through `browserdevnet/rpc_throttle.py` to the public endpoint, except the on-chain metadata writes (section 8).

## 2. Eight-payment matrix (helper-driven, signed, one transaction each)

Each payment is one transaction with the 65,372-byte proof staged beforehand through `aspis-upload` (19 transactions, 66,220 staged bytes) and a 1,299,999 CU limit. The settlement transaction verifies the proof and settles the pool; there is no second transaction. The LiteSVM column is the variant-N reference from `v2-pin6-evidence/N_matrix.json`.

| # | Case | Mode | CU (devnet) | Headroom to 1,300,000 | LiteSVM CU | Slots before expiry | Staging (s) | Settlement |
|---:|---|---|---:|---:|---:|---:|---:|---|
| 1 | SPL-transfer-fee0 | expired_first | 1,242,047 | 57,953 | 1,249,163 | 739 | 54.4 | [`9gMsSfFm…`](https://explorer.solana.com/tx/9gMsSfFmsfK2fTzpk7Bito5kb6HiJvLdyfyY45H7XAsNhitTFyxnD7x6KxZfEgpe5wia8A7sDhegQvTvNWGLgWp?cluster=devnet) |
| 2 | SPL-transfer-fee37 | normal | 1,250,918 | 49,082 | 1,258,232 | 737 | 54.8 | [`47QqghB2…`](https://explorer.solana.com/tx/47QqghB2bjD42sSi7XGfT9djq1mDBQsYobpKF733dBGRQhDermNtanDPWTgPAeiiuvuMwiz3zgsBEg9mxq4e6U4N?cluster=devnet) |
| 3 | SPL-withdrawal-fee0 | boundary | 1,248,580 | 51,420 | 1,256,839 | 770 | 45.7 | [`5FSF3TsM…`](https://explorer.solana.com/tx/5FSF3TsMQhJnckzULsTZVFBFSZ6V8uQzxJWMvPMcDgvMPeGSmFCTGKLqycbyPrimqSEaWrT9ymy8ovueBQg25EBT?cluster=devnet) |
| 4 | SPL-withdrawal-fee37 | normal | 1,257,403 | 42,597 | 1,268,670 | 447 | 56.5 | [`3SAusxpB…`](https://explorer.solana.com/tx/3SAusxpBQZ6TMX3GK3kbyohHqj2x6iKoyaKyvxE9aPNskyw3RckVaUHkmgz55RLxAGwBwJrGWYe76c7vFtkCf9tL?cluster=devnet) |
| 5 | SOL-transfer-fee0 | boundary | 1,240,813 | 59,187 | 1,246,079 | 729 | 56.2 | [`4QDxFWvd…`](https://explorer.solana.com/tx/4QDxFWvd9YnNp68kawV9r1VcJytFfa6ajG8QG4TCQDu2pyozk8hkQPyJ6jawKUhp8Vy1PAhGziLggf8mWWvVYKgk?cluster=devnet) |
| 6 | SOL-transfer-fee37 | normal | 1,245,132 | 54,868 | 1,247,056 | 728 | 56.1 | [`8DHpN5Bc…`](https://explorer.solana.com/tx/8DHpN5BcvFk47xGa8exiTVeDiphZQVPf7k1neCy2o7uoD987Tj3XFbtfX73z6cMrG9Eq9Sr7UnNFwf6hEFozfJ9?cluster=devnet) |
| 7 | SOL-withdrawal-fee0 | expired_first | 1,241,878 | 58,122 | 1,250,535 | 769 | 46.2 | [`5N3U5XZA…`](https://explorer.solana.com/tx/5N3U5XZA7maARipyqCMGzD75uEAwxT7uVf6tjuFaV2W4TVcJQMtHAeqWHZgadCVPaPEmXnKaH3JJ1etS5jUYqC8T?cluster=devnet) |
| 8 | SOL-withdrawal-fee37 | normal | 1,245,613 | 54,387 | 1,250,253 | 448 | 56.2 | [`4Uv6F1Fj…`](https://explorer.solana.com/tx/4Uv6F1FjPPkeS9CjdLb5FDduaqythtmT21aXsP4gPV8gjHf6E8CTVKZaw43RSS9tUbNpLcrE7w6SqLEZi83kwpWv?cluster=devnet) |

Peak CU in the matrix: **1,257,403** (measured). Every case is below its LiteSVM reference (difference to the reference between -1,924 and -11,267 CU). The return data of every settlement is 888 bytes and its SHA-256 equals the helper's expected value; vault, destination and payout deltas equal the amount plus fee exactly; the nullifier marker is the 48-byte `ASNF24V1` account.

## 3. Expiry

V2-PIN-6 carries `expiry_slot` (u32 LE at statement bytes 312 to 315) and the Pool rejects with `PaymentExpired` (`0x4153203B`, decimal 1,095,966,779) when the clock slot is past it.

### Expired payments (measured)

The payment is proved and staged with a 150-slot window, then sent after the window has passed. Each rejection is `Custom(1095966779)`, consumed 14,193 to 14,489 CU, did not invoke the verifier, and left every pool account byte-identical.

| Case | Expiry slot | Landing slot | Slots past expiry | CU | Transaction |
|---|---:|---:|---:|---:|---|
| SPL-transfer-fee0 | 536687161 | 536687248 | 87 | 14,193 | [`5z4C8SE8…`](https://explorer.solana.com/tx/5z4C8SE821Szb42zZKFfaDk1rkmhXSb9m57hgnQY1EHYKXCZNukh91LxunmnspiPsAoLzFMNcu7HsAvDXhoEtzoD?cluster=devnet) |
| SOL-withdrawal-fee0 | 536691102 | 536691188 | 86 | 14,489 | [`sKAGC4Jv…`](https://explorer.solana.com/tx/sKAGC4Jv3nZ2fs6LUZrWWEgZpRUk8zX5jFSGVbsMDvnptiKQXDLw2kNedhkH1d94FMR413g2VpEWFR9bX8u2pPZ?cluster=devnet) |

### Acceptance at the boundary (not reached on devnet)

Two cases (SPL-withdrawal-fee0, SOL-transfer-fee0) tried to land a settlement at the last slots before expiry, three attempts each. All six attempts landed after expiry and were rejected with `PaymentExpired`; each case then settled with a fresh proof and a long window (rows 3 and 5 of the matrix).

| Case | Attempt | Expiry slot | Slot when sent | Landing slot | Slots before expiry |
|---|---:|---:|---:|---:|---:|
| SPL-withdrawal-fee0 | 0 | 536688033 | 536688147 | 536688156 | -123 |
| SPL-withdrawal-fee0 | 1 | 536688319 | 536688389 | 536688399 | -80 |
| SPL-withdrawal-fee0 | 2 | 536688562 | 536688645 | 536688654 | -92 |
| SOL-transfer-fee0 | 0 | 536689727 | 536689800 | 536689809 | -82 |
| SOL-transfer-fee0 | 1 | 536689971 | 536690043 | 536690052 | -81 |
| SOL-transfer-fee0 | 2 | 536690215 | 536690297 | 536690307 | -92 |

Cause (measured): the expiry is fixed in the proved statement before the 19 staging transactions are sent. Proving takes 4.6 s and staging 46 to 56 s through the throttled public endpoint, so the 150-slot window of these attempts had already elapsed when the wait for "expiry minus 2" began (on the first attempt of each case the polled slot was already 114 slots, respectively 73 slots, past expiry when the wait ended). The send path itself was not the delay. Exact-slot and one-slot-before-expiry acceptance was observed on a local validator rehearsal of the same runner (gaps 0 and 1 slot, Agave 4.4.2 test validator, 100 ms slots; that log is not kept in this repository); no such acceptance was obtained on devnet. A dedicated single attempt was planned and not run: each pool holds four spendable notes and the matrix spends all four, so a fifth payment needs a new deposit and checkpoint, which was out of the agreed scope. The expiry theorem itself is a Lean result and is not re-established by this devnet run.

## 4. Negative set

All negatives are signed transactions sent with `skipPreflight`; every rejected transaction leaves the protected accounts (master, checkpoint, lane, page 0, marker, vault, destination, wrong destination, payout) byte-identical.

| Kind | Where | Result | CU |
|---|---|---|---:|
| replay | settled payment sent again (8 cases) | {"Custom": 1095966758} | 19,113 to 32,506 |
| wrong_destination | withdrawal to a destination other than the proved one (fee-37 withdrawals, 2 pools) | {"Custom": 1095966770} | 20,520 to 21,960 |
| tampered_expiry | request carries expiry+1; the verifier CPI rejects it (fee-37 withdrawals, 2 pools) | "InvalidInstructionData" | 462,081 to 468,558 |
| altered_proof | one byte of the staged proof flipped, restored afterwards (fee-37 withdrawals, 2 pools) | "InvalidInstructionData" | 1,170,386 to 1,175,143 |

`Custom(1095966758)` is the nullifier-marker replay error and `Custom(1095966770)` the destination mismatch. The tampered-expiry request changes only the u32 at statement bytes 312 to 315; the Pool accepts the clock check and the verifier CPI rejects the altered statement after 462,081 to 468,558 CU, so the expiry is bound to the proof.

### Retired width-8 instructions (14 rejections, 7 per pool)

| Instruction | Target | Result |
|---|---|---|
| retired_pool_ASQ8 | Pool | `InvalidInstructionData` on both pools, CU 3,735 to 4,271 |
| retired_pool_AS8I | Pool | `InvalidInstructionData` on both pools, CU 2,634 to 2,991 |
| retired_pool_AS8C | Pool | `InvalidInstructionData` on both pools, CU 2,650 to 2,650 |
| retired_pool_AS8D | Pool | `InvalidInstructionData` on both pools, CU 1,574 to 1,932 |
| retired_verifier_stage1_3_10 | Verifier | `InvalidInstructionData` on both pools, CU 538 to 538 |
| retired_verifier_stage1_3_11 | Verifier | `InvalidInstructionData` on both pools, CU 538 to 538 |
| retired_verifier_ASQ8 | Verifier | `InvalidInstructionData` on both pools, CU 546 to 546 |

## 5. CLI wallet matrix (client R12 `cli_wallet_v2`, passphrase mode)

Run by `devnet6/cli_devnet6.py` with `relayer_v2` (Registry V1 address overlay `relayer_registry_v1.py`, applied to the pinned source, SHA-256 of the pinned file checked), `cosigner_v2` (SPL deposits), and `keeper_v2`. Per pool, wallet A deposits 300 units, sends wallet B two private transfers (fee 37 then fee 0), and wallet B withdraws twice (fee 37 then fee 0), all with `--expiry-window 600`. Wallet A ended at 83 units and wallet B at 93 units on both pools; destination balances equal the withdrawals exactly (SOL 30,000,000 and 20,000,000 lamports; SPL 30,000 and 20,000 raw), and the relayer payout received the fee of the fee-37 withdrawal (SOL 37,000,000 lamports; SPL 37,000 raw).

Deposits: SOL **738,418 CU** ([`51aRKahv…`](https://explorer.solana.com/tx/51aRKahvQufK3zctd3Yn9meuyL5mLmaHBheQUBKzy6Q1UucHCYtZEKx9e8WHV6ytMEG3vXRTqXZLQ5zdF34kP27G?cluster=devnet)), SPL **752,857 CU** ([`5TpGzVFg…`](https://explorer.solana.com/tx/5TpGzVFg2oTs6TNgYLgYTJ3dUDA7DhoLe2aTg3vkoyZMhfqeVvKbpQU9GFTfyzpSZF5y4RsaSiaXzV9RUzEAgAnJ?cluster=devnet)).

| Pool | Payment | Fee | CU (devnet) | Headroom | Proof (s) | Wall (s) | Slots, expiry set to landing | Slots before expiry | Settlement |
|---|---|---:|---:|---:|---:|---:|---:|---:|---|
| SOL | transfer | 37 | 1,242,602 | 57,398 | 5.9 | 112.5 | 423 | 177 | [`5XkUr2JW…`](https://explorer.solana.com/tx/5XkUr2JWdUUfHEF8SkykkAndKkxmS4TkV1D6eDYJmN4uqgPQ4iBYvuTtmSMxiAVPMc4GWhcUixQFHWjcA3didWUb?cluster=devnet) |
| SOL | transfer | 0 | 1,240,818 | 59,182 | 5.9 | 100.0 | 369 | 231 | [`2xtpgFHD…`](https://explorer.solana.com/tx/2xtpgFHD4CakDx1xRkKdMME3cBq2WXcLPwpMKjV7exgfrv5JJJ5E2CV3YXj6PuuJdTrx5u7jugUmz4cosmVQKr7?cluster=devnet) |
| SOL | withdrawal | 37 | 1,240,876 | 59,124 | 5.8 | 99.4 | 365 | 235 | [`2872o6Sc…`](https://explorer.solana.com/tx/2872o6Scf3CpAS379xLFx2erkVns8BYGAHgKXwyr4qadWWrGzFPkg1UGAMAv1iYqJmWV9Y4GtWa6Maua77h77tvD?cluster=devnet) |
| SOL | withdrawal | 0 | 1,238,607 | 61,393 | 5.8 | 99.2 | 320 | 280 | [`WjFjRUZD…`](https://explorer.solana.com/tx/WjFjRUZDZ9cHtj9i27MH998xAuvu7TBqRmXeV2ihomqh2KK5YqUwt4Temw4YR95W5CVP8dVQsvvDNzLyukPn3VZ?cluster=devnet) |
| SPL | transfer | 37 | 1,248,677 | 51,323 | 5.8 | 99.2 | 368 | 232 | [`3FDnWsU8…`](https://explorer.solana.com/tx/3FDnWsU8nMvtCH8RxkXJFhmDKsTooEKuCWdH5oVdnahjzaYETHabwtQBsaajdkCPLEc6LtueFTvEKmerh9a3rUSk?cluster=devnet) |
| SPL | transfer | 0 | 1,239,990 | 60,010 | 5.8 | 99.2 | 364 | 236 | [`VzkBL76Y…`](https://explorer.solana.com/tx/VzkBL76YtTd2VmG1wDvBSicTj6Us7zVWN4ZAb8rT4CwJ2zb2Dc2oh9oRQj2yjjKCXDoUWrLVJX4swjZ9huutqGq?cluster=devnet) |
| SPL | withdrawal | 37 | 1,260,937 | 39,063 | 5.9 | 99.0 | 364 | 236 | [`gVvf6fK1…`](https://explorer.solana.com/tx/gVvf6fK1ie27w1Jb8KyUm4eY5ETHsmxn9Jw6Ztm68sehKEfQc6uGW3xYuQe5dPMGsVcCuys56FszpXTbSbxxyRk?cluster=devnet) |
| SPL | withdrawal | 0 | 1,245,589 | 54,411 | 5.9 | 98.1 | 320 | 280 | [`3tAHGwKw…`](https://explorer.solana.com/tx/3tAHGwKwnKAF3kyiMAQokRJGxQpiyhmkhVGhRUFySjT3chz5DRTaTRk2Z86J3PT59Fk4uEbNev6VdVwMA4Pyh7GE?cluster=devnet) |

Peak CU in the CLI matrix: **1,260,937** (SPL withdrawal, fee 37). Every payment reports `proof_bytes` 65,372 and `verify_cu` below 1,299,999. Wallet outputs were checked for the passphrase and the RPC address and contain neither.

### How the expiry is chosen

Both wallets read the confirmed slot once, before proving, and set `expiry_slot = slot + window`. The CLI reads it after its scan and checkpoint check and before it builds the proof (the payment path of `cli-wallet/src/main.rs`, option `--expiry-window`, default 150); the browser reads it through `expiry.js` (`DEFAULT_EXPIRY_WINDOW_SLOTS`, 150, no setter reachable from the page). Neither sets the expiry after staging, and the statement cannot be re-stamped after staging because the expiry is part of the proved statement. This run passed `--expiry-window 600` to the CLI; it did **not** run the CLI with its default 150. With 150 the CLI would have been rejected as expired in this environment.

Measured slots from setting the expiry to landing: CLI 320 to 423 (window 600; wall 98 to 112 s) and browser 300 to 359 (window 800, scratch `expiry.js`; step time 79 to 100 s). Helper-driven matrix payments needed about 230 to 270 slots from window start to landing for the first attempts of section 3. Staging (46 to 56 s for 19 transactions through the throttled public endpoint) is the dominant term; proving is 3 to 6 s.

Recommendation for the shipped browser default (a proposal; no shipped file is changed by this job): raise `DEFAULT_EXPIRY_WINDOW_SLOTS` to cover the worst measured pipeline with margin, for example 600 slots (about 2 minutes at the observed rate of 3.5 to 4.8 slots per second, against a worst measured 423), and keep reading the slot once before proving. Setting the expiry after staging is not possible without proving again, because the proof binds it. A longer window widens the interval in which a staged but unsent payment stays valid; the nullifier marker still makes every payment single-use.

## 6. Browser wallet run (client R12, headless Chromium, phrase mode)

Headless Chromium (`chrome-headless-shell`) drove `v2-browser-wallet/web` against a local demo server, `relayer_v2` (V1 overlay), and the same devnet pools, with the wallet's test signer and a 24-word recovery phrase (random-seed mode; each run restores from a 0600 file; the phrase is never printed). Proving ran in the page, 8 threads, shared-array-buffer multi-threaded mode. Coin selection was `largest`. All operations below are one transaction each for the verification and settlement; the shield (deposit) is one transaction.

**First attempt, default window (150 slots): every private send and withdrawal failed.** The deposits settled; all four payments were rejected by the Pool with `PaymentExpired` (the relayer logged `Custom(1095966779)`), and the page reported "Outcome unknown; do not resend". Cause: the 150-slot window expires during the 46 to 56 s staging on the throttled public endpoint (section 5). The records are in `devnet6/evidence/browser/default_window_150/`. The relayer's orphan sweep then closed the abandoned staging accounts and returned 178,161,500 lamports.

**Rerun with a scratch copy of `expiry.js` whose default is 800 slots** (the shipped file is untouched; the copy differs only in that constant). Operations in order of the final evidence:

| Phase | Operation | Fee | Amount | CU (devnet) | Slots before expiry | Browser proof (s) | Step (s) | Settlement |
|---|---|---:|---:|---:|---:|---:|---:|---|
| sol37 | shield_sol | - | 0.3 | 738,334 | - | - | 5.3 | [`8AAPjc2A…`](https://explorer.solana.com/tx/8AAPjc2A3L86YUXfcbo2u2JqccbtqXxPPNQemjogd4HU7aNdx8uNV4Qw98qV6U9B5o4qjBN9oP22c9vpjeQfUts?cluster=devnet) |
| sol37 | transfer_sol_fee37 | 37 | 0.1 | 1,243,414 | 447 | 3.35 | 87.8 | [`w79nUREK…`](https://explorer.solana.com/tx/w79nUREKLqb3yukTqFkCWPjYve7nzzyPD6c9KahSesb5gaj9Tay6oWtaZhy2w7gF9UdQqDhqrYwNvT8jee2jh2t?cluster=devnet) |
| sol37 | withdraw_sol_fee37 | 37 | 0.05 | 1,245,162 | 500 | 3.05 | 78.9 | [`5GhZm5Vj…`](https://explorer.solana.com/tx/5GhZm5VjWjUaC8Poxs1FARFSUZfvABSJ5rU8xdM1paAdo9FNbJbGiEtbCCYXDg4kqKYTByNPY2ksnQdLRwBrkQhw?cluster=devnet) |
| sol0 | shield_sol_2 | - | 0.1 | 738,335 | - | - | 5.5 | [`ZA2jEVji…`](https://explorer.solana.com/tx/ZA2jEVjiz1CRZG7zGv5TUEPjGZgjjMsYdhuCk3a6JG3hQD8kVDxr4RLiWGsddbhTxaGSFFUaQv5p9qRpBPSMnwB?cluster=devnet) |
| sol0 | transfer_sol_fee0 | 0 | 0.02 | 1,241,647 | 443 | 3.35 | 88.7 | [`A6U4v8k5…`](https://explorer.solana.com/tx/A6U4v8k5BnsdvkBjGNMGVXUWwXuFi5jRixzcjkGpr6fb8YBKDc1JQ3UqA9htQQYA1czr2L2hp1LPxAUBVfbo6Kr?cluster=devnet) |
| sol0 | withdraw_sol_fee0 | 0 | 0.03 | 1,241,320 | 442 | 3.07 | 92.3 | [`3kE4Pawy…`](https://explorer.solana.com/tx/3kE4PawyDTKkP7oNqrmzFxnwQQkardxmZP1V9xW39RpoLdTKJoH1kbw18CjDANDUVT8D7eyBqnX7rUVj9npzzYCM?cluster=devnet) |
| spl37 | shield_spl | - | 1 | 745,408 | - | - | 6.5 | [`48TfA1V1…`](https://explorer.solana.com/tx/48TfA1V1bSMcZXtx6UbDkz9YEBbMoDEz5mvNCJVbvoyQ3wmBb7CdonWC2YgMPhADcAguQ8cm519JZiLC76MStT1W?cluster=devnet) |
| spl37 | transfer_spl_fee37 | 37 | 0.3 | 1,253,583 | 441 | 3.37 | 99.6 | [`5YWcex61…`](https://explorer.solana.com/tx/5YWcex61KpDt9teMMj6CQKRMg2d9YtoSLX8KYfPZQaRnXLgZkDKmZXKznsoWq9v5PXTZsA47D2wW3uBV6aeqMTLP?cluster=devnet) |
| spl37 | withdraw_spl_fee37 | 37 | 0.2 | 1,259,375 | 448 | 3.13 | 91.0 | [`4gt8fTiP…`](https://explorer.solana.com/tx/4gt8fTiP7ArW4rVLKb18797YQR4TTGwYoHSt8baZXzPpQfv1WLpnZp6ZVomvkgsrRydZSQ1LjUnNKXhdYgmgvH6r?cluster=devnet) |
| spl0 | withdraw_spl_fee0 | 0 | 0.1 | 1,247,763 | 495 | 3.45 | 88.0 | [`2wadtEtP…`](https://explorer.solana.com/tx/2wadtEtP3ZpCbeDr2oB7ARtzw8H43EtDd6KeCaYQ5nSeumnL8NLS91N3NUw4iTgK1DDt8iaLMqErUmpJznA9dtLE?cluster=devnet) |
| drain_sol | drain_sol_fee0 | 0 | 0.163 | 1,240,978 | 443 | 3.47 | 89.4 | [`Pesnh6eM…`](https://explorer.solana.com/tx/Pesnh6eMbzt1uXwLAA6awL7yrrXoTMkz5DxoTX9UM5CgvV8xGxKBaAfQyLusC4kDbs4BiuhUcopoPe9dkt8ka3a?cluster=devnet) |
| drain_sol | drain_sol_fee0 | 0 | 0.163 | 1,239,374 | 449 | 3.05 | 90.9 | [`26NxpJXd…`](https://explorer.solana.com/tx/26NxpJXdBLEq1NfkgRU58wWgUQXXMNKfKoi6fT1MLm3eUN77aTAQdJQuAy17YrUUiDGLKDGzFuXtzrthVgEspRQX?cluster=devnet) |
| drain_sol | drain_sol_fee0 | 0 | 0.100 | 1,243,191 | 443 | 3.13 | 91.7 | [`3EeFcPhs…`](https://explorer.solana.com/tx/3EeFcPhsXiF3T6zGGnJQJvN4rNgCEZwNFQqGkPUGzaF8EpwrvdBNQ3wFUBHJhDofVWqjtTWbhWB2mSZLX4dwvAg5?cluster=devnet) |
| drain_sol | drain_sol_fee0 | 0 | 0.100 | 1,239,589 | 495 | 3.12 | 81.3 | [`252dT5VG…`](https://explorer.solana.com/tx/252dT5VGLRutpkp5cjubsC9M51g4mgt8Nz6F8aqJAMLttTbe671yVKvFKdEfdtoJPDQCidEZdp9jisbwG4pU6myJ?cluster=devnet) |

Peak CU in the browser run: **1,259,375** (SPL withdrawal, fee 37). Deposits settle at 738,334 to 745,408 CU. The shield, private send (to a second account of the same wallet, addressed through its `aspis1` post-quantum address), withdrawal, and the recipient-side scan all completed in the page.

### Fresh-profile rescan

A fresh Chromium profile with no saved wallet restored the SOL wallet from the phrase and rescanned the pool: account 0 holds notes [100, 100, 163, 163] and account 1 holds [20, 100] (units of 0.001 SOL), connect and sync 106.7 to 178.8 s, duplicate-nullifier warning hidden. `devnet6/rescan_expected.py` recomputes the expected note sets from every confirmed SOL browser operation across all attempt files (largest-first selection, each signature counted once) and compares them with the rescan (`browser/rescan_expected.json`): account 0 and account 1 both match. The in-script comparison in `browser/rescan.json` (and `rescan_collided.json`) shows `main_match: false` because it compared against the `sol0` phase snapshot, which predates the `sol37` phase of the final order; it is a baseline error of the script, not a scan difference.

Provenance of each note (units of 0.001 SOL, signatures abbreviated; full ones are in the evidence files): account 0 first held the 300 note of shield `h7uR…` (first attempt) and the 100 note of shield `2WfP…` (first attempt, `default_window_150/sol0.json`). The second `sol0` attempt added a 100 note (shield `ZA2j…`). Transfer `A6U4…` (20, fee 0) spent the 300 note and left change 280; withdrawal `3kE4…` (30, fee 0) spent the 280 note and left change 250. The final `sol37` run shielded 300 (`8AAP…`); transfer `w79n…` (100, fee 37) spent that 300 note and left change 163; withdrawal `5GhZ…` (50, fee 37) spent the 250 note and left change 163. The result is account 0 = [100, 100, 163, 163]. Account 1 received 20 from `A6U4…` and 100 from `w79n…`. The ordered trail with every intermediate note set is in `browser/rescan_expected.json`.

### Drain

After the rescan, `drain_sol` withdrew every remaining account-0 note at fee 0 (163, 163, 100, 100; the four rows marked `drain_sol` above), leaving no unspent notes. Earlier drain attempts failed: two runs overlapped because the script that was driving a stopped phase kept running and started its remaining phases concurrently with a second chain (an operator error in this run), then a clean pass failed once at the page's `/submit/async` request ("Outcome unknown") with later attempts blocked by the wallet's "previous payment may still be settling" guard. A sampler recorded the relayer alive and listening on its port in 265 of 276 samples across the final pass (the other 11 were before the stack started and after it stopped), and that pass drained all four notes. The earlier failure after the overlap is not isolated; the guard state left by the collided attempts is the likely cause. `drain_spl` failed at page connect and was not repeated: the two 663-unit SPL notes (test mint) stay in the SPL pool.

## 7. SOL spent and recovered

All figures are lamports read from the finalized payer balance (measured) or derived by subtraction (marked derived).

| Item | Lamports | SOL |
|---|---:|---:|
| Payer before PIN-6 (measured) | 10,696,615,881 | 10.696616 |
| Payer after the final sweep (measured) | 12,494,785,856 | 12.494786 |
| Returned by closing the V2-PIN-5 programs (measured, section 9) | 6,365,163,700 | 6.365164 |
| Net cost of the PIN-6 deployment and all runs (derived: PIN-5 return minus payer change) | 4,566,993,725 | 4.566994 |
| of which locked in the four upgradeable programs (program and ProgramData rent, measured) | 3,845,082,700 | 3.845083 |
| of which on-chain metadata accounts, four (measured) | 3,926,875 | 0.003927 |
| of which pool PDAs, registry accounts, checkpoints, test mint (matrix run, measured) | 274,904,425 | 0.274904 |
| of which SOL vault principal left in the pool (vault 406,329,600 minus 329,600 rent, measured) | 406,000,000 | 0.406000 |
| residual: transaction fees, nullifier markers and PDAs of the CLI and browser runs (derived) | 37,079,725 | 0.037080 |

The four PIN-6 programs stay open (closing them would return about 3.845 SOL through the recovery path of section 9). Throwaway keys of the CLI run and of the browser run were swept to the payer, and the test SPL token accounts were burned and closed (the final sweep moved the payer from 10,281,462,156 to 12,494,785,856 lamports, which includes the throwaway balances and the PIN-5 return). The SOL vault retains the principal of the matrix, CLI and browser deposits that were not withdrawn; the vault cannot pay out except through proved withdrawals, so this SOL is left in the pool, as in DEVNET5. The relayer orphan sweep and the runner's recovery step left no open staging account: a program-account query on the upload and verifier programs returned zero accounts, and the registry holds its four expected accounts (registry and entry per pool).

## 8. On-chain metadata (Program Metadata program)

Each program has a canonical `security` metadata account at the Solana Program Metadata program (`ProgM6JCCvbYkfKqJYHePx4xxSUSqJp7rh8Lyv7nk7S`), written with the upgrade authority through `@solana-program/program-metadata` 0.11.2 (`program-metadata write security <program> <file> --format json`). No ELF was changed. Fields: `name`, `project_url`, `source_code` (repository root), `contacts` (a link to the repository), `policy` (the repository URL, because no `SECURITY.md` exists on the default branch), `preferred_languages` (`en`). Each account was read back with `program-metadata fetch` and decodes to the JSON written. The JSON files are kept in the run directory, not in this repository. The contact field is a repository link. A direct owner contact (owner email, on-chain only) was requested and is not part of what was written in this run; it needs the owner's own confirmation before it goes on-chain.

| Program | Program ID | Metadata account | Size (bytes) |
|---|---|---|---:|
| Aspis V2 Verifier | `8xXgAmwNjJm6oqWvzGf9mD9tNRko7yXuvvyxsQ2NnLSV` | `7srrp7Qa36Qvjr8BfeYDotgtdaQXNGJmn9utUFeuWqcj` | 253 |
| Aspis V2 Pool | `G21L5ochZzvYjKVsKzfZtEjNFeRsvAp96btu7MqNS3Rt` | `923TyT4UVWq4muv4FypPuutSVyHSWrWW1aga8FwQtfT9` | 252 |
| Aspis V2 Registry | `E8nfoB5sfQFtsMBFJm4hvLjsyWZJDez4XB8Urn1NHL1z` | `AGbuSbvKLVz2b1fXs34DkNm833gcDZ5SH6ZaeBP35vqp` | 255 |
| Aspis V2 Upload | `BHqdDLPZoMv9MN31MqfWEZ3P3gCJGzSrHyaN72u4fB5q` | `GNe32yph5HZSKZJ29nDMgtXsC8UWJrTKUm1X8ScZwYUG` | 253 |

## 9. V2-PIN-5 devnet deployment closed

`ops/recover.py --allow-devnet --close-programs` ran against the DEVNET5 ledger (a copy of the ledger and all key files were kept first). All four upgradeable PIN-5 programs were closed; the payer received **6,365,163,700 lamports (6.365164 SOL)**, matching the DEVNET5 prediction of 6,365,183,700 less 20,000 in fees. The four 36-byte program shells (1,689,200 lamports) remain on-chain by design of Loader V3. The PIN-5 pools and vault can no longer settle; the principal in the PIN-5 SOL vault stays there.

| Program | ID | ProgramData returned |
|---|---|---:|
| Verifier | `GqLmXAwZ8zkGCYdp1uWcoqwzphaZQnYQC9Rc7qLPtSfp` | 4,535,180,275 |
| Pool | `E8BrFNn5eYHaBY7z78u8MBpS7ow3XKtQ3jkSu5AzEC2e` | 1,301,515,875 |
| Upload | `DvVHkSfvYg8URQGEF8mhowRU22DVQNgJbD7LtCbQXC9y` | 57,481,875 |
| Registry | `9YrmdX14pTYVCmdTbnFEF9bSpABYod2JNZ1Zo3RcijyP` | 470,985,675 |

## 10. Summary of results and findings

- All eight helper-driven payments and all eight CLI payments settled in one transaction each; the browser run settled shields, private sends and withdrawals on both pools. Peak CU: 1,257,403 (helper matrix), 1,260,937 (CLI), 1,259,375 (browser), all below 1,299,999 (measured).
- `PaymentExpired` rejects expired payments without invoking the verifier and without touching state (measured, 2 cases); tampering with the expiry in the request is rejected by the verifier CPI (measured, 2 cases).
- The 14 retired width-8 instruction negatives are rejected with `InvalidInstructionData` (measured).
- Boundary acceptance was not obtained on devnet (section 3); it was observed only on the local validator.
- The shipped 150-slot window is shorter than the measured staging pipeline on the public endpoint. This is a finding about the default, not about the Pool (section 5 gives a proposed value).
- Drain of the SPL pool and a fifth boundary payment were not completed (sections 3 and 6).
- `pin_check18` passed 7 of 7 and `pin_check19` 5 of 6 on the sparse documentation tree; its `closure_check6 --client-apply` step needs the full source tree and was not replayed here. A copy of the check on the build host used the ID-bound verifier ELF, which differs from the canonical pin by design, so it was not counted as a replay.

## 11. Reproduction

`devnet6/run_devnet6.py` (phases `setup`, `matrix`), `devnet6/cli_devnet6.py`, `devnet6/devnet_prepare6.py`, `devnet6/devnet_browser_run6.py`, `devnet6/devnet_sweep6.py`, `devnet6/rescan_expected.py`, `devnet6/cli_expiry_measure.py` and `devnet6/make_ids.py` produced the evidence in `devnet6/evidence/`. `devnet6/patch_helper_pin6.py` turns the DEVNET5 helper into `v2_devnet6_helper.rs` (reads `expiry_slot` from the request). `devnet6/relayer_registry_v1.py` is the Registry V1 overlay for the relayer. The build host and its paths are not recorded in this repository.

