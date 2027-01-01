# Aspis V2 on devnet: V2-PIN-10 in-place upgrade and acceptance run (DEVNET10)

This record covers the in-place upgrade of the live Solana devnet deployment from [V2-PIN-9](DEVNET9.md) to [V2-PIN-10](V2-PIN-10.md) on 1 January 2027, together with the pre-upgrade LiteSVM rehearsal, post-upgrade acceptance suite, live public browser wallet payment, and devnet deposit-limits verification. All program IDs, `ProgramData` accounts, pool masters, lanes, vaults, note trees, and on-chain Program Metadata accounts remained in place without closing, recreating, or migrating any pool. The live public demo (`aspis-v2-demo`), Kora relayer gateway (`aspis-v2-gateway-devnet`), and checkpoint keeper (`aspis-v2-keeper-devnet`) remained running throughout with zero restarts or reconfigurations. Every quantity below comes from a committed JSON file under `devnet10/evidence/` or `pin10rc/receipts/` and is labelled as measured on devnet, derived by arithmetic, or measured in LiteSVM.

## 1. Preflight and LiteSVM in-place upgrade rehearsal

Before building or upgrading any binary, `bash docs/v2-128/pin10rc/pin_check10.sh .` passed all V2-PIN-10 manifest and integrity checks (`PIN_CHECK10: PASS`). Rebuilding the ID-bound devnet verifier under Profile N (`fat`, `codegen-units = 1`, `opt-level = 2`, sBPF v3, crates.io `solmath-fields = "=0.1.0"`) with `ASPIS_R1_POOL_PROGRAM_ID` set to `HCPGQStVDi2gTAJmohZGhWgUfUhzxqC3uzppuK7q8ZQ4` and `ASPIS_R1_REGISTRY_PROGRAM_ID` set to `7DSdKPaWmRvboYB1ZjapREFtErRNbkbswGTCf4LFJfip` produced a 732,504-byte ELF (`5c853ef418fbcb18…`, zero frame diagnostics) differing from the canonical unbound PIN-10 verifier (`cab013196e4ffb28…`) in 64 bytes within file offsets `0xf0` to `0x12f`. The Pool binary is the canonical V2-PIN-10 ELF (`d438bf3c9e0187f8…`, 339,864 bytes, zero frame diagnostics). The Registry (`0ff3ed91…`) and Upload (`cd59a36c…`) binaries are byte-identical to V2-PIN-9 and were left untouched.

The committed V2-PIN-10 receipts already include LiteSVM in-place upgrade matrices at vault authority bumps 241 and 254 ([matrix_upgrade_241.json](pin10rc/receipts/matrix_upgrade_241.json), [matrix_upgrade_254.json](pin10rc/receipts/matrix_upgrade_254.json), eight payment cases each with expiry and replay checks) and an upgrade-without-limits rehearsal ([upgrade_nolimits.json](pin10rc/receipts/upgrade_nolimits.json)). Those receipts use the Rust test harness directly rather than the unchanged Client R19 binaries served by the live demo. To close that gap before touching live devnet, I ran an end-to-end LiteSVM rehearsal ([rehearsal_litesvm.json](devnet10/evidence/rehearsal_litesvm.json), 82.65 s, 126,112 KiB peak RSS, 0 swaps) starting from the V2-PIN-9 ELFs (`6e7e3627…` Pool and `6c2b434b…` Verifier), creating SOL and SPL pre-upgrade deposits, a relayer transfer, an uncheckpointed deposit, and a pending withdrawal note with unchanged Client R19 binaries (`cli_wallet_v2`, `relayer_v2`, `cosigner_v2`, `keeper_v2`), upgrading both programs in place without restarting services (`Pool` at slot 379, `Verifier` at slot 380), and verifying unchanged pool masters and vaults. Unchanged Client R19 immediately detected the PIN-10 Pool via `ProgramData` `deploy_slot` invalidation and the `"aspis-deposit-limits"` ELF seed marker (`supports_limits = true`), refused `--deposit-limits off`, spent pre-upgrade notes through both the relayer and self-submit paths, deposited with the trailing limits PDA (unset, no cap configured), transferred via relayer, and withdrew via self-submit on both SOL and SPL pools.

| Rehearsal step (LiteSVM, measured, unchanged Client R19) | SOL CU | SPL CU |
|---|---:|---:|
| Pre-upgrade deposit (`AS2D`, V2-PIN-9 Pool) | 741,427 to 744,483 | 748,547 to 750,017 |
| Pre-upgrade transfer via relayer (`ASQ2`, V2-PIN-9) | 1,168,251 | 1,170,196 |
| Post-upgrade spend of pre-upgrade note (withdrawal, relayer) | 1,031,531 | 1,048,560 |
| Post-upgrade spend of pre-upgrade note (transfer, self-submit) | 1,023,300 | 1,025,193 |
| Post-upgrade deposit (`AS2D`, limits PDA unset) | 242,667 | 241,856 |
| Post-upgrade transfer via relayer | 1,029,125 | 1,037,506 |
| Post-upgrade withdrawal via self-submit | 1,023,850 | 1,035,355 |

Both pools ended at exact reconciled unit balances (Alice 236, Bob 113).

## 2. In-place upgrade and before/after state

Before upgrading, I deposited one 60-unit note on the SOL pool (slot 539590110) and one 60-unit note on the bump-241 SPL pool (signature [`3JfcLgVK…`](https://explorer.solana.com/tx/3JfcLgVKysXrkjaoZSRqrkSQ8N8vCPnYgqBGNiQrCfFyfqxDvWBJReRhKYEeBsTECjtUwuvrDamZeXzf2XSd1MFs?cluster=devnet), slot 539590404, 743,881 CU under PIN-9, checkpointed at sequence 13) so that post-upgrade acceptance could spend pre-upgrade notes on both pools ([pre_deposits.json](devnet10/evidence/pre_deposits.json)). I then captured the finalised pre-upgrade state at slot 539590647 ([pre_upgrade_state.json](devnet10/evidence/pre_upgrade_state.json)).

Because `aspis_pool.so` grew by 26,152 bytes from 313,712 to 339,864 bytes, I extended Pool `ProgramData` (`7GDdS26Jp2YCrYjFBjwgR8xvJsewSFByRJY4txd5LEc5`) by 26,152 bytes using `BPFLoaderUpgradeable::ExtendProgram` ([`2G8nMNfM…`](https://explorer.solana.com/tx/2G8nMNfM3LCaew5HfurdsQv7FWj1Rmx298tDdcee99E9y4tT4ekKJgZGxNEcku4c5uJzM2CCLzkaLxnaHYLAqcZm?cluster=devnet), slot 539590798, 2,520 CU, [pool_pd_txs.json](devnet10/evidence/pool_pd_txs.json)). I then uploaded and upgraded the Pool (378 write transactions, 22.166 s, [`3VbBDYoH…`](https://explorer.solana.com/tx/3VbBDYoHWj2LF2XTfQxBdzGH9H4jCgCjcWSFbQTKL4urjfMw3FEknjQWZVqVnLe9CjDqvz5tpb5TuJ29VEiT3dKJ?cluster=devnet), slot 539591373, 2,370 CU, [upgrade_pool.json](devnet10/evidence/upgrade_pool.json)) and the Verifier (814 write transactions, 180.338 s, [`fZTQ7x2a…`](https://explorer.solana.com/tx/fZTQ7x2aPPquAbN73w4nJ2Esr5bHQaQpD7U2kR98b455ow9HBcHYH9rgJoAy6YMBZ8zyU8q79RSFTSLqEs6u3kB?cluster=devnet), slot 539592128, 2,370 CU, [upgrade_verifier.json](devnet10/evidence/upgrade_verifier.json)). The Verifier ELF shrank by 124,720 bytes, so `BPFLoaderUpgradeable::Upgrade` truncated its `ProgramData` and refunded 321,154,000 lamports in rent to the upgrade authority (`CVZJcAv97von8njTJSyLVQ9X33NAKQYbEXFKnAYvst9t`), offsetting the 67,341,400 lamports added for extending the Pool.

Dumping all four programs at finalised slot 539592135 ([post_upgrade_state.json](devnet10/evidence/post_upgrade_state.json)) confirmed exact SHA-256 matches with zero trailing bytes on both upgraded binaries, unchanged `ProgramData` addresses and upgrade authority, and byte-identical `Registry` and `Upload` binaries.

| Program | Action | Program ID / ProgramData | ELF bytes (before / after) | Deploy slot (before / after) | Dump SHA-256 (after) |
|---|---|---|---|---|---|
| Pool | Extended (+26,152 B), upgraded in place | [`HCPGQStV…`](https://explorer.solana.com/address/HCPGQStVDi2gTAJmohZGhWgUfUhzxqC3uzppuK7q8ZQ4?cluster=devnet) / `7GDdS26J…` | 313,712 / 339,864 | 538830228 / 539591373 | `d438bf3c9e0187f80fddf850d73fac28d0fc098429d96ba11baf74694607bfa5` |
| Verifier (ID-bound) | Upgraded in place (-124,720 B) | [`Co3qeU1z…`](https://explorer.solana.com/address/Co3qeU1zWaLvAZoqgLuYRv8gnKtu5cFBhWFWWAtSuKS4?cluster=devnet) / `9mYAxgTi…` | 857,224 / 732,504 | 538830384 / 539592128 | `5c853ef418fbcb18b997f4c8529bd0540d3c1d6f3422988c658951168e599a00` |
| Registry | Unchanged (byte-identical to PIN-9) | [`7DSdKPaW…`](https://explorer.solana.com/address/7DSdKPaWmRvboYB1ZjapREFtErRNbkbswGTCf4LFJfip?cluster=devnet) / `9bUcG493…` | 179,312 / 179,312 | 537477786 / 537477786 | `0ff3ed91a16fe3b3a30e5a3a6eec09dba9f4d10827c04fc4ec0966d97d01c328` |
| Upload | Unchanged (byte-identical to PIN-9) | [`6PYiup2n…`](https://explorer.solana.com/address/6PYiup2nQ8CoYtRSYwzev4YX2t1n9ZY3wXEC7VYZx7Kk?cluster=devnet) / `D49x4vbZ…` | 19,512 / 19,512 | 537477868 / 537477868 | `cd59a36ca0425310b96e25a7908f2bdd6bb848af65ac9b324bcea10c7ac7071f` |

| Pool state invariant (measured, finalised) | Before upgrade (slot 539590647) | After upgrade (slot 539592135) | Match |
|---|---:|---:|---|
| SOL master SHA-256 (`9CFPBaMv…`) | `f811a3f337b73215…` | `f811a3f337b73215…` | exact |
| SOL vault balance (`FbjH5JQo…`, lamports) | 4,533,329,600 | 4,533,329,600 | exact |
| SOL leaves / next checkpoint seq | 153 / 131 | 153 / 131 | exact |
| SOL global root (checkpoint 130) | `c31f1d29ceb0cc3e…` | `c31f1d29ceb0cc3e…` | exact |
| SOL limits PDA (`37wJZF4a…`) | unset (`None`) | unset (`None`) | exact |
| SPL master SHA-256 (`GGhha4nD…`) | `5aa02849e936b843…` | `5aa02849e936b843…` | exact |
| SPL vault balance (`JEFJqHyG…`, raw) | 1,236,000 | 1,236,000 | exact |
| SPL leaves / next checkpoint seq | 37 / 14 | 37 / 14 | exact |
| SPL global root (checkpoint 13) | `940a5245efb8266f…` | `940a5245efb8266f…` | exact |
| SPL limits PDA | unset (`None`) | unset (`None`) | exact |

## 3. Acceptance run: pre-upgrade note spends and eight-payment matrix

All devnet acceptance transactions ran with the unchanged Client R19 binaries (`cli_wallet_v2`, `relayer_v2`, `cosigner_v2`, `keeper_v2`) against the upgraded programs ([acceptance_devnet.json](devnet10/evidence/acceptance_devnet.json)). Both pre-upgrade notes deposited under V2-PIN-9 spent cleanly after the upgrade on the first attempt. Across the eight-payment matrix (SOL and bump-241 SPL, transfers and withdrawals, relayer fee 37 and self-submit fee 0), every verification and settlement executed inside one transaction well below the 1,300,000 CU ceiling.

| Pool | Operation | Path | Fee | CU (measured) | Headroom to 1,300,000 | Slot | Transaction |
|---|---|---|---:|---:|---:|---:|---|
| SOL | Pre-upgrade note spend (dep slot 539590110) | self-submit | 0 | 1,016,799 | 283,201 | 539593597 | [`5xu94Lek…`](https://explorer.solana.com/tx/5xu94LekyTMyAPZzzXYWPk63t76xfSCgegzC5dQ3n5WHkQAC71ryHaQ1QBKJudcjbfsmFNqjB6xz32TSiMNFvsAf?cluster=devnet) |
| SPL | Pre-upgrade note spend (dep slot 539590404) | self-submit | 0 | 1,030,463 | 269,537 | 539593652 | [`4kzvzJYZ…`](https://explorer.solana.com/tx/4kzvzJYZe1x2hNGtVHCAqFx9v9BZim2hXf8o2NRLhVrwWvLStPUJWNUV7sKr83UsMAyxr7L6bSXF46JSR5nu3Acg?cluster=devnet) |
| SOL | Deposit 300 (`AS2D`, limits unset) | direct | - | 240,982 | 1,059,018 | 539595627 | [`5Rh7mpdT…`](https://explorer.solana.com/tx/5Rh7mpdTEDwqAmVFquxYRLAdWtWUrKqUXDqkbHdMCEYHs6RgPpFmfPdVqG9q4iNbUR1mcnj68sD9qQskX1bjG2MY?cluster=devnet) |
| SPL | Deposit 300 (`AS2D`, cosigned, limits unset) | cosigner | - | 244,717 | 1,055,283 | 539597176 | [`5DQDTVGh…`](https://explorer.solana.com/tx/5DQDTVGhtNpKxD9h8qZyS3PhoqjJA44An6NNSsPc3VjJ77AX4n7CDnFxkLY3jF43seup5GUXUHCHSeo8aqtv8sPz?cluster=devnet) |
| SPL | Checkpoint seq 14 (`AS2C`) | keeper | - | 115,851 | 1,184,149 | 539597298 | [`2JsBSgUn…`](https://explorer.solana.com/tx/2JsBSgUnBjTRv7ixMqFvBaPUEVsf994x56AqoPZSPW3GYnptnd5SXDE6VbM9j5eVBAW9sZzV9yMWFNETg7nzr74h?cluster=devnet) |
| SOL | Transfer 100 | relayer | 37 | 1,022,362 | 277,638 | 539596267 | [`4Uw3865M…`](https://explorer.solana.com/tx/4Uw3865MRqWt1mqpsxsunthaxCpxpjGqwoVy4pK4jnhTPDVSrz9xL3n2jmtARGhdr7vLMSq3sbjKpMBUL947ofyE?cluster=devnet) |
| SOL | Transfer 80 | self-submit | 0 | 1,022,601 | 277,399 | 539596362 | [`4zpqCjdE…`](https://explorer.solana.com/tx/4zpqCjdEi7chtn9yTxd7VvNhFh2GwUuNa8AJrMUTzwufTeZL6612HYQLyTNeGJJ5ywgQpdeQ8iduaZYrxceLYqSr?cluster=devnet) |
| SOL | Withdrawal 30 | relayer | 37 | 1,024,920 | 275,080 | 539596992 | [`4sqHYGZq…`](https://explorer.solana.com/tx/4sqHYGZqNS7RsaMdkwMNNA5VHB6bLQ8LzdfU1kWKFjqgDbbSiNFS2y8zKT6zcAaMCRcC3NRTugCTEEoYVRcE8fyu?cluster=devnet) |
| SOL | Withdrawal 20 | self-submit | 0 | 1,020,736 | 279,264 | 539597109 | [`3FiWmKaC…`](https://explorer.solana.com/tx/3FiWmKaCYZ11PCvR8ocyHAga8zzFaGQRpsFCDGrdjNHkkpjYT4gQb8k739g3pmg7tzSQLtdbRJx2GCR6bdMRH5TN?cluster=devnet) |
| SPL | Transfer 100 | relayer | 37 | 1,029,319 | 270,681 | 539597389 | [`2btykuVf…`](https://explorer.solana.com/tx/2btykuVfkt12eXPyRo49XrwYxAGEcauQzYxZx74fZApVgkPRHe8S6U2bAEBhoudH6EzAf3thzKUvjXsQvtfH51LN?cluster=devnet) |
| SPL | Transfer 80 | self-submit | 0 | 1,018,418 | 281,582 | 539597473 | [`5gi4rv9H…`](https://explorer.solana.com/tx/5gi4rv9HzDrLhYob9qufVGUq7eo9TbzBb124kb6UCjHj88fHiLJ6YcPco2k5Gh1UB4ozjNB9ZConweuBPKGwWLaP?cluster=devnet) |
| SPL | Withdrawal 30 | relayer | 37 | 1,038,930 | 261,070 | 539597666 | [`5HcF3Dg5…`](https://explorer.solana.com/tx/5HcF3Dg5GRvXWq4vncU1LgiSZDNaHhtiHW7Ly8XaUMjLySkqL9sZLwL3UaP2u68Re1jteURh9HsRM3RsrhnKaiQi?cluster=devnet) |
| SPL | Withdrawal 20 | self-submit | 0 | 1,031,056 | 268,944 | 539597772 | [`5KFqiRNA…`](https://explorer.solana.com/tx/5KFqiRNAkp2w8YKiWHLRGKqMpmHyzyUDoHQaSU5FcD7gKSDQjiUMt9jiZTrtiznYsox7aQAjZqEykYSBLxrB5gwk?cluster=devnet) |

Peak verify-and-settle compute on devnet is 1,038,930 CU (measured on the bump-241 SPL fee-37 withdrawal, leaving 261,070 CU below 1,300,000, a reduction of 134,036 CU from the 1,172,966 CU CLI peak in [DEVNET9](DEVNET9.md) and below the V2-PIN-10 LiteSVM adversarial peak of 1,059,361 CU). Deposit compute dropped from 747,436 CU (SOL) and 743,917 CU (SPL) under V2-PIN-9 to 240,982 CU (SOL) and 244,717 CU (SPL) under V2-PIN-10, a reduction of 506,454 CU on SOL and 499,200 CU on SPL (below the 322,000 CU expectation noted in the deployment brief because `solmath-fields` 0.1.0 replaced the width-24 Poseidon2 permutation in `AS2D`). Checkpoint compute dropped from 264,994 CU under V2-PIN-9 to 115,270 to 115,851 CU.

| Operation (devnet, measured) | V2-PIN-9 CU | V2-PIN-10 CU | Delta (derived) |
|---|---:|---:|---:|
| SOL deposit (`AS2D`) | 747,436 | 240,982 | -506,454 |
| SPL deposit (`AS2D`, bump 241) | 743,917 | 244,717 | -499,200 |
| Checkpoint (`AS2C`) | 264,994 | 115,270 to 115,851 | -149,143 to -149,724 |
| Peak verify + settle (`ASQ2`, bump-241 SPL wd fee 37) | 1,172,966 | 1,038,930 | -134,036 |
| Browser SOL deposit (`AS2D`, live public demo) | 747,459 | 240,980 | -506,479 |
| Browser SOL withdrawal (`ASQ2`, live public demo) | 1,155,383 | 1,025,161 | -130,222 |

## 4. Live public browser wallet test (unchanged live demo)

Without modifying, rebuilding, or restarting `aspis-v2-demo.service`, `aspis-v2-gateway-devnet.service`, or `aspis-v2-keeper-devnet.service`, headless Chromium drove the live public URL `https://aspis.djbmaths.uk/demo/` (`crossOriginIsolated = true`, 8-thread SharedArrayBuffer proving, Client R19 WASM) through deposit, keeper checkpointing, private transfer, and withdrawal to an empty destination ([browser_live_devnet.json](devnet10/evidence/browser_live_devnet.json), 58.85 s, 106,284 KiB peak RSS, 0 swaps, 0 page exceptions).

| Browser stage (live `https://aspis.djbmaths.uk/demo/`, measured) | CU | Proof (s) | Wall (s) | Slot | Transaction |
|---|---:|---:|---:|---:|---|
| Deposit (`AS2D`, 0.080 SOL) | 240,980 | - | 7.088 | 539592955 | [`2Mzczemi…`](https://explorer.solana.com/tx/2MzczemiygXHvbDrbtWJweMwxMKfquuowzoCSd4P4nDrbBJ9wcHfkwaUKTFCsQT3Jkk1asYnVHpDTAn88heqQFkX?cluster=devnet) |
| Live keeper checkpoint seq 131 (`AS2C`) | 115,270 | - | - | 539592986 | [`55CHWmKV…`](https://explorer.solana.com/tx/55CHWmKVJaoyDZScnBuPxpnH4DsWYYwJkCj3uxCci9XjM7Tn9s29mLs6SxrT1FpWu5xmF1CkHKm26jLiboUh58RS?cluster=devnet) |
| Private transfer (0.030 SOL, live Kora relayer, 19 uploads) | 1,023,042 | 3.983 | 14.431 | 539593034 | [`exofG5gq…`](https://explorer.solana.com/tx/exofG5gqdeGFZmPL5tgiEHTJyd43fmq6Xn7zGSPZJXeaR5gNecM3R4tUaSQbRiGRNATWpfk3Sm9dHa8XZMgR5tw?cluster=devnet) |
| Live keeper checkpoint seq 132 (`AS2C`) | 115,270 | - | - | 539593084 | [`4ccfW4P2…`](https://explorer.solana.com/tx/4ccfW4P2vPfbLYFRnxn5hhTdThq59zfFAqQ8NyThq9Z1c8P4uNVcQr9Ugcvruneu8bJW8p2GQwSBR63nTyS13HJ1?cluster=devnet) |
| Withdrawal to empty address (0.020 SOL, live Kora relayer, 19 uploads) | 1,025,161 | 3.349 | 16.854 | 539593124 | [`2ESoG5nv…`](https://explorer.solana.com/tx/2ESoG5nvoB5eXBW1xcVQGc5SUAXDNnHTf2YMV1JLbTZaXZ8rB95bty2y7FcDGLANeuW5JJdxpAnRxiyTDdouZ9kf?cluster=devnet) |

The empty destination received exactly 20,000,000 lamports.

## 5. Negatives and retired width-8 instructions

Twelve signed negative transactions ran on devnet with `skipPreflight = true` ([acceptance_devnet.json](devnet10/evidence/acceptance_devnet.json)). Every rejection confirmed on chain with the expected error code and left the master, lanes, and vault byte-identical (`state_unchanged = true`).

| Case | Result | CU (measured) | Slot | Transaction |
|---|---|---:|---:|---|
| `retired_pool_as8i` | `InvalidInstructionData` | 1,367 | 539598724 | [`5yLVAN3J…`](https://explorer.solana.com/tx/5yLVAN3JuBwjTk78KSq8Af8jsKQd9Q17j1JFzm8MS1kPa2Bi3bGf6V8qEabsk2z1VQ4nyCe2uUth2suMMmXqydeV?cluster=devnet) |
| `retired_pool_as8c` | `InvalidInstructionData` | 1,366 | 539598737 | [`3tcgZSH4…`](https://explorer.solana.com/tx/3tcgZSH4MxxevQ8bna45ax8EJLz2cd2AaYemfJjwPrRWuTjADSLGJDxzmuzc4KjB1BnV3ijDBLqFXXNimJUFbUz7?cluster=devnet) |
| `retired_pool_as8d` | `InvalidInstructionData` | 1,367 | 539598752 | [`kik8gp3P…`](https://explorer.solana.com/tx/kik8gp3PcPVLpzdrh5pcxvWGrmLbXMtvHUtPTnoQY5ZRR9pkkqJj6BafFLkABLRtxCUCpAERgKADga4k6zq9Pna?cluster=devnet) |
| `retired_pool_asq8` | `InvalidInstructionData` | 2,199 | 539598765 | [`Jpcahh1E…`](https://explorer.solana.com/tx/Jpcahh1EKNWsMV7BmXBunugQP1sNvrMqFdy9P31vs9JNzMueuQFz27v3m2K3yHQh5ZpSevzJot8acb2qFYQCccX?cluster=devnet) |
| `retired_verifier_stage1_3_10` | `InvalidInstructionData` | 28 | 539598779 | [`a4t4awsM…`](https://explorer.solana.com/tx/a4t4awsMJxqRJBKRyrViSezVqZYXFErHh4Duh3sx3XML9fVWPD55rGQvRgpCow7WD4tK47nkLDa2fvFCqdmLkrh?cluster=devnet) |
| `retired_verifier_stage1_3_11` | `InvalidInstructionData` | 28 | 539598792 | [`4Lac2kBW…`](https://explorer.solana.com/tx/4Lac2kBWGDr488rYsxKp4q6f5TH9fy56azjXmsZ2DPYHhpP1E3wgfmUdMUDrD4NQS4zJA3BQRCFbP3qMjSAmWUvQ?cluster=devnet) |
| `retired_verifier_asq8` | `InvalidInstructionData` | 36 | 539598807 | [`33STEowC…`](https://explorer.solana.com/tx/33STEowCxRW9UHcBSQZCPTRKhvYfRAPwu9yyE6xKRukaXsVsuiQToshVAJF3a44cxHt6oVQytWnoYRZLtBspwgz8?cluster=devnet) |
| `old_pin9_as2d_list` (omits limits PDA) | `NotEnoughAccountKeys` | 224,954 | 539598822 | [`3rk9HdWx…`](https://explorer.solana.com/tx/3rk9HdWxsA39SUKvMPbaCRv8u1Sd3ehrEQrVBV6xZJjtJVscZ1QnsRVPvM9Wuqk54wtR89xQVRVsEMZHcBxXMqko?cluster=devnet) |
| `substituted_limits_pda` | `Custom(1095966787)` (`0x41532043`) | 236,686 | 539598838 | [`1vfNzD3S…`](https://explorer.solana.com/tx/1vfNzD3Supezfwq1EcGNCzPtgJcFh1jUpKLV4Hqju8q42iTitqKmM6VadkH7uiZZaYNqHSWW9dDU2YPexsu4stw?cluster=devnet) |
| `expired_asq2` | `Custom(1095966779)` (`0x4153203B`) | 12,972 | 539598852 | [`TNJGr9Cy…`](https://explorer.solana.com/tx/TNJGr9CyS8mNRvsjDL2GYA1THADp3me3gxPpzmge98da6Cq7xe18rg5Xax1XdF4CYcVPSdPFpPMo4x3c5E9Ko8H?cluster=devnet) |
| `as2l_non_authority` | `Custom(1095966788)` (`0x41532044`) | 5,141 | 539598866 | [`4S92yMY7…`](https://explorer.solana.com/tx/4S92yMY7WkP3yxoaXN7ejN8CdANXyPTccUgW5V1m4RM4VPCmFp4wi7FLrUnLcVNThnUBJM5rJkwRRHEFAWsMg7py?cluster=devnet) |
| `replay_asq2_closed_staging` | `InvalidArgument` | 15,919 | 539599285 | [`226xQvSA…`](https://explorer.solana.com/tx/226xQvSAbRdKQasqsn6cUPBVDjH6x8RbA56AHUT7cU8EkXgjzAsdSr76EBw7BNadqKZ8oPec5mwAptzLc1isCuWt?cluster=devnet) |

## 6. Deposit limits test (`AS2L`, devnet SOL pool only)

Using the upgrade authority `CVZJcAv97von8njTJSyLVQ9X33NAKQYbEXFKnAYvst9t`, I exercised the full `AS2L` lifecycle on the devnet SOL pool (`limits_pda = 37wJZF4aSniq5TDgFW3YYLTnctmhBHtaE9kKw8cv7JxU`, 64 bytes, 494,400 lamports rent) and then cleared all caps and the pause flag so devnet ended unrestricted ([acceptance_devnet.json](devnet10/evidence/acceptance_devnet.json), [final_state.json](devnet10/evidence/final_state.json)). For each active restriction, Client R19 refused the deposit locally before signing (`client_refused = true`), and a raw signed `AS2D` transaction sent with `skipPreflight = true` confirmed the on-chain rejection code with byte-identical pool state (`state_unchanged = true`). While paused, a 50-unit SOL withdrawal settled normally. After clearing the limits (`paused = false`, `max_deposit = 0`, `max_total = 0`), a 10-unit deposit confirmed normally. The SPL pool limits PDA was never created (`None`).

| Step | Setting / Action | Result | CU (measured) | Slot | Transaction |
|---|---|---|---:|---:|---|
| 1 | `AS2L` create (`max_deposit = 50,000,000`) | confirmed | 9,536 | 539598568 | [`5j7od22s…`](https://explorer.solana.com/tx/5j7od22sESk7YmiCCUqXVadfyVY9ANM6ZQXrvUeAWftQPsUKbQAWnchTnLX9KgYnYRCxuewbYrPqPgay7yS2pZst?cluster=devnet) |
| 2 | `AS2L` update (`max_deposit = 50,000,000`, `max_total = 0`, `paused = false`) | confirmed | 6,892 | 539598878 | [`5dHpXZor…`](https://explorer.solana.com/tx/5dHpXZorkdSJnqY59Qf8BjUdLFv3k7WLRWPzCFtRKa4yRJ2tbUp4ZZRxaveoKfhrDBCjJwqgAHNd3NHBN8N8kjMP?cluster=devnet) |
| 3 | `AS2D` over single cap (60 units > 50 units) | `Custom(1095966785)` (`0x41532041`), state unchanged | 238,675 | 539598903 | [`65aWkjRE…`](https://explorer.solana.com/tx/65aWkjREv2VAw2NmHkxWoo1gJ2fqwM65CnuZ4EaopmoHzwWs2mszyU2dYkNNxS884F6B5LWKXs7171s3boZyncYN?cluster=devnet) |
| 4 | `AS2L` set total cap (`max_total = 5,498,000,000`) | confirmed | 6,892 | 539598921 | [`2j3pjcvy…`](https://explorer.solana.com/tx/2j3pjcvyckrd4v6BJuhtdadK5mhiEV1o8ZrwyQZScbwcvHNMQ9AdQHBfZg3pLpk2jYUqhcs9TxZFWsf6u3D8BUhe?cluster=devnet) |
| 5 | `AS2D` over total cap | `Custom(1095966786)` (`0x41532042`), state unchanged | 238,675 | 539598944 | [`4Dy4gftM…`](https://explorer.solana.com/tx/4Dy4gftM9Gbf2tbEqW77BeQK4YQ1j7rQVGb4EnrZ2KK3tzntzUuQkdw1k24qC8bSauMRYRbeZWYFEGXnXMJ9a8SS?cluster=devnet) |
| 6 | `AS2L` set pause (`paused = true`) | confirmed | 6,894 | 539598957 | [`gojE7CqL…`](https://explorer.solana.com/tx/gojE7CqLizueZQ9Cw8WSyA5RQuxTgQpqwZCz89o8eSa1hZv9Nopjn5QAP2W2XZQQtuEUq8n8epWJjJwPgZKU293?cluster=devnet) |
| 7 | `AS2D` while paused | `Custom(1095966784)` (`0x41532040`), state unchanged | 238,673 | 539598980 | [`2mosaoEG…`](https://explorer.solana.com/tx/2mosaoEGvqpbjmBwoHSuVCjcdsEJo58X9EB62h5do2wHrUGZ79Kd5DZ9dvPk73CsDaNSM5bZ9K8RfjjhwtE1eoDs?cluster=devnet) |
| 8 | Withdrawal 50 units while paused (`ASQ2`, self-submit) | confirmed | 1,021,419 | 539599064 | [`579oqFAu…`](https://explorer.solana.com/tx/579oqFAur7jm5h3st94J3rCPu84bw2yYi9VmBn2zcJqnbMVAPuu4y3GfcBqUDzaKSdZSdeY1FH2MNmPwNFerPb3n?cluster=devnet) |
| 9 | `AS2L` clear (`paused = false`, `max_deposit = 0`, `max_total = 0`) | confirmed | 6,894 | 539599264 | [`4iXXcEuZ…`](https://explorer.solana.com/tx/4iXXcEuZWeZEqNPM39Ak6BGoWiG84JFuhoRazAneRasYyur2hi1YQXy5WQyzXHRQD322AAqtrYei8Ku8sJ9J6fRZ?cluster=devnet) |
| 10 | `AS2D` 10 units after clear | confirmed | 243,848 | 539599438 | [`4ndcQtKQ…`](https://explorer.solana.com/tx/4ndcQtKQy4b92ywFSS1kHTQXWuAfARZnvCMh9AjMkMCA7HYCjmGT8XWf1ZhGybFBRniqpLWUGRKNwYwX7jtSKuzL?cluster=devnet) |

## 7. On-chain Program Metadata

All four canonical `security` metadata accounts under `ProgM6JCCvbYkfKqJYHePx4xxSUSqJp7rh8Lyv7nk7S` already pointed to the repository `main` branch with no pin-specific version string ([DEVNET9](DEVNET9.md#7-on-chain-metadata-program-metadata-program)). Comparing [pre_upgrade_state.json](devnet10/evidence/pre_upgrade_state.json) against [post_upgrade_state.json](devnet10/evidence/post_upgrade_state.json) and [final_state.json](devnet10/evidence/final_state.json) confirmed all four metadata accounts remained byte-identical across the in-place upgrades (`Fq756GJK…` 277 B `2aa80182…` for Pool, `3E1ubWfj…` 278 B `4b0e613d…` for Verifier, `FHuyhaD6…` 279 B `ec212fef…` for Registry, `EkdWMpKR…` 277 B `f784dd2b…` for Upload), so no metadata rewrite was required.

## 8. Authority balances and provenance

All temporary acceptance keys were swept back to the devnet authority (`CVZJcAv97von8njTJSyLVQ9X33NAKQYbEXFKnAYvst9t`).

| Checkpoint (devnet, finalised, measured) | Slot | Authority lamports | SOL |
|---|---:|---:|---:|
| Pre-upgrade snapshot | 539590647 | 10,918,890,792 | 10.918891 |
| Post-upgrade snapshot (after +26,152 B Pool extend and -124,720 B Verifier shrink) | 539592135 | 11,322,804,292 | 11.322804 |
| Final snapshot (after acceptance, browser run, limits test, and sweep) | 539599661 | 10,178,875,492 | 10.178875 |

Final devnet pool balances at slot 539599661: SOL vault `5,438,329,600` lamports (`170` leaves, next checkpoint sequence `148`, `AS2L` PDA cleared with `paused = false, max_deposit = 0, max_total = 0`); SPL vault `1,352,000` raw units (`43` leaves, next checkpoint sequence `18`, `AS2L` PDA `None`).

Branch `v2-128-deploy10`, V2-PIN-10 record commit `95b20490336`, base Rust commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc`, preflight `bash docs/v2-128/pin10rc/pin_check10.sh .`. All builds and runs executed on `BUILD_HOST` in individual `systemd-run --user --scope` cgroups (`MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`, `-j 2`, release mode) with zero swaps ([devnet10_builds.tsv](devnet10/evidence/devnet10_builds.tsv), [devnet10_runs.tsv](devnet10/evidence/devnet10_runs.tsv)): ID-bound devnet verifier SBF build (`47.17 s`, `643,068 KiB` RSS), unchanged Client R19 service, CLI, and LiteSVM builds (`110.62 s` / `548,872 KiB`, `134.77 s` / `563,116 KiB`, `81.58 s` / `635,108 KiB`), LiteSVM rehearsal (`82.65 s`, `126,112 KiB`), Pool and Verifier upgrades (`22.42 s` / `33,504 KiB`, `180.59 s` / `36,160 KiB`), live public browser run (`58.85 s`, `106,284 KiB`), and devnet acceptance and limits runs (`570.87 s` / `46,412 KiB` and `95.88 s` / `45,976 KiB`, followed by a finalisation pass for `replay_asq2_closed_staging` and key sweep).
