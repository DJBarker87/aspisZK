# Aspis V2 on devnet: V2-PIN-7 deployment and acceptance run (DEVNET7)

This record covers the [V2-PIN-7](V2-PIN-7.md) programs and client R13 deployed to Solana devnet on 26–27 December 2026, the signed eight-payment helper matrix, the expiry and negative cases, the R13 CLI wallet matrix, a headless-Chromium run of the shipped R13 browser wallet in phrase mode, the on-chain program metadata written for all four programs, and the closing of the superseded V2-PIN-6 devnet deployment. The SPL pool uses a freshly generated mint whose Pool vault authority PDA has canonical bump 241, the lowest bump observed in the 65,536-mint sample of [CUBUDGET.md](CUBUDGET.md), so the stored-bump fix is exercised directly on live devnet. Every figure below comes from a file under `devnet7/evidence/` and is labelled as measured on devnet, derived by arithmetic, or taken from a LiteSVM reference.

## 1. Programs and pools

All four programs are deployed upgradeable (not finalised) at the exact ELF byte lengths of [pin21/pin21-elf.tsv](pin21/pin21-elf.tsv). The Pool, Registry, and Upload binaries match the PIN-7 manifest bit for bit. The verifier uses profile N with the Pool and Registry program IDs bound into its two 32-byte statics via `ASPIS_R1_POOL_PROGRAM_ID` and `ASPIS_R1_REGISTRY_PROGRAM_ID`; rebuilding the same `src6n` tree without those variables reproduces the canonical unbound verifier `2c304c5deb4824ae083f724b0e9a217eb351b748664312ea2b3d79ca2a1b1660` bit for bit. The deployed ID-bound ELF differs from the canonical binary in 64 bytes, all within file offsets `0xf0` to `0x12f`.

| Program | Program ID | ELF bytes | ELF SHA-256 |
|---|---|---:|---|
| Pool | `9oq7vKJJb99h8Q1mbLa65CY2pdAi4rF1PyhDZM6EjmZY` | 313,712 | `6e7e3627667acc831ab71718c669706d6221e4ab213eb3981ab302bc28ac2c1a` |
| Verifier (profile N, ID-bound) | `nGUzAoXos9Vg7z8JaRkGDq6wqSMv7eruqNW663QxECB` | 979,976 | `37e857582f08f8cc2092f51acbff1b5cf1567d7b2bf2731a210b1dba55093088` |
| Registry | `7DSdKPaWmRvboYB1ZjapREFtErRNbkbswGTCf4LFJfip` | 179,312 | `0ff3ed91a16fe3b3a30e5a3a6eec09dba9f4d10827c04fc4ec0966d97d01c328` |
| Upload | `6PYiup2nQ8CoYtRSYwzev4YX2t1n9ZY3wXEC7VYZx7Kk` | 19,512 | `cd59a36ca0425310b96e25a7908f2bdd6bb848af65ac9b324bcea10c7ac7071f` |

Upgrade authority and payer for every program: `CVZJcAv97von8njTJSyLVQ9X33NAKQYbEXFKnAYvst9t`. Registry governance: `7RSK6V1o2qzAcKjNN6bBqNGQQuKxuPMshxkEqZdtm5AH`. Domain: 32 bytes of `0x55`. Registry branch: V1 (`Initialize`, `ScheduleProfile`, `Activate`, `Freeze`).

| Pool | Mint | Master | Vault | Master format |
|---|---|---|---|---|
| SOL (asset 1, unit 1,000,000 lamports) | native | `BCUf9PjcHKc4R6MuMwxyBJNqS22WHvBMd3dyKQU5JwYm` | `4hmiTALW71CitASzfcgWUb7WDnx3jjLLBNsMpGL75PgL` | v5 (`b4=5`, `b20=5`, `b50=0`) |
| SPL (asset 77, unit 1,000 raw, bump 241) | `GumF3jfoVCo2eXHVXEw917XLkD6eLLH3hkN46bpvpi6m` | `D2E278HnjY6AYAXUC76TgThNyYNYgNWrsUDYPuhAgRpb` | `vqqW24FNRP5weqvB2qgKg1vf85JK1JjugWemdoWbdLX` | v5 (`b4=5`, `b20=5`, `b50=241`) |

The SPL mint keypair was found in 79,320 trials by [devnet7/grind_mint_bump241.py](devnet7/grind_mint_bump241.py) ([devnet7/evidence/spl_mint_241.json](devnet7/evidence/spl_mint_241.json)) so that the SPL vault authority `2kRgkSJg1YuXKno3ABy7o7KW7MAriodR16EDsdXL4WSz` has canonical bump 241. After `AS2I`, reading both 384-byte `ASM8` master accounts confirmed version 5 at offsets 4 and 20 and stored bumps 0 (SOL) and 241 (SPL) at offset 50.

Genesis hash: `EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG` (devnet, `solana-core` 4.5.0). All devnet JSON-RPC traffic passed through `browserdevnet/rpc_throttle.py` to `https://api.devnet.solana.com`, except the websocket-based metadata writes in section 7.

## 2. Eight-payment matrix (helper-driven, signed, one transaction each)

Each payment stages the 65,372-byte proof and 848-byte afterstate (66,220 bytes across 19 upload transactions) through `aspis-upload`, then verifies the proof and settles custody in one signed Transaction V1 transaction with a 1,299,999 CU limit. The LiteSVM reference column comes from the PIN-7 Registry V1 bump-241 matrix in [vaultbump/receipts/matrix-241-1.json](vaultbump/receipts/matrix-241-1.json).

| # | Case | Mode | CU (devnet) | Headroom to 1,300,000 | LiteSVM CU | Slots before expiry | Staging (s) | Settlement |
|---:|---|---|---:|---:|---:|---:|---:|---|
| 1 | SPL-transfer-fee0 | `expired_first` | 1,235,348 | 64,652 | 1,237,657 | 745 | 52.6 | [`4RjtsVLn…`](https://explorer.solana.com/tx/4RjtsVLnfg5esbT9iEwVrHPzgcNR1LbAUZVcWUa5jKPbsSDjRB54JP7oHpDdtdXGqDizV2mfsYgew133Sy2sRpo8?cluster=devnet) |
| 2 | SPL-transfer-fee37 | `normal` | 1,247,896 | 52,104 | 1,241,839 | 743 | 53.4 | [`2L9BZm1C…`](https://explorer.solana.com/tx/2L9BZm1CJpjQykL6GTPPNhRsrN32rU3HTdrS8PEScwPNc5UGe3GejCJG6xrHrmq6TxvLyxtuJUfHGKtwe8tPzjpE?cluster=devnet) |
| 3 | SPL-withdrawal-fee0 | `boundary` | 1,247,723 | 52,277 | 1,249,361 | 736 | 53.9 | [`5yhKgYjY…`](https://explorer.solana.com/tx/5yhKgYjYMzYm56cWsgSxCxpDDPoMbq4pJxAzNtC17Wphcu6PPB1YsQ7r8av3Ka38uUynCTsBTv2AfKgywycnHSrv?cluster=devnet) |
| 4 | SPL-withdrawal-fee37 | `normal` | 1,252,998 | 47,002 | 1,260,847 | 453 | 54.0 | [`2fiC4zzD…`](https://explorer.solana.com/tx/2fiC4zzDjPeK81XKwdE1Di16KFndcUGwo5LM5jbtdUpNwtDgFHR6yc7EjRCdHWjreYUdcwKTqDrdr1Lia6bcVc3X?cluster=devnet) |
| 5 | SOL-transfer-fee0 | `boundary` | 1,241,472 | 58,528 | 1,239,301 | 740 | 53.9 | [`3KskmkPa…`](https://explorer.solana.com/tx/3KskmkPa9wAfQnBxiGrdnPfg8Hsu2FXz83bRAKZdYwUBywhKHeg1CVmBRJMwWSKL513hWkg8FWi217XZT1VFuBAS?cluster=devnet) |
| 6 | SOL-transfer-fee37 | `normal` | 1,239,285 | 60,715 | 1,240,277 | 782 | 43.4 | [`aQ73oRHX…`](https://explorer.solana.com/tx/aQ73oRHXbRnT4yce8mGsZJi7FBVSFXsmpzkFjXMPbY2GWiHdmZRrDu4iXTUbMoCzVceQrfbTh8n7CsJRkgVwktb?cluster=devnet) |
| 7 | SOL-withdrawal-fee0 | `expired_first` | 1,238,054 | 61,946 | 1,243,757 | 780 | 44.0 | [`3QhLMHEb…`](https://explorer.solana.com/tx/3QhLMHEbQDwxP3Z5J1BeZPMyBzp3xpviwpVeGxkY92WJTYRCB8Qv7niQDQ9HfCSZuX3fKZGgzh7X46TkLZzT2jQ6?cluster=devnet) |
| 8 | SOL-withdrawal-fee37 | `normal` | 1,244,903 | 55,097 | 1,243,474 | 464 | 52.1 | [`2ckzboHt…`](https://explorer.solana.com/tx/2ckzboHtLTSdtHDW9cjB6SdSHjcLetPsqYqVwPFFbEkyJpuyQMr37wjFXNHUR9qR7MZjLheJYz9953R4o9zckVaN?cluster=devnet) |

Peak CU in the helper matrix is **1,252,998** (measured, on the bump-241 SPL fee-37 withdrawal, leaving 47,002 CU below 1,300,000). On V2-PIN-6, a bump-241 fee-37 SPL withdrawal reached 1,309,537 CU in LiteSVM and failed for lack of compute ([CUBUDGET.md](CUBUDGET.md)). Every settlement returned 888 bytes whose SHA-256 matched the helper expectation, moved exact vault, destination, and payout deltas, and created a 48-byte `ASNF24V1` nullifier marker.

## 3. Expiry

The Pool reads `expiry_slot` (u32 LE at statement bytes 312 to 315) and rejects with `PaymentExpired` (`0x4153203B`, decimal 1,095,966,779) once the clock slot passes it.

### Expired payments (measured)

Two payments were proved and staged with a 150-slot window and submitted after the window elapsed. Each transaction failed with `Custom(1095966779)`, consumed 14,201 to 14,497 CU without invoking the verifier CPI, and left all protected accounts byte-identical.

| Case | Expiry slot | Landing slot | Slots past expiry | CU | Transaction |
|---|---:|---:|---:|---:|---|
| SPL-transfer-fee0 | 537478811 | 537478926 | 115 | 14,201 | [`2F9LoVhq…`](https://explorer.solana.com/tx/2F9LoVhq6WCLTu29sAapMiM6qTF9PZQv4pm1jKN4EvPfzWKj3RwQ1zR79RR3Nphmu9CWbBrfXyyjA7V5i45PbDgE?cluster=devnet) |
| SOL-withdrawal-fee0 | 537482965 | 537483080 | 115 | 14,497 | [`5LnkcTCL…`](https://explorer.solana.com/tx/5LnkcTCLCnvPxVb6VCU4SzBxr7JX7Y4NWGDfjZ8TVzSVMEGWtiDmndSz5UtGDaXBkaggkG31R4zhgwVZPaAXedih?cluster=devnet) |

### Boundary-targeted attempts (measured)

Using a 280-slot boundary window so staging finished before expiry, SPL-withdrawal-fee0 and SOL-transfer-fee0 waited until the confirmed slot reached `expiry - 2` (three attempts each) before sending. Because the confirmed slot on public devnet lags the processed leader tip by roughly 6 to 9 slots, all six transactions landed 6 to 9 slots past `expiry_slot` and were rejected with `PaymentExpired` (14,201 to 15,033 CU). Both cases then settled cleanly with a fresh 1,000-slot proof (rows 3 and 5 above). Exact-slot boundary acceptance (`slot == expiry_slot`) is covered in the PIN-7 LiteSVM matrix ([vaultbump/receipts/matrix-241-1.json](vaultbump/receipts/matrix-241-1.json)).

## 4. Negative set and retired width-8 instructions

All negative transactions were signed and sent with `skipPreflight = true`; every rejection left all protected accounts (master, checkpoint, lane, page 0, marker, vault, destination, wrong destination, payout) byte-identical.

| Kind | Scope | Result | CU (measured) |
|---|---|---|---:|
| `replay` | settled payment re-sent (8 cases) | `{"Custom": 1095966758}` | 19,121 to 32,602 |
| `wrong_destination` | wrong withdrawal destination (fee-37 withdrawals, 2 pools) | `{"Custom": 1095966770}` | 20,528 to 22,012 |
| `tampered_expiry` | request expiry incremented by 1; verifier CPI rejects (2 pools) | `InvalidInstructionData` | 460,744 to 468,788 |
| `altered_proof` | one staged proof byte flipped, restored afterwards (2 pools) | `InvalidInstructionData` | 1,169,525 to 1,171,428 |

All 14 retired width-8 instructions (7 per pool) were rejected with `InvalidInstructionData` and unchanged state:

| Instruction | Target | Result | CU (measured) |
|---|---|---|---:|
| `retired_pool_ASQ8` | Pool (both pools) | `InvalidInstructionData` | 3,735 to 4,271 |
| `retired_pool_AS8I` | Pool (both pools) | `InvalidInstructionData` | 2,634 to 2,991 |
| `retired_pool_AS8C` | Pool (both pools) | `InvalidInstructionData` | 2,650 to 2,650 |
| `retired_pool_AS8D` | Pool (both pools) | `InvalidInstructionData` | 1,574 to 1,932 |
| `retired_verifier_stage1_3_10` | Verifier (both pools) | `InvalidInstructionData` | 538 to 538 |
| `retired_verifier_stage1_3_11` | Verifier (both pools) | `InvalidInstructionData` | 538 to 538 |
| `retired_verifier_ASQ8` | Verifier (both pools) | `InvalidInstructionData` | 546 to 546 |

## 5. CLI wallet matrix (client R13 `cli_wallet_v2`, passphrase mode)

Driven by [devnet7/cli_devnet7.py](devnet7/cli_devnet7.py) with `relayer_v2` (Registry V1 address overlay [devnet7/relayer_registry_v1.py](devnet7/relayer_registry_v1.py)), `cosigner_v2`, and `keeper_v2`, using the shipped client R13 default expiry window of 900 slots. On each pool, wallet A deposited 300 units, sent wallet B two private transfers (100 units at fee 37, then 80 units at fee 0), and wallet B withdrew twice (30 units at fee 37, then 20 units at fee 0). Wallet A ended with 83 units and wallet B with 93 units on both pools; withdrawal destinations received exact amounts (SOL 30,000,000 and 20,000,000 lamports; SPL 30,000 and 20,000 raw units), and the relayer payout received the fee-37 fees.

Deposits: SOL **741,428 CU** ([`5cpzANip…`](https://explorer.solana.com/tx/5cpzANipiQW3ddCQe3vpyMn8q3TfXVymhEpA2RiHh7qLtiWJL9Tj8w8nsKHTETbfX1p9Axn8fLQNKsHjpCi3BBmJ?cluster=devnet)), bump-241 SPL **751,463 CU** ([`2EAaqMDU…`](https://explorer.solana.com/tx/2EAaqMDU5bYv9eYQmKMhD6qTAAKevtqJ7ZWksY3rMACbceLdhMZo5FfsM6nwBv6B82eSt4ydmcTUoDStho8RcsF3?cluster=devnet)).

| Pool | Payment | Fee | CU (devnet) | Headroom | Proof (s) | Wall (s) | Slots used | Slots left | Settlement |
|---|---|---:|---:|---:|---:|---:|---:|---:|---|
| SOL | transfer | 37 | 1,239,530 | 60,470 | 5.86 | 103.2 | 385 | 515 | [`298KjRJC…`](https://explorer.solana.com/tx/298KjRJCQsWkJnKmpXKW8UTDMn3JNCX3tiWK849BTR95w7DNbSTw58WV9vb6zcogEFotBHW6NeVFUL2ZJ4XC3QbU?cluster=devnet) |
| SOL | transfer | 0 | 1,237,297 | 62,703 | 5.81 | 112.2 | 383 | 517 | [`ZM2MoYmi…`](https://explorer.solana.com/tx/ZM2MoYmimw9hpmVuQrLjPBJUrkV8SM4Gjmadpsec4hCr8vvpx2uK2LxZP1C72xEGggdUVU4xDocWNSXqUeDhRpb?cluster=devnet) |
| SOL | withdrawal | 37 | 1,243,811 | 56,189 | 5.87 | 102.2 | 337 | 563 | [`2pfWYfQ8…`](https://explorer.solana.com/tx/2pfWYfQ8rLtH89kKDuekVKAMacVCJX389NjyMjna9W6jcysuxWmxrEuVQpA8ZJb73R31eo8s1yj4YfncfbD3nEmM?cluster=devnet) |
| SOL | withdrawal | 0 | 1,242,073 | 57,927 | 5.87 | 91.8 | 336 | 564 | [`SbTnHbGF…`](https://explorer.solana.com/tx/SbTnHbGFWB3BKMWyHR475R8H79R7HSFfTu1PeBdA7DocruDcCuNYLgnHX4KuSK1k8ooJ5ERgkjYpVkHvzb3vL9j?cluster=devnet) |
| SPL | transfer | 37 | 1,250,251 | 49,749 | 5.87 | 91.0 | 332 | 568 | [`3sSSEBpj…`](https://explorer.solana.com/tx/3sSSEBpjT23Lq1bHaxfccKjkXLERqERBFU4kcntKqK7AtzwpdXpJLuj5rAfWdW1uPsa44X8TfboKSj8FNyTsT11W?cluster=devnet) |
| SPL | transfer | 0 | 1,238,336 | 61,664 | 5.87 | 112.7 | 388 | 512 | [`3K8VGS9B…`](https://explorer.solana.com/tx/3K8VGS9Btij277YDhFqsCRdWCAAudQTaHm1hEnY53HZBEvNbfaCr6hpSy4eEwFYrrtahfBVWgiFUPS9PFs6idukg?cluster=devnet) |
| SPL | withdrawal | 37 | 1,254,983 | 45,017 | 5.84 | 113.2 | 386 | 514 | [`4jThhDUe…`](https://explorer.solana.com/tx/4jThhDUe8QCGsnfjXufqP5uB47QEeABo3xeZwb7pUSn2Ff56LWmHYPiPvrDjAYQsDzYp8HJV5uXCdtW2uzuAByn?cluster=devnet) |
| SPL | withdrawal | 0 | 1,242,404 | 57,596 | 5.87 | 114.9 | 395 | 505 | [`3MiVwtPB…`](https://explorer.solana.com/tx/3MiVwtPBwv9ADXvHexaGLBR9WUsy4uubA352qGbLVU52KE5h9odTAsFzf9ndsND5XDfnDze9wzW1SVncZoGpKLMo?cluster=devnet) |

Peak CLI CU is **1,254,983** (measured, on the bump-241 SPL fee-37 withdrawal). Every payment landed with 505 to 568 slots remaining under the shipped 900-slot window, and all CLI outputs passed passphrase and RPC-URL leak checks.

## 6. Browser wallet run (client R13, headless Chromium, phrase mode)

Headless Chromium (`chrome-headless-shell`) drove the unmodified shipped client R13 `v2-browser-wallet/web` assets (including `DEFAULT_EXPIRY_WINDOW_SLOTS = 900` in `expiry.js`, and pinned `v2_browser_wallet_bg.wasm` matching `WASM_INTEGRITY`) against the PIN-7 `demo_server_v2.py` and `relayer_v2` on the same devnet pools, in phrase mode with 8-thread SharedArrayBuffer proving and `largest` coin selection. Unlike DEVNET6, where the old 150-slot default expired during staging, every browser payment settled on the first attempt with 523 to 581 slots remaining.

| Phase | Operation | Fee | Amount | CU (devnet) | Slots left | Proof (s) | Step (s) | Settlement |
|---|---|---:|---:|---:|---:|---:|---:|---|
| `sol37` | `shield_sol` | - | 0.3 | 741,419 | - | - | 4.9 | [`5VCznjQY…`](https://explorer.solana.com/tx/5VCznjQYnZk9WUvtyBihzkaoVfC32w7bkky1iDFfcVvJSiGwB2XK8eVtWLQz4etJZrDPoJRK93BxSVScJFcGJhXi?cluster=devnet) |
| `sol37` | `transfer_sol_fee37` | 37 | 0.1 | 1,239,454 | 577 | 3.28 | 82.7 | [`3J7ikxpL…`](https://explorer.solana.com/tx/3J7ikxpLrv48QHMiY5iJxnjxk7GJguCBxXiNVttu2sXvtohc4RER5UccffpGZ5XoDRKroV9cJETfzaHX8jxiJtFP?cluster=devnet) |
| `sol37` | `withdraw_sol_fee37` | 37 | 0.05 | 1,244,005 | 581 | 2.85 | 81.6 | [`5SPQkr55…`](https://explorer.solana.com/tx/5SPQkr55kA4MzjeGkQ7PNpcqrkyFobnDj7JAhWDgieNxWuj8WtfnGBk7JiPRCWGcvHiy2DHBKUDeVmC9o1rggTdJ?cluster=devnet) |
| `sol0` | `shield_sol_2` | - | 0.1 | 739,891 | - | - | 4.9 | [`LDGskQxg…`](https://explorer.solana.com/tx/LDGskQxgaa23vePksS3HfQqGzaSBvjTghjpiBaqghNQHCDdGDwSKvszpJC8NFtFtVXVS6bg4HiWT82v7dJdarKE?cluster=devnet) |
| `sol0` | `transfer_sol_fee0` | 0 | 0.02 | 1,242,164 | 576 | 3.21 | 92.4 | [`42Eq4YQ6…`](https://explorer.solana.com/tx/42Eq4YQ6vJJTwD1wEDZgF1KbyUa2g4oE9jCh1zrWPSY1NNqUfjFf46UCE7m5JPLMfo2jCiVGtQg57fr88kyFT1uQ?cluster=devnet) |
| `sol0` | `withdraw_sol_fee0` | 0 | 0.03 | 1,241,624 | 533 | 2.92 | 94.5 | [`63YBwo9s…`](https://explorer.solana.com/tx/63YBwo9sqeSFiwUvS2tiHcXhdfvcXQZUwmAidr5odfdPsxyGxqTB1JMGHkobtJgpkZdKNwpmVKmufnjuAgm9sJoc?cluster=devnet) |
| `spl37` | `shield_spl` | - | 1 | 754,419 | - | - | 5.3 | [`3cxU9w7P…`](https://explorer.solana.com/tx/3cxU9w7PJmSNuSt1WDSpX4XHFmMPuRgSttN3PC88dL4CYrxNWmjTBGni3vngtsXiSS9P4snP7Ftiy5oe6Qsks66z?cluster=devnet) |
| `spl37` | `transfer_spl_fee37` | 37 | 0.3 | 1,250,157 | 579 | 3.19 | 81.9 | [`2yJgeT2v…`](https://explorer.solana.com/tx/2yJgeT2vzGUujyZ892VYsGt9tqJPTceM4WNVKgMKRMyyMmNLc5zzecJCTeJUzNMgYyY8Y2zoBhhComJS1yMMKKkt?cluster=devnet) |
| `spl37` | `withdraw_spl_fee37` | 37 | 0.2 | 1,253,963 | 531 | 2.88 | 93.7 | [`3ip1Tmog…`](https://explorer.solana.com/tx/3ip1Tmog3sF3QpBLEbA2oCXLLQPUWwnDNgogK3FVLhAffDqiQh6NkVUvm5bYFh1Q6AjwMDVStZKHx64cNcLVoEhL?cluster=devnet) |
| `spl0` | `withdraw_spl_fee0` | 0 | 0.1 | 1,251,586 | 523 | 3.17 | 105.4 | [`JqLQLxut…`](https://explorer.solana.com/tx/JqLQLxutVs3WLZ23RQwGHpLtuRQDRM68W6cfPnfAQvxjSKw6KqrNdT2rSvoZQNePA5SvYAGEBGjCFePRdAr9444?cluster=devnet) |
| `drain_sol` | `drain_sol_fee0` | 0 | 0.076 | 1,237,793 | 529 | 3.28 | 93.9 | [`4Kkm3QRb…`](https://explorer.solana.com/tx/4Kkm3QRb2D3Novs2dj3n8UagCb5cM7LLM3QihJ96oHyT4T11m8qXZDGk3rt1wqaMb5SthVQv28phwbqmWpdpw4ea?cluster=devnet) |
| `drain_sol` | `drain_sol_fee0` | 0 | 0.050 | 1,240,390 | 577 | 2.84 | 92.3 | [`67YyJhXX…`](https://explorer.solana.com/tx/67YyJhXX76PTZvybibiqj6UmsKWK48eFsoXUyeHGxoCGfmU4Cfiud4wyA2mWE9DSAq95c1uHB9GAZq9rJHYUZNea?cluster=devnet) |
| `drain_spl` | `drain_spl_fee0` | 0 | 0.326 | 1,246,763 | 535 | 3.22 | 92.8 | [`dMUFErEi…`](https://explorer.solana.com/tx/dMUFErEiPGCyQf2VPXYnkE3eLcCnRGaWPvoHLmhvdoGbjdphnsdnquHuBMhsKcvtjnWpBRaHvPBKALWovuf9YB5?cluster=devnet) |

Peak browser CU is **1,253,963** (measured, on the bump-241 SPL fee-37 withdrawal). After `sol0`, a fresh Chromium profile restored the SOL wallet from the 24-word phrase in 92.2 s and matched both accounts exactly: account 0 held `[76, 50]` and account 1 held `[100, 20]` (`main_match = true`, `wallet2_match = true`, `dupnf_warning_hidden = true`, independently verified by [devnet7/evidence/browser/rescan_expected.json](devnet7/evidence/browser/rescan_expected.json)). Both `drain_sol` (0.076 and 0.050 SOL) and `drain_spl` (0.326 SPL) emptied account 0 completely, and a fresh-profile `scan_spl` (107.22 s connect and sync, 4.01 s wallet-2 scan) confirmed account 0 empty and account 1 holding `[300]` (`You received 0.300 SPL`).

## 7. On-chain metadata (Program Metadata program)

Each of the four deployed programs received a canonical `security` metadata account at `ProgM6JCCvbYkfKqJYHePx4xxSUSqJp7rh8Lyv7nk7S`, written with the upgrade authority via `@solana-program/program-metadata` 0.11.2 (`name`, `project_url`, `source_code` pointing at the main branch, `contacts` with the owner email on-chain only and repository link, `policy`, and `preferred_languages` `en`). The JSON files stay outside this repository. Every metadata account was fetched back and matched the written JSON ([devnet7/evidence/metadata_accounts.json](devnet7/evidence/metadata_accounts.json)), and re-dumping all four program ELFs confirmed zero byte changes.

| Program | Program ID | Metadata account | Size (bytes) | Rent (lamports) |
|---|---|---|---:|---:|
| Aspis V2 Verifier | `nGUzAoXos9Vg7z8JaRkGDq6wqSMv7eruqNW663QxECB` | `5pA4QVCtfQSDPePXaoGVfYeXmRpMNG3iHjjMmPW8mdWb` | 278 | 1,045,450 |
| Aspis V2 Pool | `9oq7vKJJb99h8Q1mbLa65CY2pdAi4rF1PyhDZM6EjmZY` | `BBchaeALZH46A1hwPpQsZu6q291noi84nxFuL3gxA9mf` | 277 | 1,042,875 |
| Aspis V2 Registry | `7DSdKPaWmRvboYB1ZjapREFtErRNbkbswGTCf4LFJfip` | `FHuyhaD6JJdoxHsFb1tmzNTe5vnzDHonjFbdTnvdTYwK` | 279 | 1,048,025 |
| Aspis V2 Upload | `6PYiup2nQ8CoYtRSYwzev4YX2t1n9ZY3wXEC7VYZx7Kk` | `EkdWMpKR2J6CVB2qZ5SGXTJpJpxDnfjWuCd4GV4FwkYd` | 277 | 1,042,875 |

## 8. V2-PIN-6 devnet deployment closed

After copying the DEVNET6 rent ledger and preserving all key files, `ops/recover.py --allow-devnet --close-programs` closed all four superseded upgradeable V2-PIN-6 devnet programs and returned **3,843,373,500 lamports (3.843374 SOL)** to the devnet payer (3,843,393,500 lamports of ProgramData rent less 20,000 lamports in transaction fees). The four 36-byte program shells (1,689,200 lamports) remain on chain under Loader V3 rules.

| Program | Closed PIN-6 ID | ProgramData returned (lamports) |
|---|---|---:|
| Verifier | `8xXgAmwNjJm6oqWvzGf9mD9tNRko7yXuvvyxsQ2NnLSV` | 2,523,878,675 |
| Pool | `G21L5ochZzvYjKVsKzfZtEjNFeRsvAp96btu7MqNS3Rt` | 806,642,075 |
| Upload | `BHqdDLPZoMv9MN31MqfWEZ3P3gCJGzSrHyaN72u4fB5q` | 50,683,875 |
| Registry | `E8nfoB5sfQFtsMBFJm4hvLjsyWZJDez4XB8Urn1NHL1z` | 462,168,875 |

## 9. SOL spent and recovered

All balances are finalized lamports measured on devnet or derived by subtraction.

| Item | Lamports | SOL |
|---|---:|---:|
| Payer before PIN-7 (measured) | 12,490,545,097 | 12.490545 |
| Payer after final sweep, metadata, and PIN-6 close (measured) | 11,766,505,047 | 11.766505 |
| Returned by closing V2-PIN-6 programs (measured, section 8) | 3,843,373,500 | 3.843374 |
| Net cost of PIN-7 deployment and all runs (derived) | 4,567,413,550 | 4.567414 |
| of which locked in the four upgradeable PIN-7 programs (measured) | 3,846,689,500 | 3.846690 |
| of which four on-chain metadata accounts (measured) | 4,179,225 | 0.004179 |
| of which pool PDAs, registry accounts, checkpoints, mint (matrix run, measured) | 274,904,425 | 0.274904 |
| of which SOL vault principal left in pool (`406,329,600` minus `329,600` rent, measured) | 406,000,000 | 0.406000 |
| residual: transaction fees, CLI and browser markers and checkpoints (derived) | 35,640,400 | 0.035640 |

All CLI and browser throwaway keys were swept back to the devnet payer and all temporary SPL token accounts were burned and closed. Post-run program-account queries confirmed zero open staging accounts on Upload and Verifier and the four expected accounts (registry and entry per pool) on Registry.

## 10. Reproduction and provenance

Branch `v2-128-deploy7`, base Rust commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc`. Scripts under `proofs/v2/devnet7/`: `grind_mint_bump241.py`, `run_devnet7.py`, `v2_devnet7_helper.rs`, `relayer_registry_v1.py`, `cli_devnet7.py`, `cli_expiry_measure.py`, `devnet_prepare7.py`, `devnet_browser_run7.py`, `devnet_sweep7.py`, `rescan_expected.py`, `make_ids.py`. All build and runtime commands ran on `BUILD_HOST` in capped systemd scopes with `MemorySwapMax=0` (`MemoryHigh=6G/MemoryMax=8G` for Rust, SBF, helper, and CLI; `8G/10G` for headless Chromium; `-j 2`). Build target directories and temporary browser profiles on `BUILD_HOST` were deleted after completion; keys, ELFs, binaries, ledgers, and evidence remain.
