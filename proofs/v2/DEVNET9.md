# Aspis V2 on devnet: V2-PIN-9 deployment and acceptance run (DEVNET9)

This record covers the [V2-PIN-9](V2-PIN-9.md) programs and client R16 deployed to Solana devnet on 30 December 2026. I deployed a fresh upgradeable V2-PIN-9 verifier and a fresh upgradeable Pool program while reusing the verified on-chain Registry and Upload programs from [DEVNET7](DEVNET7.md) and [DEVNET8](DEVNET8.md), because the Registry and Upload binaries are unchanged and neither shares mutable state across distinct Pool program IDs. The SPL pool uses a freshly ground mint whose Pool vault authority PDA has canonical bump 241, exercising the stored-bump path on live devnet under the V2-PIN-9 single-instruction remainder reduction (`mod64` on sBPF v3). Every figure below comes from a file under `devnet9/evidence/` and is labelled as measured on devnet, derived by arithmetic, or taken from a LiteSVM reference.

## 1. Programs and pools

Before deployment, `bash docs/v2-128/pin_check9.sh .` passed all seven integrity checks against the pinned V2-PIN-9 overlays and committed receipts. The Pool, Registry, and Upload binaries match the PIN-9 manifest ([pin9-elf.tsv](pin9/receipts/pin9-elf.tsv)) bit for bit, and all four programs are upgradeable (not finalised) at their exact ELF byte lengths. Rebuilding `src9n` under profile N (`fat`, `codegen-units = 1`, `opt-level = 2`) without environment overrides reproduced the canonical unbound PIN-9 verifier `6c2b434b02113628b7ffd8d248ab88d3a7f59c4494db09327fc4aeb37256e447` (857,224 bytes, zero frame diagnostics) bit for bit. Binding `ASPIS_R1_POOL_PROGRAM_ID` to the fresh Pool program ID and `ASPIS_R1_REGISTRY_PROGRAM_ID` to the reused Registry program ID produced the deployed ID-bound verifier ELF (`428ed315aab0ab94…`), which differs from the canonical binary in 64 bytes within file offsets `0xf0` to `0x12f`.

| Program | Status | Program ID | ELF bytes | ELF SHA-256 |
|---|---|---|---:|---|
| Pool | Fresh | [`HCPGQStVDi2gTAJmohZGhWgUfUhzxqC3uzppuK7q8ZQ4`](https://explorer.solana.com/address/HCPGQStVDi2gTAJmohZGhWgUfUhzxqC3uzppuK7q8ZQ4?cluster=devnet) | 313,712 | `6e7e3627667acc831ab71718c669706d6221e4ab213eb3981ab302bc28ac2c1a` |
| Verifier (profile N, ID-bound) | Fresh | [`Co3qeU1zWaLvAZoqgLuYRv8gnKtu5cFBhWFWWAtSuKS4`](https://explorer.solana.com/address/Co3qeU1zWaLvAZoqgLuYRv8gnKtu5cFBhWFWWAtSuKS4?cluster=devnet) | 857,224 | `428ed315aab0ab9444b3001e8627a135dd7bc99a0decda3e1e31cc1dbe0f44aa` |
| Registry | Reused from DEVNET7/DEVNET8 | [`7DSdKPaWmRvboYB1ZjapREFtErRNbkbswGTCf4LFJfip`](https://explorer.solana.com/address/7DSdKPaWmRvboYB1ZjapREFtErRNbkbswGTCf4LFJfip?cluster=devnet) | 179,312 | `0ff3ed91a16fe3b3a30e5a3a6eec09dba9f4d10827c04fc4ec0966d97d01c328` |
| Upload | Reused from DEVNET7/DEVNET8 | [`6PYiup2nQ8CoYtRSYwzev4YX2t1n9ZY3wXEC7VYZx7Kk`](https://explorer.solana.com/address/6PYiup2nQ8CoYtRSYwzev4YX2t1n9ZY3wXEC7VYZx7Kk?cluster=devnet) | 19,512 | `cd59a36ca0425310b96e25a7908f2bdd6bb848af65ac9b324bcea10c7ac7071f` |

Although the Pool ELF is byte-identical to V2-PIN-8, a fresh Pool program ID is required for the native SOL pool because `aspis-pool` derives the native SOL master PDA from the fixed native mint alone, and the V2-PIN-8 Pool already owns an initialised native SOL master account whose Registry V1 PDA is frozen to the V2-PIN-8 verifier and `v8` profile and release bindings. Deploying a fresh Verifier is required because V2-PIN-9 replaces `red_u64` and `red1` with `mod64`, updates the adapter bindings to `v9`, and binds the verifier binary to the fresh Pool program ID. Reusing Registry and Upload works because Registry V1 PDAs are keyed by each Pool master address and Upload staging accounts are keyed by payer and seed.

Upgrade authority and payer for all four programs: `CVZJcAv97von8njTJSyLVQ9X33NAKQYbEXFKnAYvst9t`. Registry governance: `DL8e2D4ZUYopRLwi6YLMvVskWpSXUdCZp9P8A6QicXZm`. Deployment domain: `8200b5a37070e66283f8e05197534257ec9abe2c80b761bb1b6167e681ed9d64` (`SHA-256("aspis:v2-pin8:nksplit:deployment-domain:v8")`). Registry branch: V1 (`Initialize`, `ScheduleProfile`, `Activate`, `Freeze`).

| Pool | Mint | Master | Vault | Master format |
|---|---|---|---|---|
| SOL (asset 1, unit 1,000,000 lamports) | native | `9CFPBaMvnLsZwaThsAH44PMZ39RCJqGmTSF5jXvqpxJG` | `FbjH5JQoAgigmAUyA1ZKzUhDQka8vbEX3cWxoHSH8qeP` | v5 (`b4=5`, `b20=5`, `b50=0`) |
| SPL (asset 77, unit 1,000 raw, bump 241) | `DzYFfZdZeNRgMWY2HZkQKbK7P9HCPGZLXHhv5cWiSSpS` | `GGhha4nDjUAy8bWNFQuG2WDM1ckWCEzL8engE2ASYSLW` | `JEFJqHyGMQjBBuTzjrrURCDWBMQjtWmGivMwFypbsCZL` | v5 (`b4=5`, `b20=5`, `b50=241`) |

The SPL mint keypair was found in 30,008 trials (1.376 s) by `grind_mint_bump241.py` ([devnet9/evidence/spl_mint_241.json](devnet9/evidence/spl_mint_241.json)) so that the SPL vault authority `9E3FVrvXWWDhYpRmyK3EbbH4cHs4qZCzeS3gpVegTW8C` has canonical bump 241. After `AS2I` (124,588 CU for SOL, [`25yE3b5p…`](https://explorer.solana.com/tx/25yE3b5pw9b6hPpChypqLaWDTJXKNbN986isL4j25UvBNegdvDLvffWM3byu2YwQhYYqXxQm7NzybbxezPBVYqo8?cluster=devnet); 111,286 CU for SPL, [`22VSfEKd…`](https://explorer.solana.com/tx/22VSfEKdtPDwjRLYXwhxjkLeWLbLtf6W2ZuPaDN1Y1hZggbcD14KhnpjfehR62wefB4qp2LLXcUoGQ3LXHfvSJjc?cluster=devnet)), reading both 384-byte `ASM8` master accounts confirmed version 5 at offsets 4 and 20 and stored bumps 0 (SOL) and 241 (SPL) at offset 50. Both pools passed `ops/authorities.py --registry-v1 --allow-upgradeable` snapshot and verification checks.

Genesis hash: `EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG` (devnet, `solana-core` 4.5.2). All devnet JSON-RPC traffic passed through [devnet8/rpc_throttle8.py](devnet8/rpc_throttle8.py) to the private devnet RPC endpoint with zero retries and zero HTTP 429 responses (`5,504` requests in the helper run and `3,724` requests in the CLI and browser runs), except the websocket-based metadata writes in section 7.

## 2. Eight-payment matrix (helper-driven, signed, one transaction each)

Each payment stages the 65,372-byte split-key proof and 848-byte afterstate (66,220 bytes across 19 upload transactions) through `aspis-upload`, then verifies the proof and settles custody in one signed Transaction V1 transaction under a 1,299,999 CU limit.

| # | Case | Mode | CU (devnet) | Headroom to 1,300,000 | Slots before expiry | Staging (s) | Settlement |
|---:|---|---|---:|---:|---:|---:|---|
| 1 | SPL-transfer-fee0 | `expired_first` | 1,148,934 | 151,066 | 898 | 13.6 | [`39LZysff…`](https://explorer.solana.com/tx/39LZysffisyN8a34GLdG4mcKio8nwnKfmPmwk2TYqYZ4JqfGM1614Ew7FxXfSqu9Jxkz4mW7Zb39vnr9H9WtV7aD?cluster=devnet) |
| 2 | SPL-transfer-fee37 | `normal` | 1,167,414 | 132,586 | 897 | 13.7 | [`3RdrdRyo…`](https://explorer.solana.com/tx/3RdrdRyooaTx2RqArmoMZkBi97f9qU7gQaM4rjCX9VZ6Xzb9RqgGdiytQaBwQUMJzMwkveTwkGYEXC3rJcP1i5zm?cluster=devnet) |
| 3 | SPL-withdrawal-fee0 | `boundary` | 1,161,658 | 138,342 | 897 | 13.6 | [`Re2UHXkm…`](https://explorer.solana.com/tx/Re2UHXkmsvmsKHosZ5mwPmn37g8QHWhB6vchMqtiWPQN4HE54PKL2NM3B6hRr6o2zJbawNr1reWzMvrcobT2p7B?cluster=devnet) |
| 4 | SPL-withdrawal-fee37 | `normal` | 1,171,875 | 128,125 | 351 | 13.7 | [`WuJzK5KZ…`](https://explorer.solana.com/tx/WuJzK5KZUMoWD1FykCGutjQxT7DLmtM2F4zKtNS5GoPaz4JoaJeDJesh7p1aiJsZYdYWq9Q8pcoWvKYggEMXpmX?cluster=devnet) |
| 5 | SOL-transfer-fee0 | `boundary` | 1,148,137 | 151,863 | 889 | 15.6 | [`25QsBGJ3…`](https://explorer.solana.com/tx/25QsBGJ3nHY1BaZRf7JS5kCbGBbSvsQ47ea1jVSMhh1Zb4nqxWieJhfQEvsxBC2M1BLgSK27ada1D4FRRLSguZWB?cluster=devnet) |
| 6 | SOL-transfer-fee37 | `normal` | 1,156,386 | 143,614 | 895 | 13.6 | [`2M41XZpL…`](https://explorer.solana.com/tx/2M41XZpL8EoRRSLs4F3FKhQAiEH1fT7MhtLF5eBs3uYeBZPacgCVH2TU2iiPFKsi32yJQaFSLawpYLc24agrVaXG?cluster=devnet) |
| 7 | SOL-withdrawal-fee0 | `expired_first` | 1,154,708 | 145,292 | 896 | 13.6 | [`48g1CE8B…`](https://explorer.solana.com/tx/48g1CE8B8dgFgYR7dXsomCV8eMbn7CGQFVFk93WRnMGc8KTebGqu7mDbE2pHnRjwjwtgNYdzG3hfVZbrTbVup1VH?cluster=devnet) |
| 8 | SOL-withdrawal-fee37 | `normal` | 1,157,539 | 142,461 | 367 | 13.8 | [`4Wt1BEoG…`](https://explorer.solana.com/tx/4Wt1BEoGEEivMgY1L115aEquq1drB2TdgMUnmj3PCJZSeiQuY4TR4eFLd8R12bqEpn9WgESniuVxmMkt2p8aHfa2?cluster=devnet) |

Peak compute in the helper matrix is 1,171,875 CU (measured on the bump-241 SPL fee-37 withdrawal, leaving 128,125 CU below 1,300,000, a reduction of 82,781 CU from the 1,254,656 CU peak on [DEVNET8](DEVNET8.md) and well below the V2-PIN-9 LiteSVM adversarial peak of 1,194,118 CU in [V2-PIN-9.md](V2-PIN-9.md)). Every settlement returned 888 bytes whose SHA-256 matched the helper expectation, moved exact vault, destination, and fee payout deltas, and created a 48-byte `ASNF24V1` nullifier marker.

## 3. Expiry

The Pool reads `expiry_slot` (u32 LE at statement bytes 312 to 315) and rejects with `PaymentExpired` (`0x4153203B`, decimal 1,095,966,779) once the clock slot passes it, before invoking the verifier CPI.

### Expired payments (measured)

Two payments were proved and staged with a 150-slot window and submitted after the window elapsed. Each transaction failed with `Custom(1095966779)`, consumed 14,104 to 14,497 CU without invoking the verifier CPI, and left all protected accounts byte-identical.

| Case | Expiry slot | Landing slot | Slots past expiry | CU | Transaction |
|---|---:|---:|---:|---:|---|
| SPL-transfer-fee0 | 538831259 | 538831284 | 25 | 14,104 | [`5ju7Jbs6…`](https://explorer.solana.com/tx/5ju7Jbs6fs5NPcw3eUy8hwWxgS29FGuiqJU4f9VJLVQC3BJhuDZjG49tcHEshcL3iyNXxhouwUxwbaNGBZFpzn5p?cluster=devnet) |
| SOL-withdrawal-fee0 | 538834807 | 538834832 | 25 | 14,497 | [`5dsM7APg…`](https://explorer.solana.com/tx/5dsM7APgxGmwVNY1eD9asZFQ7Lsmf4TLxP9LH13V5wgBq1daE2CfYPoN3Fcpch9TudvAULLuXxX7DUosu2q2UwXT?cluster=devnet) |

### Boundary-targeted attempts (measured)

Using a 280-slot boundary window so staging finished before expiry, SPL-withdrawal-fee0 and SOL-transfer-fee0 waited until the confirmed slot reached `expiry - 2` (three attempts each) before sending. Because the confirmed slot lags the leader tip by roughly 11 to 13 slots, all six transactions landed 11 to 13 slots past `expiry_slot` and were rejected with `PaymentExpired` (14,201 to 14,936 CU). Both cases then settled cleanly with a fresh 1,000-slot proof (rows 3 and 5 in section 2).

## 4. Negative set, retired instructions, and V2-PIN-9 split-key negatives

Every negative transaction was signed and sent with `skipPreflight = true`, and every rejection left all protected accounts (master, checkpoint, lane, root page 0, marker, vault, destination, wrong destination, payout) byte-identical.

### Negative set and retired width-8 instructions (measured)

| Kind | Scope | Result | CU (measured) |
|---|---|---|---:|
| `replay` | settled payment re-sent (8 cases) | `{"Custom": 1095966758}` | 19,121 to 32,505 |
| `wrong_destination` | wrong withdrawal destination (fee-37 withdrawals, 2 pools) | `{"Custom": 1095966770}` | 20,528 to 22,011 |
| `tampered_expiry` | request expiry incremented by 1; verifier CPI rejects (2 pools) | `InvalidInstructionData` | 416,142 to 423,929 |
| `altered_proof` | one staged proof byte flipped, restored afterwards (2 pools) | `InvalidInstructionData` | 1,082,615 to 1,089,807 |

All 14 retired width-8 instructions (7 per pool) were rejected with `InvalidInstructionData` and unchanged state: `retired_pool_ASQ8` (3,735 to 4,271 CU), `retired_pool_AS8I` (2,634 to 2,991 CU), `retired_pool_AS8C` (2,650 CU), `retired_pool_AS8D` (1,574 to 1,932 CU), `retired_verifier_stage1_3_10` (538 CU), `retired_verifier_stage1_3_11` (538 CU), and `retired_verifier_ASQ8` (546 CU).

### V2-PIN-9 split-key negatives on devnet (measured)

To test split-key enforcement directly against the live on-chain V2-PIN-9 verifier, `v2_devnet9_helper` constructed thirteen forged 65,372-byte proofs and submitted each as a signed `ASQ2` transaction. Two viewing-key-only spend attempts targeted real honest notes in checkpoint 0 on both SOL and SPL pools: the prover knew `(nk, ak)` from the full viewing key and substituted a wrong `sk' != sk` in block 3 while injecting the real `ak` into block 0 (breaking copy link 139). Eleven additional single-check circuit negatives targeted the eleven split-key equalities of [NKSPLIT.md](NKSPLIT.md#circuit-and-signed-rejection-tests) against SPL fee-37 withdrawals in checkpoint 1. All thirteen reached the live V2-PIN-9 verifier via CPI, failed with `InvalidInstructionData`, and left all protected accounts byte-identical.

| Mode | Check violated | Pool | CU (measured) | Transaction |
|---:|---|---|---:|---|
| 12 | `viewing_key_only_wrong_sk_spl` (real note, wrong `sk`, real `ak`) | SPL | 424,013 | [`3q667ahg…`](https://explorer.solana.com/tx/3q667ahgYwcEBFzxpJKrgtPUwYWChTg8x4YLYQ1f8nmLHYnt32YPedn3HaAQAcgVtJdvLqCRAMsrLsvcA9zZk72U?cluster=devnet) |
| 12 | `viewing_key_only_wrong_sk_sol` (real note, wrong `sk`, real `ak`) | SOL | 416,142 | [`4tuyEMFt…`](https://explorer.solana.com/tx/4tuyEMFtsnqMyKTdGgYRodGfkF9TbUoz6kMBnRaoJknriFEiGbtBTQf1zBNnswyeD3z6D8Bv2t82BngTfmnvY3GF?cluster=devnet) |
| 1 | `link139_forged_ak` (row 59 to row 0 `ak` copy) | SPL | 423,975 | [`54Km9wca…`](https://explorer.solana.com/tx/54Km9wcaHBwrrukNQyVX7uxk7VNCR4ikmvbXZ6fCCjoHUb8TK6g8fKjz1HHcvczLwdJJdg9ePTVoucFoTGVSnnkU?cluster=devnet) |
| 2 | `link5_forged_nk` (row 12 to row 412 `nk` copy) | SPL | 423,999 | [`46Sofqc7…`](https://explorer.solana.com/tx/46Sofqc7fAve1xRKRP1mff1P3Ks8v8MkusYzTQghzsPgBpWKxCcs1R92o8nBxmo27PtfSdcpoTNHJXbPcdkxkMCu?cluster=devnet) |
| 3 | `link4_forged_owner` (row 11 to row 28 `owner` copy) | SPL | 424,029 | [`37EeyPQg…`](https://explorer.solana.com/tx/37EeyPQg7mefBZS4XABNzPSiRSydH3EdnDg6qgPA6r5eoxSCiXwvrtRqo1TC711Fou6FXkEqCGNKdrzPMXq8rYY8?cluster=devnet) |
| 4 | `block3_auth_domain` (auth hash domain constant) | SPL | 424,038 | [`4amR5Ryx…`](https://explorer.solana.com/tx/4amR5RyxHaq42WT6G2pSrPpdUcNVPqrT7vk9MHEaerztoABNpFnwaLjAdEzCanKhEJghMYhy6YdkN9aoMVrjTkfF?cluster=devnet) |
| 5 | `block3_auth_len` (auth hash length 10) | SPL | 423,915 | [`2TYGa5ud…`](https://explorer.solana.com/tx/2TYGa5ud8v4EBvYbB2Tz3qe15uwcneo1FUHUZQoLoQvcpuzvxnvAKTnUXwdnS8kigui6XpXJ5esBvQbfZsLrpAE4?cluster=devnet) |
| 6 | `block3_zero_init` (block 3 zero initial padding) | SPL | 424,020 | [`53ot1ytK…`](https://explorer.solana.com/tx/53ot1ytK62sYoFGMP7gvvLfn3sfa6vrwrUEnW4Ebj9zPuBpZvQz8zbmThvAW3GizjxZ55AftdKHxDnk8VK4UUENm?cluster=devnet) |
| 7 | `block3_zero_absorb` (block 3 zero absorption suffix) | SPL | 423,974 | [`3FtDk8R1…`](https://explorer.solana.com/tx/3FtDk8R1pvF26iJ9KZinwUYDCSuGeoh2ebuUiogpnsMSRFxJA34hufcYSd63iXgXdeDvDbqjBYzSHNJLrWoFjRfW?cluster=devnet) |
| 8 | `block0_owner_tweak` (owner permutation tweak) | SPL | 423,898 | [`32xFHyB8…`](https://explorer.solana.com/tx/32xFHyB88M9j8NcZmTnRs2L1pH2wViFfe3CUrVrDKYjiVCrgMCSj74drzgmhQyWCJ38UFVQMFZMXFdLc3cuxmFaC?cluster=devnet) |
| 9 | `block0_zero_init_0_9` (block 0 zero initial words 0 to 9) | SPL | 423,899 | [`T9d196iR…`](https://explorer.solana.com/tx/T9d196iRZER9SivpStW2Vrxj5bmdkM8UPh4XDkSoxeMDtSiphLn4GjtdC9xHKzeLGouerMXNbysDjxiRDpwT7LG?cluster=devnet) |
| 10 | `block0_zero_init_20_22` (block 0 zero initial words 20 to 22) | SPL | 423,951 | [`3Kdn17DT…`](https://explorer.solana.com/tx/3Kdn17DTn7MP1sFCmRbvu4pKAQuvuehuBPkBD6ugAZoMaftnxgCNjjZR8RFsxjMZED4sQrKwwhAkuchJRytmcxrZ?cluster=devnet) |
| 11 | `block0_zero_absorb` (block 0 zero absorption suffix) | SPL | 423,995 | [`TdJP2tBb…`](https://explorer.solana.com/tx/TdJP2tBbD7UodQMjkNpbW6aqjXgApysD1wL4VxXZaLs99dRxZCbkfbQJ1bMZcP7rhwG3mhFxjeHrj7c1pQSWsDH?cluster=devnet) |

## 5. CLI wallet matrix and watch-only checks (V2-PIN-9 client R16 `cli_wallet_v2`)

Driven by [devnet8/cli_devnet8.py](devnet8/cli_devnet8.py) with V2-PIN-9 `relayer_v2` (Registry V1 address overlay [devnet9/relayer_registry_v1_pin9.py](devnet9/relayer_registry_v1_pin9.py), R14 parallel staging, and R15 overlapped `/prepare`), `cosigner_v2`, and `keeper_v2`, using the shipped 900-slot expiry window. On each pool, wallet A (`--mode random`, `scheme = split-v1`, `note_format = v2-pin8`) deposited 300 units, sent wallet B two private transfers (100 units at fee 37, then 80 units at fee 0), and wallet B withdrew twice (30 units at fee 37, then 20 units at fee 0). Wallet A ended with 83 units and wallet B with 93 units on both pools; withdrawal destinations received exact amounts (SOL 30,000,000 and 20,000,000 lamports; SPL 30,000 and 20,000 raw units), and the relayer payout received the fee-37 fees.

Deposits: SOL 747,436 CU ([`3SbqhL5Z…`](https://explorer.solana.com/tx/3SbqhL5ZcyKMKredcy5W2yV9oR9QhZTaA2rr9Nst9iS3U6RzEMfo9strg9vuGieb4WpQHJeKp7R435fAy9HxsRQs?cluster=devnet)), bump-241 SPL 743,917 CU ([`3PwjpSMM…`](https://explorer.solana.com/tx/3PwjpSMM5XiJ9jiKjyCzLUKfStJ7Xnwahpi2eNusj9pBbXk8jqD8LGugnyZ4yJ7uSn9ENbPyUQTxPnrV66iTFTd1?cluster=devnet)).

| Pool | Payment | Fee | CU (devnet) | Headroom | Proof (s) | Wall (s) | Slots used | Slots left | Settlement |
|---|---|---:|---:|---:|---:|---:|---:|---:|---|
| SOL | transfer | 37 | 1,157,101 | 142,899 | 5.98 | 22.22 | 60 | 840 | [`4xVbsCj6…`](https://explorer.solana.com/tx/4xVbsCj6SwUYpT4ng6CGiHuwR9Ptmf5jUtp8LEkwcQk1zhW8mfYXgwxPA5ra1MaVyPiJgaQkhsrgHwdwes6tWpCJ?cluster=devnet) |
| SOL | transfer | 0 | 1,156,131 | 143,869 | 6.13 | 20.14 | 50 | 850 | [`2cMvRa6q…`](https://explorer.solana.com/tx/2cMvRa6qsuiVuhaWQxRbtZEYnRLiTBiusKfx7tmJRSkYePf1G5yEpBPWTtbK9Wv3sfENNC6An9tDiWuotnbZdA61?cluster=devnet) |
| SOL | withdrawal | 37 | 1,160,794 | 139,206 | 6.04 | 22.77 | 49 | 851 | [`3WNj6Yvo…`](https://explorer.solana.com/tx/3WNj6YvotwNCaDtuJCPmYtDc6ZwoL2Ax8ZBQvq7takywPSGqAo59CJ55Zf61KLjHv775vAyFwmQuh8C51PXdCetK?cluster=devnet) |
| SOL | withdrawal | 0 | 1,154,270 | 145,730 | 6.15 | 20.16 | 49 | 851 | [`44mxEFRV…`](https://explorer.solana.com/tx/44mxEFRVbmvPRC3myWzXx1o8a1strNYUPFzWD9Ww82LDkSEuVi1TjNc1ZKSoaVx79KtEHxZuQwgWTBsERGXXJdNo?cluster=devnet) |
| SPL | transfer | 37 | 1,169,051 | 130,949 | 5.95 | 22.75 | 51 | 849 | [`2YV6RiLd…`](https://explorer.solana.com/tx/2YV6RiLdbHYUPCjte9t9WMfvheCTcB3yT8GosYbHaMqeWYFjycWCu5dHh5HabHp2yJySQMBsiP6K8UzYkZ5fXYCU?cluster=devnet) |
| SPL | transfer | 0 | 1,151,742 | 148,258 | 6.00 | 20.58 | 52 | 848 | [`4Lr4XCn6…`](https://explorer.solana.com/tx/4Lr4XCn6UYNG5CwYimYtDsL9q2msfysXVqVewbrhHZsV3En5FYWQ88CtBeYTXMMiMKC34h1fgyAYnugNfWimbnk5?cluster=devnet) |
| SPL | withdrawal | 37 | 1,172,966 | 127,034 | 6.05 | 19.96 | 51 | 849 | [`4SoRqxdu…`](https://explorer.solana.com/tx/4SoRqxduAPeGWmhDBTQhm97NkwYBwTFKMzHPMbxPimRW52yn3865SZKy7xguGtheqrSM6qV3u8njeHNXqG5awQce?cluster=devnet) |
| SPL | withdrawal | 0 | 1,164,130 | 135,870 | 6.16 | 20.70 | 52 | 848 | [`2WXeMWP8…`](https://explorer.solana.com/tx/2WXeMWP8vFEjuS7D4udRZomd3NuveDhvHApCT4hFwrhBXSFD88YA5YdP9MnS562rEHaEkAvigVoaeDa6ZE8jFEk7?cluster=devnet) |

Peak CLI compute is 1,172,966 CU (measured on the bump-241 SPL fee-37 withdrawal, leaving 127,034 CU below 1,300,000, a reduction of 90,533 CU from the 1,263,499 CU peak on [DEVNET8](DEVNET8.md)). Every payment settled in 19.96 to 22.77 s with 840 to 851 slots remaining under the 900-slot window, and all CLI outputs passed passphrase and RPC-URL leak checks.

On both pools, wallet A exported `aspisfvk2:` and `aspisivk2:` viewing keys and initialised separate watch-only stores (`split-watch-fvk` and `split-watch-ivk`). Both watch-only stores refused `deposit`, `transfer`, and `withdraw` (exit code 1 on all six attempts per pool, vault balance unchanged), and the FVK store issued v4 `aspis1...` receiving address `k = 0`. After wallet A's spends, scanning with the watch-only FVK store recovered the exact unspent balance (`83`) and detected both spent notes by recomputing nullifiers (`spent_status = "tracked by nullifier (full viewing key)"`, `fvk_spent_notes = 2`), while the watch-only IVK store saw the incoming deposit (`300`) and reported `spent_status = "unknown (incoming viewing key)"` (`ivk_spent_notes = 0`). Restoring wallet A from its 24-word phrase reproduced the identical address, owner, unspent balance (`83`), and spent count (`2`) on both pools.

## 6. Browser wallet run and watch-only profiles (PIN-9 WASM, headless Chromium)

Headless Chromium (`chrome-headless-shell`) drove the pinned V2-PIN-9 `v2-browser-wallet/web` assets with the reconstructed production WebAssembly bundle (`v2_browser_wallet_bg.wasm`, 2,305,599 bytes, SHA-256 `e53e83b853512b59c5685d97db69f4e19277d84571b13120bcea1f48e053a0b3`, SRI `sha256-5T6DuFNRK1nFaF2X22n04ZJ32EVxsTEgvOofSOBToLM=`, zero host-path or username leaks) against `demo_server_v2.py` and `relayer_v2` on both devnet pools, in phrase mode with 8-thread SharedArrayBuffer proving and `largest` coin selection. Every payment settled on the first attempt in 10.92 to 14.87 s with 847 to 865 slots remaining.

| Phase | Operation | Fee | Amount | CU (devnet) | Slots left | Proof (s) | Step (s) | Settlement |
|---|---|---:|---:|---:|---:|---:|---:|---|
| `sol37` | `shield_sol` | - | 0.3 | 747,459 | - | - | 6.04 | [`4iUzhrop…`](https://explorer.solana.com/tx/4iUzhropExjvZqfg8BVp4LB9YVkm2e39koi5P9hyK7FRqq2bUmvTnwecALJSSQZViyJvLewywPcxpEadH7bnD7D2?cluster=devnet) |
| `sol37` | `transfer_sol_fee37` | 37 | 0.1 | 1,154,221 | 853 | 4.08 | 13.05 | [`4y4r4Fvz…`](https://explorer.solana.com/tx/4y4r4Fvz6MpdNd3JT2AVfD1nFEsRYJgpLd3EagYGsYF81iCDPiufhXNzmDPhu2Z4PLSzKEys9ypxZUDpErRVJhUa?cluster=devnet) |
| `sol37` | `withdraw_sol_fee37` | 37 | 0.05 | 1,155,383 | 865 | 3.63 | 11.00 | [`2HTrmGvc…`](https://explorer.solana.com/tx/2HTrmGvcFYcdPszYPsnftDHgzC8uTskZiRUXAjveMFzc7Y478MWXcm9WadRpXpNfYESV4W92BLoNZ3rsPvEysf5Q?cluster=devnet) |
| `sol0` | `shield_sol_2` | - | 0.1 | 747,419 | - | - | 6.01 | [`2AYC3UoH…`](https://explorer.solana.com/tx/2AYC3UoH24Zz8XHiJm17tLABtUMV7om9a25akFKU6inuu3FmRs43SmHoWS6JsydHQ4Z8QQug291MwHyZVBtMKCA5?cluster=devnet) |
| `sol0` | `transfer_sol_fee0` | 0 | 0.02 | 1,148,137 | 847 | 4.25 | 14.87 | [`4iFRz5F1…`](https://explorer.solana.com/tx/4iFRz5F1LjLcuHAZc61KjeEhq8d7ddaSzzYZyrgUrPJJt9xQGsxr5faFs5XAi8bgDRVB8dHvV5VwWAcjjTH8vSQL?cluster=devnet) |
| `sol0` | `withdraw_sol_fee0` | 0 | 0.03 | 1,153,930 | 856 | 3.66 | 12.85 | [`5wVEXZid…`](https://explorer.solana.com/tx/5wVEXZidQMpFZnZT3hJPdfe2VnEax6zzoaP8VVDwzG2tqvLpeHV7Sw8QXS3VW9uwcdtWPXgcQHzgbGbkZpTbiiN2?cluster=devnet) |
| `spl37` | `shield_spl` | - | 1 | 745,381 | - | - | 7.79 | [`3VHgwHq3…`](https://explorer.solana.com/tx/3VHgwHq3k2DzrHThdP5PEMcy9cRGLny6hbYgZ1uCauDz61jnqh2NmAPDpqbyi5p8NMu2us3hkjBhkXzzr1rbrLLY?cluster=devnet) |
| `spl37` | `transfer_spl_fee37` | 37 | 0.3 | 1,164,944 | 855 | 3.99 | 12.87 | [`5ZWkZFbr…`](https://explorer.solana.com/tx/5ZWkZFbrkLX8iZr8gm3SqKhAnHALbLXRckaN3Zpvr1QE3ZWMUc3Vi47PAe3UUfpCzxjhBny8Ya1giXcyugBmgPqw?cluster=devnet) |
| `spl37` | `withdraw_spl_fee37` | 37 | 0.2 | 1,170,249 | 863 | 3.70 | 11.33 | [`2tMJkos6…`](https://explorer.solana.com/tx/2tMJkos6r6r4Fcv7s6UMnoPn3pzGbBzf859eTkY5uiMuia3ieusx7yQPJhprQi6RGDyt1iTrGbYGuB3PtEKDnAqT?cluster=devnet) |
| `spl0` | `withdraw_spl_fee0` | 0 | 0.1 | 1,162,339 | 851 | 4.64 | 14.27 | [`64rofQ82…`](https://explorer.solana.com/tx/64rofQ82eqTX7HyVGABd9NmqahTRTuK6aW9YtZ8JjFAb4McojisNtaUK2ytEc9f19JztGEKP9kYiA1ceH1k73vqf?cluster=devnet) |
| `drain_sol` | `drain_sol_fee0` | 0 | 0.076 | 1,156,917 | 853 | 4.09 | 13.78 | [`5x9d1pfS…`](https://explorer.solana.com/tx/5x9d1pfSQ3yvsx9w1YQYhZN5taSkwCqSx7o6pcaV4S3hAkZEbeaQLMPjkq5hxGTT1JzSiEihjRvPFsCHDgUdEhC1?cluster=devnet) |
| `drain_sol` | `drain_sol_fee0` | 0 | 0.050 | 1,156,813 | 864 | 3.79 | 10.92 | [`2joiYx5N…`](https://explorer.solana.com/tx/2joiYx5NmtL4ZatJZJHd1t9V99nWBBSdFV76nbMZJHBqtB4XpN2KM8xoQ7rEg7xT5686As3HRBLMgs1HDqiFqeyk?cluster=devnet) |
| `drain_spl` | `drain_spl_fee0` | 0 | 0.326 | 1,159,343 | 851 | 4.16 | 14.49 | [`vXvwimBZ…`](https://explorer.solana.com/tx/vXvwimBZemHx61FhnmJDRCL9u9fWTQFq9VYhBTmchxaipDXyAZynt4F2Apr9mstumi5nKWq3YA3w65iDWAXrhP7?cluster=devnet) |

Peak browser compute is 1,170,249 CU (measured on the bump-241 SPL fee-37 withdrawal, leaving 129,751 CU below 1,300,000, a reduction of 85,575 CU from the 1,255,824 CU peak on [DEVNET8](DEVNET8.md)). After `sol0`, a fresh Chromium profile restored the SOL wallet from the 24-word phrase in 51.66 s and matched both accounts exactly: account 0 held `[76, 50]` and account 1 held `[100, 20]` (`main_match = true`, `wallet2_match = true`, `dupnf_warning_hidden = true`, verified independently by [devnet9/evidence/browser/rescan_expected.json](devnet9/evidence/browser/rescan_expected.json)). Both `drain_sol` (0.076 and 0.050 SOL) and `drain_spl` (0.326 SPL) emptied account 0 completely, and a fresh-profile `scan_spl` (57.71 s connect and sync, 4.01 s wallet-2 scan) confirmed account 0 empty and account 1 holding `[300]` (`You received 0.300 SPL`).

### Watch-only `aspisfvk2:` browser profiles (measured)

During `sol37` and `spl37`, account 0 exported its `aspisfvk2:` full viewing key via `#export-fvk`. After `sol0` and `spl0` respectively, fresh Chromium profiles opened each `aspisfvk2:` viewing key in watch-only mode (`keymode=watch`) and synced from chain with zero page exceptions ([watch_fvk.json](devnet9/evidence/browser/watch_fvk.json), [watch_fvk_spl.json](devnet9/evidence/browser/watch_fvk_spl.json)).

| Pool | Sync (s) | Unspent notes recovered | Spent notes detected by nullifier | Issued v4 address (`k=0`, 2,024 chars) | `#open-shield` / `#open-send` hidden | Spend attempts (`deposit`, `payment`, `withdrawal`) | Vault unchanged |
|---|---:|---|---|---|---|---|---|
| SOL | 51.14 | `[76, 50]` (exact match) | `[300, 163, 100, 80]` (4 notes) | `aspis1qs8pavcyvm…` | `true` / `true` | All 3 rejected (`watch-only wallet cannot spend`) | `true` |
| SPL | 55.15 | `[326]` (exact match) | `[1000, 663, 426]` (3 notes) | `aspis1qspn3az3n7…` | `true` / `true` | All 3 rejected (`watch-only wallet cannot spend`) | `true` |

## 7. On-chain metadata (Program Metadata program)

The two newly deployed programs (V2-PIN-9 Verifier and Pool) received canonical `security` metadata accounts at `ProgM6JCCvbYkfKqJYHePx4xxSUSqJp7rh8Lyv7nk7S`, written with the upgrade authority via `@solana-program/program-metadata` 0.11.2 (`name`, `project_url`, `source_code` pointing at the main branch, `contacts` with the same security contact on chain only and repository link as [DEVNET8](DEVNET8.md), `policy`, and `preferred_languages` `en`), matching the existing metadata accounts on the reused Registry and Upload programs. The JSON source files stay outside this repository. All four metadata accounts were fetched back and matched the written JSON ([devnet9/evidence/metadata_accounts.json](devnet9/evidence/metadata_accounts.json)), and re-dumping all four program ELFs confirmed zero byte changes.

| Program | Program ID | Metadata account | Size (bytes) | Rent (lamports) |
|---|---|---|---:|---:|
| Aspis V2 Verifier | `Co3qeU1zWaLvAZoqgLuYRv8gnKtu5cFBhWFWWAtSuKS4` | `3E1ubWfjQguro733tgPH7EDktmojayWt7ZnsEKiUHXgU` | 278 | 1,045,450 |
| Aspis V2 Pool | `HCPGQStVDi2gTAJmohZGhWgUfUhzxqC3uzppuK7q8ZQ4` | `Fq756GJKefachYvWVorGQuxZWLSRboPxbkKphn2TCFoP` | 277 | 1,042,875 |
| Aspis V2 Registry (reused) | `7DSdKPaWmRvboYB1ZjapREFtErRNbkbswGTCf4LFJfip` | `FHuyhaD6JJdoxHsFb1tmzNTe5vnzDHonjFbdTnvdTYwK` | 279 | 1,048,025 |
| Aspis V2 Upload (reused) | `6PYiup2nQ8CoYtRSYwzev4YX2t1n9ZY3wXEC7VYZx7Kk` | `EkdWMpKR2J6CVB2qZ5SGXTJpJpxDnfjWuCd4GV4FwkYd` | 277 | 1,042,875 |

## 8. Superseded V2-PIN-8 devnet programs closed

After copying the DEVNET8 rent ledger to a separate file and keeping all key files intact, `ops/recover.py --allow-devnet --close-programs` closed the two superseded upgradeable V2-PIN-8 programs (the PIN-8 Verifier and PIN-8 Pool) while leaving the reused Registry and Upload programs open and executable ([devnet9/evidence/pin8_close.json](devnet9/evidence/pin8_close.json)). Closing both programs returned 3,344,672,950 lamports (3.344673 SOL) net to the devnet payer (3,344,682,950 lamports of ProgramData rent less 10,000 lamports in transaction fees). The two 36-byte program shells (844,600 lamports) remain on chain under Loader V3 rules.

| Program | Closed PIN-8 ID | ProgramData returned net (lamports) | Close transaction |
|---|---|---:|---|
| Verifier | `3MJiNSrfGXXoNSFFgeF7J8pcgiZgvpjss1V6UCStXSRP` | 2,536,424,075 | [`4e2xGYnv…`](https://explorer.solana.com/tx/4e2xGYnvfJe2SmQZCqVnr77wHste6AM2FgepqsaxZiWqGZZGSdwiVYXuwytrZK54GGyY58PmmRX2nKn6hwvoCYBj?cluster=devnet) |
| Pool | `2gS83ZcntP51dwmzgeH4Eac68dV8RsczvpHMkWbW2YWN` | 808,248,875 | [`auXPKspJ…`](https://explorer.solana.com/tx/auXPKspJii39bvWXQstnYVKaGwZnCGWrCLk17Shm623sG7aSdRyu7B8jdEmDytMsSWBZtjhNQmhbbAuxvDCji8j?cluster=devnet) |

## 9. SOL spent and recovered

All balances are finalised lamports measured on devnet or derived by subtraction ([devnet9/evidence/final_audit.json](devnet9/evidence/final_audit.json)).

| Item | Lamports | SOL |
|---|---:|---:|
| Payer before PIN-9 (measured) | 10,137,639,697 | 10.137640 |
| Payer after final sweep, metadata, and PIN-8 close (measured) | 9,743,554,799 | 9.743555 |
| Returned by closing superseded V2-PIN-8 Verifier and Pool (measured, section 8) | 3,344,672,950 | 3.344673 |
| Net cost of PIN-9 deployment and all runs (derived) | 3,738,757,848 | 3.738758 |
| of which locked in the two newly deployed upgradeable PIN-9 programs (measured) | 3,016,895,750 | 3.016896 |
| of which two new on-chain security metadata accounts (measured) | 2,088,325 | 0.002088 |
| of which pool PDAs, registry accounts, checkpoints 0 and 1, SPL mint (helper run, measured) | 275,749,025 | 0.275749 |
| of which SOL vault principal left in pool (`406,329,600` minus `329,600` rent, measured) | 406,000,000 | 0.406000 |
| residual: transaction fees, CLI and browser markers and checkpoints (derived) | 38,024,748 | 0.038025 |

The smaller PIN-9 verifier ELF (857,224 bytes versus 984,848 bytes in PIN-8) reduced ProgramData rent locked on chain by 328,631,800 lamports (0.328632 SOL). All CLI and browser throwaway keys were swept back to the devnet payer and all temporary SPL token accounts were burned and closed. Post-run program-account queries confirmed zero open deploy buffers, zero open staging accounts on Upload and Verifier, all four PIN-9 programs executable, both superseded PIN-8 ProgramData accounts closed, and twelve accounts on the shared Registry (four from PIN-7, four from PIN-8, and four from PIN-9).

## 10. Reproduction and provenance

Branch `v2-128-deploy9`, base Rust commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc`, V2-PIN-9 source check `bash docs/v2-128/pin_check9.sh .`. Scripts under `docs/v2-128/devnet9/`: [v2_devnet9_helper.rs](devnet9/v2_devnet9_helper.rs), [relayer_registry_v1_pin9.py](devnet9/relayer_registry_v1_pin9.py), and [run_devnet9.py](devnet9/run_devnet9.py), reusing `rpc_throttle8.py`, `patch_harness_mode12.py`, `make_ids8.py`, `cli_devnet8.py`, `devnet_prepare8.py`, `devnet_browser_run8.py`, and `devnet_sweep8.py` from `docs/v2-128/devnet8/` plus `grind_mint_bump241.py`, `cli_expiry_measure.py`, and `rescan_expected.py` from `docs/v2-128/devnet7/`. All build and runtime commands ran on `BUILD_HOST` in individual capped systemd scopes (`MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`, `-j 2`, release mode) with zero swaps across all 29 invocations ([devnet9_builds.tsv](devnet9/evidence/devnet9_builds.tsv), [devnet9_runs.tsv](devnet9/evidence/devnet9_runs.tsv): 8 build commands totalling 391.41 s wall time, peak RSS 649,648 KiB; 21 deployment and acceptance commands totalling 3,259.98 s wall time, peak RSS 122,912 KiB).
