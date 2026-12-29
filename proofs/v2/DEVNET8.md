# Aspis V2 on devnet: V2-PIN-8 deployment and acceptance run (DEVNET8)

This record covers the [V2-PIN-8](V2-PIN-8.md) split-nullifier-key programs and client R16 deployed to Solana devnet on 29 December 2026. The deployment deploys a fresh upgradeable V2-PIN-8 verifier and a fresh upgradeable Pool program while reusing the verified on-chain Registry and Upload programs from [DEVNET7](DEVNET7.md), because the Registry and Upload binaries are unchanged and neither shares mutable state across distinct Pool program IDs. The SPL pool uses a freshly generated mint whose Pool vault authority PDA has canonical bump 241, exercising the stored-bump path on live devnet under the V2-PIN-8 circuit. Every figure below comes from a file under `devnet8/evidence/` and is labelled as measured on devnet, derived by arithmetic, or taken from a LiteSVM reference.

## 1. Programs and pools

Before deployment, `bash docs/v2-128/pin_check24.sh .` passed all six integrity checks against the pinned V2-PIN-8 overlays and committed receipts. The Pool, Registry, and Upload binaries match the PIN-8 manifest (`pin24/receipts/pin24-elf.tsv`) bit for bit, and all four programs are upgradeable (not finalised) at their exact ELF byte lengths. Rebuilding `src8n` under profile N without environment overrides reproduced the canonical unbound PIN-8 verifier `391ae187cd982b8e549980a03da15470a81ebce8fa7376c2bb27f1abd5f1a59b` (984,848 bytes, zero frame diagnostics) bit for bit. Binding `ASPIS_R1_POOL_PROGRAM_ID` to the fresh Pool program ID and `ASPIS_R1_REGISTRY_PROGRAM_ID` to the reused Registry program ID produced the deployed ID-bound verifier ELF, which differs from the canonical binary in 64 bytes within file offsets `0xf0` to `0x12f`.

| Program | Status | Program ID | ELF bytes | ELF SHA-256 |
|---|---|---|---:|---|
| Pool | Fresh | [`2gS83ZcntP51dwmzgeH4Eac68dV8RsczvpHMkWbW2YWN`](https://explorer.solana.com/address/2gS83ZcntP51dwmzgeH4Eac68dV8RsczvpHMkWbW2YWN?cluster=devnet) | 313,712 | `6e7e3627667acc831ab71718c669706d6221e4ab213eb3981ab302bc28ac2c1a` |
| Verifier (profile N, ID-bound) | Fresh | [`3MJiNSrfGXXoNSFFgeF7J8pcgiZgvpjss1V6UCStXSRP`](https://explorer.solana.com/address/3MJiNSrfGXXoNSFFgeF7J8pcgiZgvpjss1V6UCStXSRP?cluster=devnet) | 984,848 | `a744abb68f62636d58409e32057b7f93b46785bcd655f5316b3913f60bf52b03` |
| Registry | Reused from DEVNET7 | [`7DSdKPaWmRvboYB1ZjapREFtErRNbkbswGTCf4LFJfip`](https://explorer.solana.com/address/7DSdKPaWmRvboYB1ZjapREFtErRNbkbswGTCf4LFJfip?cluster=devnet) | 179,312 | `0ff3ed91a16fe3b3a30e5a3a6eec09dba9f4d10827c04fc4ec0966d97d01c328` |
| Upload | Reused from DEVNET7 | [`6PYiup2nQ8CoYtRSYwzev4YX2t1n9ZY3wXEC7VYZx7Kk`](https://explorer.solana.com/address/6PYiup2nQ8CoYtRSYwzev4YX2t1n9ZY3wXEC7VYZx7Kk?cluster=devnet) | 19,512 | `cd59a36ca0425310b96e25a7908f2bdd6bb848af65ac9b324bcea10c7ac7071f` |

A fresh Pool program ID is required for the native SOL pool because `aspis-pool` derives the native SOL master PDA from the fixed native mint alone, so the V2-PIN-7 Pool already owns an initialised native SOL master account bound to the PIN-7 domain and frozen registry. Reusing Registry and Upload works because Registry V1 PDAs are keyed by each Pool master address and Upload staging accounts are keyed by payer and seed.

Upgrade authority and payer for all four programs: `CVZJcAv97von8njTJSyLVQ9X33NAKQYbEXFKnAYvst9t`. Registry governance: `4Vu67kKo7VsQmEuxSDAiKD4h8ETe92k8bUH7iCJXvaNV`. Deployment domain: `8200b5a37070e66283f8e05197534257ec9abe2c80b761bb1b6167e681ed9d64` (`SHA-256("aspis:v2-pin8:nksplit:deployment-domain:v8")`). Registry branch: V1 (`Initialize`, `ScheduleProfile`, `Activate`, `Freeze`).

| Pool | Mint | Master | Vault | Master format |
|---|---|---|---|---|
| SOL (asset 1, unit 1,000,000 lamports) | native | `7iLeu7HkPbdF1spoLPYzQXvXUoRUKgnVyxjZ9ezWxuzd` | `BJtLEia8H4v9PEmHG6yiTG1S8nDejPGz3kmmX1ZfGrTZ` | v5 (`b4=5`, `b20=5`, `b50=0`) |
| SPL (asset 77, unit 1,000 raw, bump 241) | `4Yx1jhC7x717ss8DJ3FFMVwtx3eg5GyQ2APVVfT5ShvW` | `DZEozVNDuEJ8Aw9imCxigdGDcCBt8L59k7PFL91rkiAU` | `9Y26c4H9FwQRSbmn8wDDmvxCaV8ZVZscdKK6mQG2LiGd` | v5 (`b4=5`, `b20=5`, `b50=241`) |

The SPL mint keypair was found in 36,322 trials (1.588 s) by `grind_mint_bump241.py` ([devnet8/evidence/spl_mint_241.json](devnet8/evidence/spl_mint_241.json)) so that the SPL vault authority `3zWoy7sH5ABbCm6LDMNR3gBgHRPNxZYszMHMTuNbsepg` has canonical bump 241. After `AS2I` (99,088 CU for SOL, [`5ctqFFx5…`](https://explorer.solana.com/tx/5ctqFFx52pdaCeVMnM4fuBzQvcMNP94SgmUn5hwDR5kB1HangYdhMi8CtMjN8SVWAijm2DreDV9YAyeRk8W5HJGX?cluster=devnet); 121,786 CU for SPL, [`4nDj4rdB…`](https://explorer.solana.com/tx/4nDj4rdBLiUAtUT9nD7nLHnYHZoLyLvr7kB2DdKntHgUyNDPc4ZZLtv2pFpFMrrXh1wit37Eyi1tSeU59hpShhrV?cluster=devnet)), reading both 384-byte `ASM8` master accounts confirmed version 5 at offsets 4 and 20 and stored bumps 0 (SOL) and 241 (SPL) at offset 50. Both pools passed `ops/authorities.py --registry-v1 --allow-upgradeable` snapshot and verification checks.

Genesis hash: `EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG` (devnet, `solana-core` 4.5.1). All devnet JSON-RPC traffic passed through [devnet8/rpc_throttle8.py](devnet8/rpc_throttle8.py) to the private devnet RPC endpoint, except the websocket-based metadata writes in section 7.

## 2. Eight-payment matrix (helper-driven, signed, one transaction each)

Each payment stages the 65,372-byte split-key proof and 848-byte afterstate (66,220 bytes across 19 upload transactions) through `aspis-upload`, then verifies the proof and settles custody in one signed Transaction V1 transaction under a 1,299,999 CU limit. The LiteSVM reference column comes from the PIN-8 Registry V1 bump-241 matrix in [pin24/receipts/matrix-241-1.json](pin24/receipts/matrix-241-1.json).

| # | Case | Mode | CU (devnet) | Headroom to 1,300,000 | LiteSVM CU | Slots before expiry | Staging (s) | Settlement |
|---:|---|---|---:|---:|---:|---:|---:|---|
| 1 | SPL-transfer-fee0 | `expired_first` | 1,239,823 | 60,177 | 1,235,604 | 874 | 19.2 | [`5VqTnpmF…`](https://explorer.solana.com/tx/5VqTnpmFMovoxT54GyZ8ZSqF1yigCmrYcHN4aGVsQ2phRzr57jtHLDLB1rhRTEUDNKqvsUUhbhARZLPLr35rN6eY?cluster=devnet) |
| 2 | SPL-transfer-fee37 | `normal` | 1,252,291 | 47,709 | 1,254,532 | 884 | 16.9 | [`5jDNKiyJ…`](https://explorer.solana.com/tx/5jDNKiyJ1bHPEbSSGQGh68wajGiu3DUAwEP8DsxCJ23KMF2JnnjDVjBpqSL4keYW4pzUVEiCFH5WCNQD7KnsgUsN?cluster=devnet) |
| 3 | SPL-withdrawal-fee0 | `boundary` | 1,248,075 | 51,925 | 1,247,735 | 883 | 17.2 | [`5HdoH8is…`](https://explorer.solana.com/tx/5HdoH8isoAhnMYZ4XNPqqG54XBDfSLgFwVmEYtkXShaivE9kEzGyPMx6Vko83UK5NNVcetkFCkZ9PosdFpBSwjvW?cluster=devnet) |
| 4 | SPL-withdrawal-fee37 | `normal` | 1,254,656 | 45,344 | 1,261,157 | 311 | 17.0 | [`375EgwgB…`](https://explorer.solana.com/tx/375EgwgBP5jUPigqQHd1YAYsnQN1av2kv7JpUpFG1ed2f338TFUWnNqtgvCoDaGyUj3hRRvFnVSH8Vzok1RAMBie?cluster=devnet) |
| 5 | SOL-transfer-fee0 | `boundary` | 1,243,202 | 56,798 | 1,236,108 | 884 | 17.1 | [`3J3NuA14…`](https://explorer.solana.com/tx/3J3NuA14P4HLj2c11H56Bk4EGSA1oSpbLN9hiVHfugo3t4uefwphTpTTyetqpWhc4tNTJUEYW2HKTtAPhDogVaJ1?cluster=devnet) |
| 6 | SOL-transfer-fee37 | `normal` | 1,239,524 | 60,476 | 1,243,991 | 889 | 16.3 | [`3pBAu9F8…`](https://explorer.solana.com/tx/3pBAu9F8FgiNesK3Sp9uuW6JgofTdbVaq2PUHg62uzB2Fe6aLg9wfyDVcNZ73xsDnhdk3tcqnfi1ai9supbCEMBz?cluster=devnet) |
| 7 | SOL-withdrawal-fee0 | `expired_first` | 1,243,366 | 56,634 | 1,238,590 | 885 | 16.9 | [`a4PtdfAM…`](https://explorer.solana.com/tx/a4PtdfAM5y1NZLzzUfjp2ERP1XUGmmyrkvLjhttRZJD7cDDbrRxTGp9fiRdUNeuws5VFurioaVjjsjTa2ssSBtC?cluster=devnet) |
| 8 | SOL-withdrawal-fee37 | `normal` | 1,240,167 | 59,833 | 1,236,252 | 303 | 17.0 | [`5z873VKg…`](https://explorer.solana.com/tx/5z873VKgC3Kiwbj5jezCSyfvxzmSd3XtMqmVbqEyfjRBtUCrXsVQkFEhiKLcSyMiE1VZF6oY98aevB2Qyc6sjthu?cluster=devnet) |

Peak compute in the helper matrix is 1,254,656 CU (measured on the bump-241 SPL fee-37 withdrawal, leaving 45,344 CU below 1,300,000). Every settlement returned 888 bytes whose SHA-256 matched the helper expectation, moved exact vault, destination, and fee payout deltas, and created a 48-byte `ASNF24V1` nullifier marker.

## 3. Expiry

The Pool reads `expiry_slot` (u32 LE at statement bytes 312 to 315) and rejects with `PaymentExpired` (`0x4153203B`, decimal 1,095,966,779) once the clock slot passes it, before invoking the verifier CPI.

### Expired payments (measured)

Two payments were proved and staged with a 150-slot window and submitted after the window elapsed. Each transaction failed with `Custom(1095966779)`, consumed 14,104 to 14,497 CU without invoking the verifier CPI, and left all protected accounts byte-identical.

| Case | Expiry slot | Landing slot | Slots past expiry | CU | Transaction |
|---|---:|---:|---:|---:|---|
| SPL-transfer-fee0 | 538335605 | 538335631 | 26 | 14,104 | [`NexmbqEt…`](https://explorer.solana.com/tx/NexmbqEtrtBeKbhQBvfhNWvgzY7ByxVm4iaC6oXSReedk3wYJREaBwg26TCdHYU1igGWRpFiaAYZMnE6yZrnfK9?cluster=devnet) |
| SOL-withdrawal-fee0 | 538339349 | 538339374 | 25 | 14,497 | [`3bgCbagt…`](https://explorer.solana.com/tx/3bgCbagtoDUPR99SAQwpbfzvZ9Xtan6QsBL3g3mcgLmBZCJxfTv37vKjZdXKUmtayh93VmvdE5xGgSueQCFLLQ8C?cluster=devnet) |

### Boundary-targeted attempts (measured)

Using a 280-slot boundary window so staging finished before expiry, SPL-withdrawal-fee0 and SOL-transfer-fee0 waited until the confirmed slot reached `expiry - 2` (three attempts each) before sending. Because the confirmed slot lags the leader tip by roughly 10 to 13 slots, all six transactions landed 10 to 13 slots past `expiry_slot` and were rejected with `PaymentExpired` (14,201 to 14,936 CU). Both cases then settled cleanly with a fresh 1,000-slot proof (rows 3 and 5 in section 2). Exact-slot acceptance (`slot == expiry_slot`) is covered in the PIN-8 LiteSVM matrix ([pin24/receipts/matrix-241-1.json](pin24/receipts/matrix-241-1.json)).

## 4. Negative set, retired instructions, and V2-PIN-8 split-key negatives

Every negative transaction was signed and sent with `skipPreflight = true`, and every rejection left all protected accounts (master, checkpoint, lane, root page 0, marker, vault, destination, wrong destination, payout) byte-identical.

### DEVNET7 negative set and retired width-8 instructions (measured)

| Kind | Scope | Result | CU (measured) |
|---|---|---|---:|
| `replay` | settled payment re-sent (8 cases) | `{"Custom": 1095966758}` | 19,121 to 32,505 |
| `wrong_destination` | wrong withdrawal destination (fee-37 withdrawals, 2 pools) | `{"Custom": 1095966770}` | 20,528 to 22,011 |
| `tampered_expiry` | request expiry incremented by 1; verifier CPI rejects (2 pools) | `InvalidInstructionData` | 461,872 to 469,704 |
| `altered_proof` | one staged proof byte flipped, restored afterwards (2 pools) | `InvalidInstructionData` | 1,165,859 to 1,173,116 |

All 14 retired width-8 instructions (7 per pool) were rejected with `InvalidInstructionData` and unchanged state: `retired_pool_ASQ8` (3,735 to 4,271 CU), `retired_pool_AS8I` (2,634 to 2,991 CU), `retired_pool_AS8C` (2,650 CU), `retired_pool_AS8D` (1,574 to 1,932 CU), `retired_verifier_stage1_3_10` (538 CU), `retired_verifier_stage1_3_11` (538 CU), and `retired_verifier_ASQ8` (546 CU).

### V2-PIN-8 split-key negatives on devnet (measured)

To test split-key enforcement directly against the live on-chain V2-PIN-8 verifier, `v2_devnet8_helper` constructed thirteen forged 65,372-byte proofs and submitted each as a signed `ASQ2` transaction. Two viewing-key-only spend attempts targeted real honest notes in checkpoint 0 on both SOL and SPL pools: the prover knew `(nk, ak)` from the full viewing key and substituted a wrong `sk' != sk` in block 3 while injecting the real `ak` into block 0 (breaking copy link 139). Eleven additional single-check circuit negatives targeted the eleven split-key equalities of [NKSPLIT.md](NKSPLIT.md#circuit-and-signed-rejection-tests) against SPL fee-37 withdrawals in checkpoint 1. All thirteen reached the live V2-PIN-8 verifier via CPI, failed with `InvalidInstructionData`, and left all protected accounts byte-identical.

| Mode | Check violated | Pool | CU (measured) | Transaction |
|---:|---|---|---:|---|
| 12 | `viewing_key_only_wrong_sk_spl` (real note, wrong `sk`, real `ak`) | SPL | 469,787 | [`63JVBqKi…`](https://explorer.solana.com/tx/63JVBqKixZkVLSN3g3AND4def6tS6Z3tRaHjkt1EXrWKbCVsoGtVvxYnVra1ZrHo9UQDuCUXqim2B5LPAM8mpBov?cluster=devnet) |
| 12 | `viewing_key_only_wrong_sk_sol` (real note, wrong `sk`, real `ak`) | SOL | 461,885 | [`3o3zDNtK…`](https://explorer.solana.com/tx/3o3zDNtKM74SAyjRQgEWWeoD145q9cFZuKrr3gNnLzdwqbQC3j397LzzHR3BTrAabHuaSKeXfwhwLnaeXvpmkfes?cluster=devnet) |
| 1 | `link139_forged_ak` (row 59 to row 0 `ak` copy) | SPL | 469,648 | [`4wxuSd1s…`](https://explorer.solana.com/tx/4wxuSd1sTYMsrTTuuvQ8spfsa2fgmfsYP1Q48tMtCkmk7NTRkqAPSV8A1edqwhS1Y2qvdL5ePeG9DTytCuKcw4hk?cluster=devnet) |
| 2 | `link5_forged_nk` (row 12 to row 412 `nk` copy) | SPL | 469,702 | [`geM8K4YA…`](https://explorer.solana.com/tx/geM8K4YAxhfCAMDj8QVRADuhTmAXoVszVWY7MEEy4B4mBsT2DMg1MWck8iZSKLi328sgyqBPr8CBWJqX2qPNvCt?cluster=devnet) |
| 3 | `link4_forged_owner` (row 11 to row 28 `owner` copy) | SPL | 469,746 | [`5ziZyaLN…`](https://explorer.solana.com/tx/5ziZyaLNgWE1NfBDzDTXuTHL7eGf2ou9yEYiBDcaxUFD3vXvPnKRk5TLEhmrfKRZMecsCUUNHGRsjEccykEKppvB?cluster=devnet) |
| 4 | `block3_auth_domain` (auth hash domain constant) | SPL | 469,728 | [`zYAt4JMG…`](https://explorer.solana.com/tx/zYAt4JMGircKfe4WEK7TVQhueUBzRswcSfyZitCMGfCd4SKSJjfHfc3XaRNdWo6pHgExYmiZFR8L8fqq8Z9ugn2?cluster=devnet) |
| 5 | `block3_auth_len` (auth hash length 10) | SPL | 469,682 | [`AqLYgV9Y…`](https://explorer.solana.com/tx/AqLYgV9YmvCQ6KVRiwqaxuV9mTb1bDnHqgzvMQo1HKizxsShMhm1gdcH5zBQ3gey4G42BgSurmgVtJqBEQUCn43?cluster=devnet) |
| 6 | `block3_zero_init` (block 3 zero initial padding) | SPL | 469,765 | [`3BA3eKbw…`](https://explorer.solana.com/tx/3BA3eKbwoPGAMrTvbi64yXM6U9sHiv3syRJxm1Sz2YDZdXRSLWhMY6dpkXQSuLA9nLXCgJCh6ZwisHMokaskbdNo?cluster=devnet) |
| 7 | `block3_zero_absorb` (block 3 zero absorption suffix) | SPL | 469,643 | [`4Vwo4YBh…`](https://explorer.solana.com/tx/4Vwo4YBhq6UjDFhAVDurFBVstuN1uB28toKP72eWtZbHpdQGTYUGyU464ogX6ijvnSgptra4YE8AwBXyGsYKQTB7?cluster=devnet) |
| 8 | `block0_owner_tweak` (owner permutation tweak) | SPL | 469,657 | [`35WiHFV7…`](https://explorer.solana.com/tx/35WiHFV7SEjnbBnNhP3kwrm22enH7CkbQt4QE64yQKRnBiNqoQ88wjD22WdYccfQr3zLx9DU2tbey8ZvSwtfX3u9?cluster=devnet) |
| 9 | `block0_zero_init_0_9` (block 0 zero initial words 0 to 9) | SPL | 469,694 | [`2Ehok4db…`](https://explorer.solana.com/tx/2Ehok4dbGS55w3ovW2mrdcykx8R7vkUQygSFaKwMBMKfiaC4mn3kcfNpmqHYHnJgUn3GhSSjaWSTSpiY5Ttz44KV?cluster=devnet) |
| 10 | `block0_zero_init_20_22` (block 0 zero initial words 20 to 22) | SPL | 469,678 | [`3JiJCYnQ…`](https://explorer.solana.com/tx/3JiJCYnQXWEQ5CHWv3sZq3Btnd6QVREqEE1DHwLSi3buE4CUCgxsqB41BSQak4Psixqm9gDJ4rTtHLCPr9U4EKbp?cluster=devnet) |
| 11 | `block0_zero_absorb` (block 0 zero absorption suffix) | SPL | 469,760 | [`9VdgnaDQ…`](https://explorer.solana.com/tx/9VdgnaDQBZwKHMSzkJxtWdpKRRYGq5CVckYpMAT6ZsmKbmLCwGBgzVG5bz54Q8csiYUFNGbM8G33ohWvtZiEHT6?cluster=devnet) |

## 5. CLI wallet matrix and watch-only checks (client R16 `cli_wallet_v2`)

Driven by [devnet8/cli_devnet8.py](devnet8/cli_devnet8.py) with R16 `relayer_v2` (Registry V1 address overlay [devnet8/relayer_registry_v1.py](devnet8/relayer_registry_v1.py), R14 parallel staging, and R15 overlapped `/prepare`), `cosigner_v2`, and `keeper_v2`, using the shipped 900-slot expiry window. On each pool, wallet A (`--mode random`, `scheme = split-v1`, `note_format = v2-pin8`) deposited 300 units, sent wallet B two private transfers (100 units at fee 37, then 80 units at fee 0), and wallet B withdrew twice (30 units at fee 37, then 20 units at fee 0). Wallet A ended with 83 units and wallet B with 93 units on both pools; withdrawal destinations received exact amounts (SOL 30,000,000 and 20,000,000 lamports; SPL 30,000 and 20,000 raw units), and the relayer payout received the fee-37 fees.

Deposits: SOL 744,389 CU ([`wSPuSHDG…`](https://explorer.solana.com/tx/wSPuSHDG8ehcsyjQWJyRpPHfPU52ZEHkhYHSXdYaiCerPwLrow6w6hDbo2aytBV6ESAD9WzeyyRLPJAZhRFagRE?cluster=devnet)), bump-241 SPL 749,913 CU ([`2uQAysiL…`](https://explorer.solana.com/tx/2uQAysiLjGirjReVqDutZswX8v8L5fYaQNcaG6hX5irx4hgghCyGgfjya1nZ554U2S8iCNj2otqQ7Mx3ZV5aawpR?cluster=devnet)).

| Pool | Payment | Fee | CU (devnet) | Headroom | Proof (s) | Wall (s) | Slots used | Slots left | Settlement |
|---|---|---:|---:|---:|---:|---:|---:|---:|---|
| SOL | transfer | 37 | 1,242,683 | 57,317 | 5.90 | 21.91 | 60 | 840 | [`5Yh1Xfv6…`](https://explorer.solana.com/tx/5Yh1Xfv64CA6eCGNWYHEyNdArDqM9hSAJR9jZtJnRRa1kkm4QdVUPiMri8FjW5TrfixDMNnAcLnXmSJN4N27PhQ1?cluster=devnet) |
| SOL | transfer | 0 | 1,238,937 | 61,063 | 5.89 | 27.20 | 79 | 821 | [`D9VizQpJ…`](https://explorer.solana.com/tx/D9VizQpJTUj332NZxVV4JLmUkZntToWkGMjEsr4SiWea2B3dzXY38haarbGQscpHdfB2GN4kjgtxbngdHLi9Ku7?cluster=devnet) |
| SOL | withdrawal | 37 | 1,237,897 | 62,103 | 5.91 | 20.70 | 53 | 847 | [`5FoH8Ae9…`](https://explorer.solana.com/tx/5FoH8Ae91ZpHeVPGrHWvbCzbjAS1ehvYGY85TSYYCA7pwTiBWZEh9gv4aSK9rvBxrXY6UfQvoCc78E2VQ2rUs7L8?cluster=devnet) |
| SOL | withdrawal | 0 | 1,240,423 | 59,577 | 5.88 | 20.45 | 51 | 849 | [`5R2EVjzh…`](https://explorer.solana.com/tx/5R2EVjzhc9hQ1kFjci6SwH1rvzBefdzpJAxff9LAaSAdTnXN1SwbW9tcwYXFqQt2LeXkMtQgYFeVd6Lzd9gSEZxN?cluster=devnet) |
| SPL | transfer | 37 | 1,251,160 | 48,840 | 5.89 | 21.21 | 57 | 843 | [`42h4jfKt…`](https://explorer.solana.com/tx/42h4jfKtUEu7hp5FvH5B3V7fWJqXERr4PWMCpRQiLyg7qJZcjqhSgHwmyhJVshKgKUHvVMeyYjtewZWZLi8FJsQe?cluster=devnet) |
| SPL | transfer | 0 | 1,239,083 | 60,917 | 5.86 | 23.72 | 64 | 836 | [`4EqHwGfP…`](https://explorer.solana.com/tx/4EqHwGfPvsA59MtTDtp6iJaytjEzhkHTyT423oeibzvRx22eb4sUMniUvevetLK6uvijK3EfyJKwZoVQMGnNDHjn?cluster=devnet) |
| SPL | withdrawal | 37 | 1,263,499 | 36,501 | 5.96 | 19.23 | 48 | 852 | [`5dwBrM3k…`](https://explorer.solana.com/tx/5dwBrM3kh4QooZL6tUcWBZBoJYjVRGx3o9Y2sdar8QYKxF3hYzoFA9VgrCJgwkoFCEsr3p3SHJ4ynajWz2uQUbQi?cluster=devnet) |
| SPL | withdrawal | 0 | 1,247,760 | 52,240 | 5.86 | 20.38 | 47 | 853 | [`tQrFyXkq…`](https://explorer.solana.com/tx/tQrFyXkqrnes75BvWQRkpvpSxBJyB2mFJwvBPBp2Q9Ck5m5uiGhJ818eZ3F7zMGeSsQ29rUMiKahxe2aHoyNira?cluster=devnet) |

Peak CLI compute is 1,263,499 CU (measured on the bump-241 SPL fee-37 withdrawal, leaving 36,501 CU below 1,300,000). Every payment settled in 19.23 to 27.20 s with 821 to 853 slots remaining under the 900-slot window, and all CLI outputs passed passphrase and RPC-URL leak checks.

On both pools, wallet A exported `aspisfvk2:` and `aspisivk2:` viewing keys and initialised separate watch-only stores (`split-watch-fvk` and `split-watch-ivk`). Both watch-only stores refused `deposit`, `transfer`, and `withdraw` (exit code 1 on all six attempts per pool, vault balance unchanged), and the FVK store issued v4 `aspis1...` receiving address `k = 0`. After wallet A's spends, scanning with the watch-only FVK store recovered the exact unspent balance (`83`) and detected both spent notes by recomputing nullifiers (`spent_status = "tracked by nullifier (full viewing key)"`, `fvk_spent_notes = 2`), while the watch-only IVK store saw the incoming deposit (`300`) and reported `spent_status = "unknown (incoming viewing key)"` (`ivk_spent_notes = 0`). Restoring wallet A from its 24-word phrase reproduced the identical address, owner, unspent balance (`83`), and spent count (`2`) on both pools.

## 6. Browser wallet run and watch-only profile (client R16, headless Chromium)

Headless Chromium (`chrome-headless-shell`) drove the unmodified shipped client R16 `v2-browser-wallet/web` assets with the pinned production WebAssembly bundle (`v2_browser_wallet_bg.wasm`, 2,408,452 bytes, SHA-256 `9c6a12bc578bd7e1f4b0275a418ea1ff1f8b3a56a962e31b384be49019801231`, SRI `sha256-nGoSvFeL1+H0sCdaQY6h/x+LOlapYuMbOEvkkBmAEjE=`) against `demo_server_v2.py` and `relayer_v2` on both devnet pools, in phrase mode with 8-thread SharedArrayBuffer proving and `largest` coin selection. Every payment settled on the first attempt in 10.68 to 17.96 s with 837 to 866 slots remaining.

| Phase | Operation | Fee | Amount | CU (devnet) | Slots left | Proof (s) | Step (s) | Settlement |
|---|---|---:|---:|---:|---:|---:|---:|---|
| `sol37` | `shield_sol` | - | 0.3 | 748,870 | - | - | 5.88 | [`STBceeZN…`](https://explorer.solana.com/tx/STBceeZNynwkfV9fHCW2t6u9uV879d8EP2mdL8MyTGfuQnjUdjMtn2E6zdZvH3m1vREyWtcbKEJBktGr9ppkRK8?cluster=devnet) |
| `sol37` | `transfer_sol_fee37` | 37 | 0.1 | 1,240,658 | 854 | 4.17 | 13.03 | [`eHb7x4mv…`](https://explorer.solana.com/tx/eHb7x4mvNzJQYYzTPPWgTUuVSMxhCyCPM17hSrVRc9Y7D9sh8h5GWTSNqnVTrQhkzKfiyUCYrrGZoLNryJAkiSt?cluster=devnet) |
| `sol37` | `withdraw_sol_fee37` | 37 | 0.05 | 1,245,515 | 864 | 3.74 | 10.99 | [`5BBAtyUo…`](https://explorer.solana.com/tx/5BBAtyUoxZV9B361bLE4phhYLfouPQFiNgXsdPJypQmQHksGC7Wf1mr2U8hQgYgi72UqY1zTf5UsUf6MSxTrCXVk?cluster=devnet) |
| `sol0` | `shield_sol_2` | - | 0.1 | 742,916 | - | - | 6.02 | [`2DbBHJRj…`](https://explorer.solana.com/tx/2DbBHJRjPXS9dwe91b6CwrHEj1LpiGKmAfbsKhmRwZtsvgFEagoFKPdR1KpLZ2H68RuzQsRuqMPrueYdTHZBT1nd?cluster=devnet) |
| `sol0` | `transfer_sol_fee0` | 0 | 0.02 | 1,242,388 | 862 | 4.02 | 11.22 | [`Pvnu6LHs…`](https://explorer.solana.com/tx/Pvnu6LHsooVHwLHyyi93ckV8KuQxc2ASFGtGGTd5wibGPXR3FochXqCdXVZbZ3G5YUgLVYe4uTnMY7QSwagu9HW?cluster=devnet) |
| `sol0` | `withdraw_sol_fee0` | 0 | 0.03 | 1,241,528 | 865 | 3.81 | 10.91 | [`5wP6D3v3…`](https://explorer.solana.com/tx/5wP6D3v34MSvgyGDrFx5GGxbg96hmH46VdXypHkjUBxgnrrEVww9CJprshhCfYfx1CnyhZ1r5atTHXKnQWqHuLeZ?cluster=devnet) |
| `spl37` | `shield_spl` | - | 1 | 749,837 | - | - | 7.90 | [`43719iFA…`](https://explorer.solana.com/tx/43719iFAWwo1KmqjP1hEB93mQAkrr6poERoe27DA4w7EQeRvzL96x5GXgCCKYd5KQoUjTbkZUy5M2p8nPQij8fGp?cluster=devnet) |
| `spl37` | `transfer_spl_fee37` | 37 | 0.3 | 1,254,330 | 851 | 4.07 | 13.29 | [`3BSkmHVw…`](https://explorer.solana.com/tx/3BSkmHVw6HdeHLVq7JpKZrsH9pewjE6YEibZtuLYTXhGzELeLT3Ahmmp3dV56ejaTgV8n9L9dDeVSBzQSMXtjeya?cluster=devnet) |
| `spl37` | `withdraw_spl_fee37` | 37 | 0.2 | 1,255,824 | 865 | 3.69 | 10.68 | [`2NBN3oAY…`](https://explorer.solana.com/tx/2NBN3oAY2Szn1t668uYduPCUjd1tGZYdNcLMmzikHiZHLHW7gXUqaV7pXD2EA4J41YnTvdKRJgCs75K9ezvwN3rR?cluster=devnet) |
| `spl0` | `withdraw_spl_fee0` | 0 | 0.1 | 1,248,904 | 837 | 4.02 | 17.96 | [`4fLni85B…`](https://explorer.solana.com/tx/4fLni85Bhi19vbmTBeizvVuekHNvprBxhX1ekfmooin9MoMBJNtJUusXV9oemuoZ9CK2PhBfZpwqZC83Ci6uuXsu?cluster=devnet) |
| `drain_sol` | `drain_sol_fee0` | 0 | 0.076 | 1,237,727 | 848 | 4.27 | 14.48 | [`voDZHhp4…`](https://explorer.solana.com/tx/voDZHhp4BKEPxRu6VEFPmFmw32i781gTFpMEoyLv2Zrvp79zYYkBezJJ9t4rNCSaXQxkYt9bj8NSmwPY1LXuRrs?cluster=devnet) |
| `drain_sol` | `drain_sol_fee0` | 0 | 0.050 | 1,242,709 | 866 | 3.68 | 10.69 | [`sCPi6DWV…`](https://explorer.solana.com/tx/sCPi6DWVZdS4qWEWt49up1mLxT5en3GHtYygu8DV4yXPLktMZRvaoVj2m3YxkKBXW9jPmEhNb1CZTnqrxLdNnJu?cluster=devnet) |
| `drain_spl` | `drain_spl_fee0` | 0 | 0.326 | 1,248,062 | 855 | 4.07 | 13.39 | [`5fKG4E3T…`](https://explorer.solana.com/tx/5fKG4E3TpKnx1THhJPAnfW4jaojny8JF72vCKCYvfQea6XVXajgUc7bpJBe1N4wtz1XUAUbopzLNxUiQUvpd5W5L?cluster=devnet) |

Peak browser compute is 1,255,824 CU (measured on the bump-241 SPL fee-37 withdrawal, leaving 44,176 CU below 1,300,000). After `sol0`, a fresh Chromium profile restored the SOL wallet from the 24-word phrase in 58.66 s and matched both accounts exactly: account 0 held `[76, 50]` and account 1 held `[100, 20]` (`main_match = true`, `wallet2_match = true`, `dupnf_warning_hidden = true`, verified independently by [devnet8/evidence/browser/rescan_expected.json](devnet8/evidence/browser/rescan_expected.json)). Both `drain_sol` (0.076 and 0.050 SOL) and `drain_spl` (0.326 SPL) emptied account 0 completely, and a fresh-profile `scan_spl` (60.16 s connect and sync, 4.01 s wallet-2 scan) confirmed account 0 empty and account 1 holding `[300]` (`You received 0.300 SPL`).

### Watch-only `aspisfvk2:` browser profiles (measured)

During `sol37` and `spl37`, account 0 exported its `aspisfvk2:` full viewing key via `#export-fvk`. After `sol0` and `spl0` respectively, fresh Chromium profiles opened each `aspisfvk2:` viewing key in watch-only mode (`keymode=watch`) and synced from chain with zero page exceptions ([watch_fvk.json](devnet8/evidence/browser/watch_fvk.json), [watch_fvk_spl.json](devnet8/evidence/browser/watch_fvk_spl.json)).

| Pool | Sync (s) | Unspent notes recovered | Spent notes detected by nullifier | Issued v4 address (`k=0`, 2,024 chars) | `#open-shield` / `#open-send` hidden | Spend attempts (`deposit`, `payment`, `withdrawal`) | Vault unchanged |
|---|---:|---|---|---|---|---|---|
| SOL | 52.16 | `[76, 50]` (exact match) | `[300, 163, 100, 80]` (4 notes) | `aspis1qn3t27nzd3…` | `true` / `true` | All 3 rejected (`watch-only wallet cannot spend`) | `true` |
| SPL | 56.66 | `[326]` (exact match) | `[1000, 663, 426]` (3 notes) | `aspis1qnfw0nm6u9…` | `true` / `true` | All 3 rejected (`watch-only wallet cannot spend`) | `true` |

## 7. On-chain metadata (Program Metadata program)

The two newly deployed programs (V2-PIN-8 Verifier and Pool) received canonical `security` metadata accounts at `ProgM6JCCvbYkfKqJYHePx4xxSUSqJp7rh8Lyv7nk7S`, written with the upgrade authority via `@solana-program/program-metadata` 0.11.2 (`name`, `project_url`, `source_code` pointing at the main branch, `contacts` with the security contact on-chain only and repository link, `policy`, and `preferred_languages` `en`), matching the existing metadata accounts on the reused Registry and Upload programs. The JSON source files stay outside this repository. All four metadata accounts were fetched back and matched the written JSON ([devnet8/evidence/metadata_accounts.json](devnet8/evidence/metadata_accounts.json)), and re-dumping all four program ELFs confirmed zero byte changes.

| Program | Program ID | Metadata account | Size (bytes) | Rent (lamports) |
|---|---|---|---:|---:|
| Aspis V2 Verifier | `3MJiNSrfGXXoNSFFgeF7J8pcgiZgvpjss1V6UCStXSRP` | `A5jExKoF8idxqyNMonR2JVR8xoHpizqCSUR5ZW8DwAPd` | 278 | 1,045,450 |
| Aspis V2 Pool | `2gS83ZcntP51dwmzgeH4Eac68dV8RsczvpHMkWbW2YWN` | `DdTXWYa7ugSxN1f6Y3EMhTCQnUr7Hrp2iwRnyPQESkj5` | 277 | 1,042,875 |
| Aspis V2 Registry (reused) | `7DSdKPaWmRvboYB1ZjapREFtErRNbkbswGTCf4LFJfip` | `FHuyhaD6JJdoxHsFb1tmzNTe5vnzDHonjFbdTnvdTYwK` | 279 | 1,048,025 |
| Aspis V2 Upload (reused) | `6PYiup2nQ8CoYtRSYwzev4YX2t1n9ZY3wXEC7VYZx7Kk` | `EkdWMpKR2J6CVB2qZ5SGXTJpJpxDnfjWuCd4GV4FwkYd` | 277 | 1,042,875 |

## 8. Superseded V2-PIN-7 devnet programs closed

After copying the DEVNET7 rent ledger to a separate file and keeping all key files intact, `ops/recover.py --allow-devnet --close-programs` closed the two superseded upgradeable V2-PIN-7 programs no longer needed (the PIN-7 Verifier and PIN-7 Pool) while leaving the reused Registry and Upload programs open and executable. Closing both programs returned 3,332,127,550 lamports (3.332128 SOL) net to the devnet payer (3,332,137,550 lamports of ProgramData rent less 10,000 lamports in transaction fees). The two 36-byte program shells (844,600 lamports) remain on chain under Loader V3 rules.

| Program | Closed PIN-7 ID | ProgramData returned net (lamports) | Close transaction |
|---|---|---:|---|
| Verifier | `nGUzAoXos9Vg7z8JaRkGDq6wqSMv7eruqNW663QxECB` | 2,523,878,675 | [`5LF8Y5o8…`](https://explorer.solana.com/tx/5LF8Y5o8PNPhC6vGcewq1o4FFVbk19NrwyBySCYRxTNMTm1FDmwfjw8MxXU3Q66xUhzo8UDLujGiLz5VJHyJ4nat?cluster=devnet) |
| Pool | `9oq7vKJJb99h8Q1mbLa65CY2pdAi4rF1PyhDZM6EjmZY` | 808,248,875 | [`mpW43xDR…`](https://explorer.solana.com/tx/mpW43xDRP9vGXbajM7bkRjJRGWpx2HwzCYxiGacGhQit99tXdGTnQNkvYu9336KJxCJmxn9jDHAESmnmrekfhFy?cluster=devnet) |

## 9. SOL spent and recovered

All balances are finalised lamports measured on devnet or derived by subtraction ([devnet8/evidence/final_audit.json](devnet8/evidence/final_audit.json)).

| Item | Lamports | SOL |
|---|---:|---:|
| Payer before PIN-8 (measured) | 10,873,531,247 | 10.873531 |
| Payer after final sweep, metadata, and PIN-7 close (measured) | 10,137,639,697 | 10.137640 |
| Returned by closing superseded V2-PIN-7 Verifier and Pool (measured, section 8) | 3,332,127,550 | 3.332128 |
| Net cost of PIN-8 deployment and all runs (derived) | 4,068,019,100 | 4.068019 |
| of which locked in the two newly deployed upgradeable PIN-8 programs (measured) | 3,345,527,550 | 3.345528 |
| of which two new on-chain security metadata accounts (measured) | 2,088,325 | 0.002088 |
| of which pool PDAs, registry accounts, checkpoints 0 and 1, SPL mint (helper run, measured) | 275,749,025 | 0.275749 |
| of which SOL vault principal left in pool (`406,329,600` minus `329,600` rent, measured) | 406,000,000 | 0.406000 |
| residual: transaction fees, CLI and browser markers and checkpoints (derived) | 38,654,200 | 0.038654 |

All CLI and browser throwaway keys were swept back to the devnet payer and all temporary SPL token accounts were burned and closed. Post-run program-account queries confirmed zero open deploy buffers, zero open staging accounts on Upload and Verifier, all four PIN-8 programs executable, and eight accounts on the shared Registry (four from PIN-7 and four from PIN-8).

## 10. Reproduction and provenance

Branch `v2-128-devnet8`, base Rust commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc`, V2-PIN-8 source check `bash docs/v2-128/pin_check24.sh .`. Scripts under `docs/v2-128/devnet8/`: `rpc_throttle8.py`, `relayer_registry_v1.py`, `patch_harness_mode12.py`, `v2_devnet8_helper.rs`, `run_devnet8.py`, `make_ids8.py`, `cli_devnet8.py`, `devnet_prepare8.py`, `devnet_browser_run8.py`, `devnet_sweep8.py`, plus `grind_mint_bump241.py`, `cli_expiry_measure.py`, and `rescan_expected.py` from `docs/v2-128/devnet7/`. All build and runtime commands ran on `BUILD_HOST` in capped systemd scopes with `MemorySwapMax=0` (`MemoryHigh=6G/MemoryMax=8G` for Rust, SBF, helper, CLI, and recovery; `8G/10G` for headless Chromium; `-j 2`). Build target directories, scratch source copies, and temporary browser profiles on `BUILD_HOST` were deleted after completion; keys, ELFs, binaries, ledgers, and evidence remain.
