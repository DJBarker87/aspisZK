# Aspis V2-PIN-5 deployment and payment matrix on Solana devnet

On 22 December 2026 we built all four Aspis V2-PIN-5 sBPFv3 programs from the pinned Option B3 source tree on `BUILD_HOST`, confirmed that every canonical ELF SHA-256 matched the recorded pin values bit for bit, rehearsed the complete deployment and payment flow on a local Agave `4.4.2` validator, and executed the full eight-payment matrix and twelve on-chain negative tests on Solana devnet (`solana-core 4.5.0`) through the public endpoint `https://api.devnet.solana.com`. All four programs remain deployed as upgradeable Loader V3 deployments with the devnet payer holding upgrade authority, and both pools, both frozen Registry V1 accounts, both vaults, and all eight spent nullifier markers remain on-chain for public inspection. Every settlement transaction verified the `65,372`-byte proof and settled the pool state transition inside one Transaction V1 transaction under the `1,299,999`-CU limit, reaching a measured peak of `1,263,744` CU on the fee-37 SPL withdrawal (`36,256` CU below `1,300,000` CU, and `1,138` CU above the corresponding LiteSVM benchmark). All twelve negative transactions submitted with `skipPreflight = true` failed on-chain without modifying any protected account.

Target not yet established. Completing the Aspis V2 contract of more than `128` bits of classical attack-work security without grinding inside `1,300,000` CU per single-transaction verification and settlement still requires re-proving verifier, prover, and Pool refinement against the `V2-PIN-5` Aeneas extractions, regenerating the `213`-active-row Lean rank certificates and porting the invalidated proof packages listed in [V2-PIN-5.md](V2-PIN-5.md), replacing `NoEmptyCommitment` with witnessed-child `PairLeafCR` and `PairLeafZeroPreimage`, proving a multi-submission campaign soundness bound over shared hash logs, and proving correspondence across the SBF compiler and Solana runtime.

All figures below are measured from the compiler, local Agave `4.4.2` validator, or live Solana devnet RPC responses unless explicitly marked otherwise.

## 1. Programs, ELF hashes, and pool accounts

Before compiling the ID-bound verifier for deployment, we rebuilt all four sBPFv3 binaries cleanly from the verified `V2-PIN-5` source tree (`pin5-sources.sha256` `11/11` OK; `pin_check5.sh` `38/38` PASS) using `cargo-build-sbf 2.3.0` (`--tools-version v1.57 --arch v3 --offline --locked -j 3`) inside `MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0` scopes with zero swap. Each canonical binary matched its pinned hash identically: `aspis_r1_cost_probe_program.so` (`722567136051d4bf63a3b7e9cb0c4b372953b36a008c7553b29c7050df8f3a19`, `1,761,064` bytes, `49.28` s, `637,112` KiB peak RSS), `aspis_pool.so` (`48502802b3051d76cdd08fbdfe09f8b60b3e3608550210ca6843060d634d7765`, `505,272` bytes, `26.12` s, `640,320` KiB peak RSS), `aspis_registry.so` (`c032727193ee26424699825bb58fed11d8effa20329a7e8d4ceda112c5f9d9a3`, `182,736` bytes, `1.11` s, `194,864` KiB peak RSS), and `aspis_upload.so` (`aea11f3ed74f50e4047b650ae880266ccd316df31057a4edcbb67a9e8b23f08c`, `22,152` bytes, `0.49` s, `165,540` KiB peak RSS). Because `r1_pool_adapter_w24.rs` binds `ASPIS_R1_POOL_PROGRAM_ID` and `ASPIS_R1_REGISTRY_PROGRAM_ID` at compile time through `option_env!`, we then rebuilt the verifier with the fresh devnet Pool and Registry IDs (`1.59` s incremental, `215,884` KiB peak RSS, zero swap), producing an ID-bound `1,761,064`-byte ELF (`99c17c09f9978f041f5b4127c73822293c29ec8fbf57059a2ee6c4e3a5273702`) whose binary bytes we checked contain both deployed 32-byte IDs.

Every program was deployed with `--max-len` equal to its exact ELF length via `ops/deploy_v2.py --allow-devnet --no-finalise-verifier --no-finalise-registry --no-finalise-upload`. None of the four Loader V3 programs was finalised as immutable, and Registry `FreezeV2` was never invoked. Instead, both pools selected the Registry V1 branch (`POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_REGISTRY` set and `POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_DEPLOYMENT` clear), freezing only the `128`-byte Registry V1 PDA (`ASRG\x02`) after `Initialize`, `ScheduleProfile`, `Activate`, and `Freeze` using governance authority `7kGGVsJ5QLG8Trs5KPrBU9oGJcnN35skv2B5Vzt2AJuV`. The payer and upgrade authority for all four programs is `CVZJcAv97von8njTJSyLVQ9X33NAKQYbEXFKnAYvst9t`.

| Program | Program ID | ProgramData Address | ELF Bytes | Deployed SHA-256 | Slot | Upgrade Authority |
|---|---|---|---:|---|---:|---|
| `aspis_registry` | `9YrmdX14pTYVCmdTbnFEF9bSpABYod2JNZ1Zo3RcijyP` | `2Gs1UJLhVDVYqUMGjjXwNdZo6KnZnwazZLKFPenyaxoM` | `182,736` | `c032727193ee26424699825bb58fed11d8effa20329a7e8d4ceda112c5f9d9a3` | `535933888` | `CVZJcAv97von8njTJSyLVQ9X33NAKQYbEXFKnAYvst9t` |
| `aspis_upload` | `DvVHkSfvYg8URQGEF8mhowRU22DVQNgJbD7LtCbQXC9y` | `7KEvKrzkWPeSo9CoPVYgwGR2Bn8PqR43Wd7YjNWu7UA5` | `22,152` | `aea11f3ed74f50e4047b650ae880266ccd316df31057a4edcbb67a9e8b23f08c` | `535933959` | `CVZJcAv97von8njTJSyLVQ9X33NAKQYbEXFKnAYvst9t` |
| `aspis_pool` | `E8BrFNn5eYHaBY7z78u8MBpS7ow3XKtQ3jkSu5AzEC2e` | `7NEjacTgLwRikMrrGenHCFWjzPAmGrtdaxGDfxqSyiLX` | `505,272` | `48502802b3051d76cdd08fbdfe09f8b60b3e3608550210ca6843060d634d7765` | `535934084` | `CVZJcAv97von8njTJSyLVQ9X33NAKQYbEXFKnAYvst9t` |
| `aspis_r1_cost_probe_program` | `GqLmXAwZ8zkGCYdp1uWcoqwzphaZQnYQC9Rc7qLPtSfp` | `4mzG2dK8TTWaRKHh34UzJ49k1CHJ4Jd2qX5NyYKXm118` | `1,761,064` | `99c17c09f9978f041f5b4127c73822293c29ec8fbf57059a2ee6c4e3a5273702` (canonical `722567136051d4bf63a3b7e9cb0c4b372953b36a008c7553b29c7050df8f3a19`) | `535934224` | `CVZJcAv97von8njTJSyLVQ9X33NAKQYbEXFKnAYvst9t` |

The deployed pool state and Registry V1 accounts sit at the following addresses:

| Pool | Mint | Master (`ASM8`) | Vault | Registry V1 (`ASRG\x02`) | Entry V1 (`ASRE\x02`) | Checkpoint 0 |
|---|---|---|---|---|---|---|
| SPL (`asset_id = 77`) | `EQHwpRHhEw16V2BVHvnTXHFKcYyPzJEr5dcyJKgxMkuF` | `Hx3fbS6VxZkBVDAM8C9mwAX12HdUfAjSzxvh62p7mfnk` | `4MtNB7N8sYzER8F4MmMEDEqkG47znE1KQzpNgX6Nxwx6` | `79Xj8EsLETeYr3aZj8Mr9kMEGesSC7RNKPzaz5QbG2hM` | `9ijQGpNGVn29P3xZQKX82EWrKXPoQv8Yzetd6RG68yxh` | `HTMgPoGj7j12X8mcZDZ5pfdJp9BoCtuh1ifnkA6oJPEF` |
| SOL (`asset_id = 1`) | native | `3t9v6MfmtD2f5PQw3C2MzxKPUtd5reKB4z3omKAQC2s4` | `F4xcySdkfrvvmC9iKnKSAEKmDCF6jcWKsFG2q3HiFeYG` | `JC2sDDgHsHk5pYx53UvrUsUbbCFEuSVTTBNWmh1uf5VN` | `E5imWYM3SJ1X5c9EbeoHfZyNaMJ1tkSytBrKQNHF8D3T` | `7c2ca3AuzMwgUx7Pz2MKv29bFinYcY8UhUT5A5bMqgYf` |

Pool initialisation (`AS2I`) consumed `117,318` CU on SPL (`3VEtbRS7xcg98251xXbjmCWq9D3zaobWpDHqtXk3MtT87szeNMoSJ58W8phmfubQhh14BSQfx3xRpfYjZvjp9Vib`) and `96,086` CU on SOL (`3FhxsPY9AJMW52DAV5R1atNAygTynZN4G2GbLXxKqqtGTQA3j8mFTTixMF7qLFT7kJrikXA4F2aqv3ri2VvwiDJT`). Registry V1 `Initialize`, `ScheduleProfile`, `Activate`, and `Freeze` consumed `10,739`, `16,549`, `12,592`, and `7,146` CU on SPL and `7,739`, `10,549`, `6,592`, and `4,146` CU on SOL. Eight `AS2D` v2 deposits per pool (four `50`-unit spendable notes in lanes `0`–`3` and four `1`-unit lane-provisioning notes in lanes `4`–`7`, with a `32`-byte encrypted payload on lane `0`) populated every lane's root-history page `0`, peaking at `753,573` CU on SPL and `746,049` CU on SOL. Checkpoint `0` (`AS2C`) consumed `266,982` CU on SPL and `271,466` CU on SOL.

## 2. Eight-payment matrix on devnet versus LiteSVM

Each of the eight payments generated a fresh `65,372`-byte `V2-PIN-5` proof (`4.58`–`5.18` s on `BUILD_HOST` with a random `32`-byte seed from Python's `secrets`), staged `66,220` bytes (`848`-byte `ASUP` header plus proof) through `1` account-creation transaction and `18` sequential `aspis-upload` write transactions (`19` staging transactions per payment, `38.4`–`42.8` s through the rate-limited public endpoint with `0.25` s minimum RPC spacing and exponential HTTP `429` backoff), and settled verification and pool state transition in one Transaction V1 transaction (`cu_limit = 1,299,999`). Every settlement returned the exact `888`-byte `ASR24V01` binding digest expected by the helper, produced the exact expected vault, destination, and fee-payout deltas (`1,000` raw units per SPL pool unit; `1,000,000` lamports per SOL pool unit), and wrote a `48`-byte `ASNF24V1` deterministic `create_with_seed` nullifier marker. Staging and `vcheck` accounts were closed immediately after each case to keep transient rent low.

| Case | Proof B | Staging txs / s | Tx B | Devnet CU | LiteSVM CU (`v2_pin5_lifecycle_matrix`) | Delta (devnet − LiteSVM) | Headroom below `1,300,000` | Signature |
|---|---:|---:|---:|---:|---:|---:|---:|---|
| `SPL-transfer-fee0` | `65,372` | `19` / `41.18` | `1,461` | `1,242,618` | `1,243,327` | `-709` | `57,382` | `2xhtBUGbNgEuW1ZzVY9goSckP4ARNKT9zHNovtmjMefsSRYoLEKvKxSePMKyhn21DgLJPXoFppCt8WDehRSmBmJM` |
| `SPL-transfer-fee37` | `65,372` | `19` / `39.46` | `1,626` | `1,251,278` | `1,254,475` | `-3,197` | `48,722` | `5a8aEvosHPFphJ2QeQw4uLNHZsh4ZwnjJn3BsBCHiQEc7WhMCRnTWPsGK1hLaB4YNfgW1HevX29i6bcMpj6oCPrc` |
| `SPL-withdrawal-fee0` | `65,372` | `19` / `39.46` | `1,626` | `1,252,374` | `1,254,409` | `-2,035` | `47,626` | `2MWGRpxkr3VTKTZ7wDFWsBE5xfwuMqm3vj1r16SUrXpSYRobohErvtvwGboaoakZ7rjHYWf5mqwUcjTa4FQiqB6F` |
| `SPL-withdrawal-fee37` | `65,372` | `19` / `38.42` | `1,659` | **`1,263,744`** | `1,262,606` | `+1,138` | **`36,256`** | `563ssHMxc6xg9BPyJfHh8DLGygKSHkGfZoN6zbbgab8JPYBpPx1mVx5WEwZzaM9mt927u4vRzGS84dRYhXNPgkDt` |
| `SOL-transfer-fee0` | `65,372` | `19` / `40.03` | `1,461` | `1,235,273` | `1,241,375` | `-6,102` | `64,727` | `rKAxcFQkTWrto9diXR7DAC6sf51C4Rzuw5Y37ahHhArhXKjdznw9YxsHSitmwEeZz1omuP29vTAqJ47JrvYvP4g` |
| `SOL-transfer-fee37` | `65,372` | `19` / `39.71` | `1,527` | `1,239,565` | `1,244,041` | `-4,476` | `60,435` | `Ve9Mds5ErHkvYS2gETnkwmKjHXy7mh6d4qbxf7WXtKn7WkNSdjS7jMZTdqh24AAr5onzD1TZmESkveNTF4YURU1` |
| `SOL-withdrawal-fee0` | `65,372` | `19` / `42.77` | `1,527` | `1,238,499` | `1,243,798` | `-5,299` | `61,501` | `5KvCdGYftGCfdyR4Dbuk9m4sDYTx4J54ZYRDh1a5VroU9GYDJMzYU3qPheGspLs5dtTZQfqsJQEAqnUuwy9GY8FS` |
| `SOL-withdrawal-fee37` | `65,372` | `19` / `38.80` | `1,560` | `1,237,236` | `1,241,679` | `-4,443` | `62,764` | `B1Sw6rg7CDwb3dmVrjfhzoQXHhLxoRQiyMeCcusUfcD2VvDih2TgioJJCnCCVsdXYsqZgSBGm5Gj27iPwVVpZii` |

Seven of the eight payments consumed between `709` and `6,102` CU fewer than the LiteSVM `v2_pin5_lifecycle_matrix` benchmark, which executes the Registry V2 immutable-deployment branch rather than the smaller Registry V1 branch used here. `SPL-withdrawal-fee37` came in `1,138` CU above LiteSVM because distinct public statements produce distinct Fiat-Shamir query index sets and therefore different numbers of batched Merkle parent `sol_sha256` calls. In the local Agave `4.4.2` rehearsal (`run5`, `102.59` s, `local_rehearsal_evidence.json`), peak CU was `1,252,573` on `SPL-withdrawal-fee37` (`47,427` CU headroom).

## 3. On-chain negative rejections (`skipPreflight = true`)

All twelve negative transactions were submitted with `skipPreflight = true` so devnet processed and recorded each failure on-chain, and every case verified byte-exact preservation of the nine protected accounts (master, checkpoint, lane, root-history page `0`, nullifier marker, vault, destination, wrong destination, and fee payout).

| Case | Kind | Error | CU | Slot | State Unchanged | Signature |
|---|---|---|---:|---:|---|---|
| `SPL-transfer-fee0` | `replay` | `Custom(1095966758)` (`0x41532026`) | `19,103` | `535935386` | yes | `2XvsWKkJvsnoSeqVrBBmNH2Y9sumucpqMDkSBsxqkma7SDZaUmehEz9WESuP5bwmZEf2SF8rJtJHgqSJKLtyUonA` |
| `SPL-transfer-fee37` | `replay` | `Custom(1095966758)` (`0x41532026`) | `26,575` | `535935632` | yes | `kzfgRNhGDn75E72a9xMz5ex2x6r4x1ES7FG3JDqkimNW4LiWHT1Lxdb6d9usA7X1jtW1gCbW3DZR94gdcAZsvFy` |
| `SPL-withdrawal-fee0` | `replay` | `Custom(1095966758)` (`0x41532026`) | `26,212` | `535935875` | yes | `S2dZke6FmcbuVxZMtNXHuSXHbwgZ5khwVs4iCjqQP9DDhEzdztXVnGjQbowudpgoXUdegLzWbwP6GgZa4BYJihR` |
| `SPL-withdrawal-fee37` | `wrong_destination` | `Custom(1095966770)` (`0x41532032`) | `21,947` | `535936096` | yes | `5NWc4R7XdjtnWapctf8UvNzv1zLZg5Hg74Jn9on44Zmr8g8ppTyka8MRr9XSF4p1PMh7sF4eQ7ASzJ5ZZ5UQezbr` |
| `SPL-withdrawal-fee37` | `altered_proof` | `InvalidInstructionData` | `1,179,337` | `535936132` | yes | `3wXarUA9usTqwjn5o58xqYeNLimaWRkG5s7ExeTtwKaPEac4bFbn6Raw16JgVbLN9gunXYcuzamRENyydjBnLnrB` |
| `SPL-withdrawal-fee37` | `replay` | `Custom(1095966758)` (`0x41532026`) | `32,496` | `535936182` | yes | `76LV4nQFppHiB3HynaRzpBGokHDA2iPdvYbQTKUTRrXNyQYgVxjoUxcxrvCkCRpLNthzbuH3x5tFHxrGHhqptTR` |
| `SOL-transfer-fee0` | `replay` | `Custom(1095966758)` (`0x41532026`) | `19,119` | `535936430` | yes | `337M1i1zejw6i7CyoWnywj7nXGtpPFiKF4D4sKe6eEufepohqsqzdFbgKwnjgW6MWQKpvsVQDYgwBJuMxda2x1Ay` |
| `SOL-transfer-fee37` | `replay` | `Custom(1095966758)` (`0x41532026`) | `21,864` | `535936676` | yes | `4Wh8z7z6gFWsFXCB5imVzy4MPdKj6KRhkYE8bcnoJPkapikgFkdE17d7G3vQMokitLtAUjwi4EgNPjwKpTLgkZeX` |
| `SOL-withdrawal-fee0` | `replay` | `Custom(1095966758)` (`0x41532026`) | `21,762` | `535936935` | yes | `5Wqjp6GpuQnGFvSgsk89LQRnfszWhCfrahaxtrFX6MUA4psx6MXniJdh7vFF7zHmJ3Bi6ppceUsovzxdm9Zfzb9f` |
| `SOL-withdrawal-fee37` | `wrong_destination` | `Custom(1095966770)` (`0x41532032`) | `20,507` | `535937178` | yes | `ykGjkkR2gLc5D8QQDmeX3qwKCCa7HCbS8iyAaVmrNqtrUFx2C1Wnvueqv3gUYP32Zmmi3BQDGUCAXEmXTdRKAsd` |
| `SOL-withdrawal-fee37` | `altered_proof` | `InvalidInstructionData` | `1,159,389` | `535937215` | yes | `4cbbo5VhGXksTfTpzzs5MnqkpUSJ8sTJSYEimA7xkCSNdc7KpPkFChkGtKJWKNQeMuGKNvztLQvRKLMAVhL4CMZi` |
| `SOL-withdrawal-fee37` | `replay` | `Custom(1095966758)` (`0x41532026`) | `24,489` | `535937268` | yes | `41VBh97M4LtVizKiA1f9S3AFeNLs6Vdu1t9LCiacTQv8bEchJarDYJSEtDWz2SGxqcqTnvhC9rR7Me9WEsq6kyYT` |

## 4. Authority verification and lamport ledger

After freezing both Registry V1 PDAs, `ops/authorities.py --registry-v1 --allow-upgradeable --require-pool-authority CVZJcAv97von8njTJSyLVQ9X33NAKQYbEXFKnAYvst9t --require-all-upgrade-authority CVZJcAv97von8njTJSyLVQ9X33NAKQYbEXFKnAYvst9t` wrote and re-verified snapshots for SPL (slot `535934968`, [devnet5/authorities_spl.json](devnet5/authorities_spl.json)) and SOL (slot `535934971`, [devnet5/authorities_sol.json](devnet5/authorities_sol.json)). Both snapshots confirmed `upgradeAuthority = CVZJcAv97von8njTJSyLVQ9X33NAKQYbEXFKnAYvst9t` across all four Loader V3 programs, exact on-chain ProgramData SHA-256 hashes, frozen Registry V1 PDAs (`authority = null`), `statement_version = 2`, `policy_binding = 07...07`, `profile_binding = db47c8a2...`, and `release_binding = 847c81e2...`.

Following the eight-payment matrix, `ops/recover.py --allow-devnet` (invoked without `--close-programs`) burned remaining test SPL balances, closed all four test SPL token accounts (`4 × 754,475 = 3,017,900` lamports recovered), swept all three throwaway test SOL accounts (`22,000,000 + 2,000,000 + 76,000,000 = 100,000,000` lamports recovered, including `94,000,000` lamports withdrawn and fee-paid from the SOL vault), and confirmed zero open deploy buffers remained. All four upgradeable programs, both pools, and both vaults remain deployed. Every lamport reconciles exactly at devnet's live rent rate of `2,575` lamports per byte (`329,600` lamports for `0` bytes; `754,475` lamports for `165` bytes):

| Line item | Lamports | SOL | Status |
|---|---:|---:|---|
| Payer starting balance | `17,596,376,206` | `17.596376` | Measured before deploy |
| Payer balance after deploying 4 upgradeable programs | `11,211,584,656` | `11.211585` | Measured after deploy |
| Payer balance before `ops/recover.py` | `10,728,070,981` | `10.728071` | Measured after matrix |
| Returned during `ops/recover.py` (net of recovery fees) | `+102,917,900` | `+0.102918` | Closed 4 SPL + swept 3 SOL accounts |
| Payer ending balance (confirmed on-chain) | `10,830,988,881` | `10.830989` | Measured after recovery |
| **Total net deployed/spent** (`start − end`) | **`6,765,387,325`** | **`6.765387`** | Exact reconciliation |
| `aspis_registry` (`36` B + `182,736` B ProgramData) | `471,412,975` | `0.471413` | Open upgradeable (`470,990,675` recoverable) |
| `aspis_upload` (`36` B + `22,152` B ProgramData) | `57,909,175` | `0.057909` | Open upgradeable (`57,486,875` recoverable) |
| `aspis_pool` (`36` B + `505,272` B ProgramData) | `1,301,943,175` | `1.301943` | Open upgradeable (`1,301,520,875` recoverable) |
| `aspis_r1_cost_probe_program` (`36` B + `1,761,064` B ProgramData) | `4,535,607,575` | `4.535608` | Open upgradeable (`4,535,185,275` recoverable) |
| Unrecoverable PDAs and test SPL mint | `274,904,425` | `0.274904` | Masters, lanes, pages, checkpoints, registries, markers, mint |
| Unwithdrawn native SOL vault principal (`204M − 94M`) | `110,000,000` | `0.110000` | Held in `F4xcySdkfrvvmC9iKnKSAEKmDCF6jcWKsFG2q3HiFeYG` |
| Total transaction fees (`2,722` signatures × `5,000`) | `13,610,000` | `0.013610` | `0` unexplained lamports |

Running `ops/recover.py --close-programs` in the future would recover `6,365,183,700` lamports (`6.365184` SOL) from the four ProgramData accounts, leaving the four `36`-byte Loader V3 program shells (`1,689,200` lamports) on-chain.

## 5. Where this comes from

All tooling and redacted evidence live on branch `v2-128-devnet5` under `docs/v2-128/devnet5/` (`run_devnet5.py`, `v2_devnet5_helper.rs`, `devnet5_evidence.json`, `local_rehearsal_evidence.json`, `authorities_spl.json`, and `authorities_sol.json`) alongside the extended `docs/v2-128/ops/authorities.py` (`--registry-v1` and `--require-all-upgrade-authority`) and `docs/v2-128/ops/recover.py` (HTTP `429` retry backoff). The initial devnet launch halted after deploying all four programs and creating the SPL mint because `solana transfer` omitted `--fee-payer`; adding `--fee-payer` and resuming with `--skip-deploy --resume-existing-assets` completed the run without redeploying any program. Temporary build outputs (`sbf-target/`, `harness-target/`, `source/stage/`, and local validator ledgers) on `BUILD_HOST` were removed after collecting evidence while preserving all key files at mode `0600` inside a `0700` directory.
